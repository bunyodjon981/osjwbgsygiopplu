package com.example.auth

import android.content.Context
import android.content.Intent
import android.net.Uri
import android.util.Log
import com.example.BuildConfig
import com.example.ui.i18n.AppLanguage
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.delay
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.isActive
import kotlinx.coroutines.launch
import kotlinx.coroutines.sync.Mutex
import kotlinx.coroutines.sync.withLock
import kotlinx.coroutines.withContext
import org.json.JSONArray
import org.json.JSONObject
import java.io.BufferedReader
import java.io.InputStreamReader
import java.io.OutputStreamWriter
import java.net.HttpURLConnection
import java.net.URL
import java.security.SecureRandom
import kotlin.math.max
import kotlin.random.Random

sealed interface TelegramVerifyState {
    data object Idle : TelegramVerifyState

    data class Starting(
        val sessionCode: String,
        val expectedPhoneDisplay: String,
        val remainingSeconds: Int
    ) : TelegramVerifyState

    data class Waiting(
        val sessionCode: String,
        val botUsername: String,
        val deepLinkUrl: String,
        val expectedPhoneDisplay: String,
        val remainingSeconds: Int,
        val openedTelegram: Boolean,
        val botRunning: Boolean,
        val botStartedInTelegram: Boolean,
        val phoneMismatchWarning: String? = null,
        val statusNote: String? = null
    ) : TelegramVerifyState

    data class Verified(
        val phoneDisplay: String,
        val telegramUserName: String? = null
    ) : TelegramVerifyState

    data class Expired(
        val message: String
    ) : TelegramVerifyState

    data class Error(
        val message: String
    ) : TelegramVerifyState
}

/**
 * Coordinates 5-minute Telegram Bot phone verification without requiring a separate server.
 *
 * Key concurrency safeguards for 50–100 simultaneous users:
 * - Single active in-process runner (no duplicate pollers across recompositions/rotations).
 * - Cryptographically random deep-link session code (`br_<12 chars>`) binds each Telegram chat
 *   strictly to the user who initiated that exact session.
 * - Short polling (`timeout=1`) so Telegram's exclusive `getUpdates` lease is released immediately,
 *   plus jittered retry on HTTP 409 Conflict and Retry-After handling on HTTP 429.
 * - Never advances `offset` past active (< 5 min) updates so concurrent devices can still read
 *   their own session events; only drops updates older than 6 minutes.
 * - Strict `update_id` deduplication so the bot never sends duplicate replies.
 * - Verifies `contact.user_id == message.from.id` when present to block forwarded foreign contacts.
 */
object TelegramBotVerifier {

    private const val TAG = "TelegramVerifier"
    const val SESSION_DURATION_SECONDS = 300 // 5 daqiqa
    private const val SESSION_DURATION_MS = SESSION_DURATION_SECONDS * 1000L
    private const val STALE_UPDATE_AGE_SECONDS = 360L
    private const val API_BASE = "https://api.telegram.org/bot"
    private const val CODE_ALPHABET = "abcdefghjkmnpqrstuvwxyz23456789"
    private const val CODE_LENGTH = 12

    private val scope = CoroutineScope(SupervisorJob() + Dispatchers.IO)
    private val sessionMutex = Mutex()
    private val random = SecureRandom()

    private val _state = MutableStateFlow<TelegramVerifyState>(TelegramVerifyState.Idle)
    val state: StateFlow<TelegramVerifyState> = _state.asStateFlow()

    @Volatile
    private var activeSession: ActiveSession? = null

    @Volatile
    private var cachedBotUsername: String? = null

    @Volatile
    private var runtimeTokenOverride: String? = null

    private var runnerJob: Job? = null
    private var countdownJob: Job? = null
    private var immediatePollSignal = false

    private class ActiveSession(
        val sessionCode: String,
        val expectedPhoneDisplay: String,
        val expectedDigits: String,
        val language: AppLanguage,
        val startedAtMs: Long,
        val expiresAtMs: Long,
        var botUsername: String = "",
        var deepLinkUrl: String = "",
        var openedTelegram: Boolean = false,
        var botStartedInTelegram: Boolean = false,
        var boundChatId: Long? = null,
        var phoneMismatchWarning: String? = null,
        var statusNote: String? = null,
        val repliedStartUpdateIds: HashSet<Long> = HashSet(),
        val repliedContactUpdateIds: HashSet<Long> = HashSet(),
        var lastMismatchSentAtMs: Long = 0L
    )

    private fun isValidTokenFormat(token: String): Boolean {
        val clean = token.trim()
        return clean.isNotBlank() &&
            !clean.startsWith("YOUR_", ignoreCase = true) &&
            clean.contains(":") &&
            clean.length >= 20
    }

    private fun readBotToken(): String {
        val override = runtimeTokenOverride?.trim().orEmpty()
        if (isValidTokenFormat(override)) return override

        val secretToken = BuildConfig.TELEGRAM_BOT_TOKEN.trim()
        if (isValidTokenFormat(secretToken)) return secretToken

        val fileToken = BuildConfig.TELEGRAM_BOT_FILE_TOKEN.trim()
        if (isValidTokenFormat(fileToken)) return fileToken

        return ""
    }

    fun isTokenConfigured(): Boolean = isValidTokenFormat(readBotToken())

    fun isUsingAdminOverride(): Boolean = isValidTokenFormat(runtimeTokenOverride.orEmpty())

    fun activeBotUsername(): String? = cachedBotUsername

    fun setRuntimeConfig(token: String?, username: String?) {
        val cleanToken = token?.trim().orEmpty()
        val cleanUser = username?.trim()?.removePrefix("@").orEmpty()
        if (isValidTokenFormat(cleanToken)) {
            val changed = runtimeTokenOverride != cleanToken
            runtimeTokenOverride = cleanToken
            if (cleanUser.isNotBlank()) {
                cachedBotUsername = cleanUser
            } else if (changed) {
                cachedBotUsername = null
            }
        } else {
            runtimeTokenOverride = null
            cachedBotUsername = null
        }
    }

    suspend fun verifyToken(rawToken: String): Result<String> = withContext(Dispatchers.IO) {
        val clean = rawToken.trim()
        if (!isValidTokenFormat(clean)) {
            return@withContext Result.failure(IllegalArgumentException("Token formati noto'g'ri (masalan: 123456:ABC...)"))
        }
        val username = fetchBotUsername(clean)
        if (username.isNullOrBlank()) {
            Result.failure(IllegalStateException("Telegram bot tokeni noto'g'ri yoki internet aloqasi yo'q"))
        } else {
            Result.success(username)
        }
    }

    fun remainingSecondsNow(): Int {
        val session = activeSession ?: return 0
        val leftMs = session.expiresAtMs - System.currentTimeMillis()
        return max(0, ((leftMs + 999L) / 1000L).toInt())
    }

    fun startSession(phoneDisplay: String, language: AppLanguage) {
        scope.launch {
            sessionMutex.withLock {
                stopJobsLocked()

                if (!isTokenConfigured()) {
                    activeSession = null
                    _state.value = TelegramVerifyState.Error(missingTokenMessage(language))
                    return@withLock
                }

                val expectedDigits = normalizePhoneDigits(phoneDisplay)
                if (expectedDigits.length < 8) {
                    activeSession = null
                    _state.value = TelegramVerifyState.Error(invalidPhoneMessage(language))
                    return@withLock
                }

                val now = System.currentTimeMillis()
                val code = "br_${generateSecureCode()}"
                val session = ActiveSession(
                    sessionCode = code,
                    expectedPhoneDisplay = phoneDisplay.trim(),
                    expectedDigits = expectedDigits,
                    language = language,
                    startedAtMs = now,
                    expiresAtMs = now + SESSION_DURATION_MS
                )
                activeSession = session
                _state.value = TelegramVerifyState.Starting(
                    sessionCode = code,
                    expectedPhoneDisplay = session.expectedPhoneDisplay,
                    remainingSeconds = SESSION_DURATION_SECONDS
                )

                startCountdownLocked(session)
                startRunnerLocked(session)
            }
        }
    }

    fun cancelSession() {
        scope.launch {
            sessionMutex.withLock {
                stopJobsLocked()
                activeSession = null
                _state.value = TelegramVerifyState.Idle
            }
        }
    }

    fun markTelegramOpened() {
        val session = activeSession ?: return
        session.openedTelegram = true
        pushWaitingState(session, botRunning = runnerJob?.isActive == true)
    }

    fun triggerImmediateCheck() {
        immediatePollSignal = true
    }

    fun openTelegramBot(context: Context): Boolean {
        val session = activeSession ?: return false
        val username = session.botUsername.trim().removePrefix("@")
        if (username.isBlank()) return false

        session.openedTelegram = true
        pushWaitingState(session, botRunning = runnerJob?.isActive == true)

        val tgUri = Uri.parse("tg://resolve?domain=$username&start=${session.sessionCode}")
        val webUri = Uri.parse("https://t.me/$username?start=${session.sessionCode}")

        val openedNative = runCatching {
            val intent = Intent(Intent.ACTION_VIEW, tgUri).apply {
                addFlags(Intent.FLAG_ACTIVITY_NEW_TASK)
            }
            context.startActivity(intent)
        }.isSuccess

        if (openedNative) return true

        return runCatching {
            val webIntent = Intent(Intent.ACTION_VIEW, webUri).apply {
                addFlags(Intent.FLAG_ACTIVITY_NEW_TASK)
            }
            context.startActivity(webIntent)
        }.isSuccess
    }

    private fun stopJobsLocked() {
        runnerJob?.cancel()
        runnerJob = null
        countdownJob?.cancel()
        countdownJob = null
    }

    private fun startCountdownLocked(session: ActiveSession) {
        countdownJob = scope.launch {
            while (isActive && activeSession === session) {
                val leftSec = remainingSecondsNow()
                if (leftSec <= 0) {
                    sessionMutex.withLock {
                        if (activeSession === session) {
                            runnerJob?.cancel()
                            runnerJob = null
                            activeSession = null
                            _state.value = TelegramVerifyState.Expired(expiredMessage(session.language))
                        }
                    }
                    break
                }

                when (val current = _state.value) {
                    is TelegramVerifyState.Starting -> {
                        _state.value = current.copy(remainingSeconds = leftSec)
                    }
                    is TelegramVerifyState.Waiting -> {
                        _state.value = current.copy(
                            remainingSeconds = leftSec,
                            botRunning = runnerJob?.isActive == true
                        )
                    }
                    else -> Unit
                }
                delay(1000L)
            }
        }
    }

    private fun startRunnerLocked(session: ActiveSession) {
        runnerJob = scope.launch {
            val token = readBotToken()
            // 1. Resolve bot @username dynamically via getMe (retry briefly on flaky network)
            var username = cachedBotUsername
            var attempts = 0
            while (username.isNullOrBlank() && attempts < 4 && isActive && activeSession === session) {
                username = fetchBotUsername(token)
                if (username.isNullOrBlank()) {
                    attempts++
                    delay(1200L)
                }
            }

            if (activeSession !== session || !isActive) return@launch

            if (username.isNullOrBlank()) {
                sessionMutex.withLock {
                    if (activeSession === session) {
                        countdownJob?.cancel()
                        countdownJob = null
                        activeSession = null
                        _state.value = TelegramVerifyState.Error(botConnectErrorMessage(session.language))
                    }
                }
                return@launch
            }

            cachedBotUsername = username
            session.botUsername = username
            session.deepLinkUrl = "https://t.me/$username?start=${session.sessionCode}"
            pushWaitingState(session, botRunning = true)

            // 2. Short-polling loop for the remainder of the 5-minute window
            var safeAdvanceOffset: Long? = null
            while (isActive && activeSession === session && System.currentTimeMillis() < session.expiresAtMs) {
                val pollResult = pollUpdatesOnce(token, safeAdvanceOffset)
                when (pollResult) {
                    is PollOutcome.Updates -> {
                        if (session.statusNote != null && session.statusNote!!.contains("webhook", ignoreCase = true)) {
                            session.statusNote = null
                        }
                        val nextDropOffset = processUpdates(token, session, pollResult.items)
                        if (nextDropOffset != null) {
                            safeAdvanceOffset = if (safeAdvanceOffset == null) {
                                nextDropOffset
                            } else {
                                max(safeAdvanceOffset, nextDropOffset)
                            }
                        }
                        if (activeSession !== session) break
                        delayWithWakeup(1100L)
                    }

                    PollOutcome.Conflict -> {
                        // Another user/device is currently polling in the same instant; back off quietly
                        session.statusNote = sharedBotBusyNote(session.language)
                        pushWaitingState(session, botRunning = true)
                        delayWithWakeup(Random.nextLong(650L, 1550L))
                    }

                    is PollOutcome.RateLimited -> {
                        val waitMs = (pollResult.retryAfterSeconds.coerceIn(1, 15)) * 1000L
                        delayWithWakeup(waitMs)
                    }

                    PollOutcome.WebhookActive -> {
                        session.statusNote = webhookActiveNote(session.language)
                        pushWaitingState(session, botRunning = false)
                        delayWithWakeup(3000L)
                    }

                    PollOutcome.NetworkError -> {
                        delayWithWakeup(1800L)
                    }
                }
            }
        }
    }

    private suspend fun delayWithWakeup(totalMs: Long) {
        var elapsed = 0L
        val step = 150L
        while (elapsed < totalMs) {
            if (immediatePollSignal) {
                immediatePollSignal = false
                return
            }
            val chunk = minOf(step, totalMs - elapsed)
            delay(chunk)
            elapsed += chunk
        }
    }

    /**
     * Processes Telegram updates and returns an optional safe offset for dropping ONLY
     * stale (> 6 min old) updates so concurrent users never lose their active events.
     */
    private suspend fun processUpdates(
        token: String,
        session: ActiveSession,
        updates: JSONArray
    ): Long? {
        val nowSec = System.currentTimeMillis() / 1000L
        var maxStaleUpdateId: Long? = null
        var sawFreshUpdate = false

        for (i in 0 until updates.length()) {
            val upd = updates.optJSONObject(i) ?: continue
            val updateId = upd.optLong("update_id", -1L)
            if (updateId < 0L) continue

            val msg = upd.optJSONObject("message") ?: continue
            val msgDateSec = msg.optLong("date", nowSec)
            val ageSec = nowSec - msgDateSec

            // Only mark very old updates (> 6 min) eligible for advancing offset
            if (!sawFreshUpdate && ageSec > STALE_UPDATE_AGE_SECONDS) {
                maxStaleUpdateId = updateId
                continue
            }
            sawFreshUpdate = true

            // Ignore messages that arrived before this session started (small clock skew grace: 15s)
            if (msgDateSec * 1000L < session.startedAtMs - 15_000L) continue

            val chat = msg.optJSONObject("chat") ?: continue
            val chatId = chat.optLong("id", 0L)
            if (chatId == 0L) continue
            val fromUser = msg.optJSONObject("from")
            val fromUserId = fromUser?.optLong("id", 0L) ?: 0L
            val fromFirstName = fromUser?.optString("first_name")?.takeIf { it.isNotBlank() }

            // Case A: "/start <sessionCode>" deep-link command
            val text = msg.optString("text", "").trim()
            if (text.startsWith("/start")) {
                val payload = text.substringAfter(" ", missingDelimiterValue = "").trim()
                if (payload == session.sessionCode && session.repliedStartUpdateIds.add(updateId)) {
                    session.boundChatId = chatId
                    session.botStartedInTelegram = true
                    session.phoneMismatchWarning = null
                    session.statusNote = null
                    sendContactRequestMessage(token, chatId, session)
                    pushWaitingState(session, botRunning = true)
                }
                continue
            }

            // Case B: Shared phone contact message
            val contact = msg.optJSONObject("contact")
            if (contact != null) {
                // Only accept contacts belonging strictly to this session's bound chat!
                if (session.boundChatId == null || session.boundChatId != chatId) continue
                if (!session.repliedContactUpdateIds.add(updateId)) continue

                val contactUserId = contact.optLong("user_id", 0L)
                // Prevent spoofing by forwarding another person's contact card
                if (contactUserId != 0L && fromUserId != 0L && contactUserId != fromUserId) {
                    session.phoneMismatchWarning = ownContactRequiredMessage(session.language)
                    sendTextMessage(
                        token = token,
                        chatId = chatId,
                        text = ownContactRequiredMessage(session.language),
                        removeKeyboard = false
                    )
                    pushWaitingState(session, botRunning = true)
                    continue
                }

                val sharedRawPhone = contact.optString("phone_number", "").trim()
                val sharedDigits = normalizePhoneDigits(sharedRawPhone)
                val formattedShared = if (sharedRawPhone.startsWith("+")) sharedRawPhone else "+$sharedDigits"

                if (phonesMatch(session.expectedDigits, sharedDigits)) {
                    sendTextMessage(
                        token = token,
                        chatId = chatId,
                        text = verifiedBotMessage(session.language, session.expectedPhoneDisplay),
                        removeKeyboard = true
                    )
                    sessionMutex.withLock {
                        if (activeSession === session) {
                            stopJobsLocked()
                            activeSession = null
                            _state.value = TelegramVerifyState.Verified(
                                phoneDisplay = session.expectedPhoneDisplay,
                                telegramUserName = fromFirstName
                            )
                        }
                    }
                    return null
                } else {
                    val warning = mismatchMessage(
                        lang = session.language,
                        sharedPhone = formattedShared,
                        expectedPhone = session.expectedPhoneDisplay
                    )
                    session.phoneMismatchWarning = warning
                    val nowMs = System.currentTimeMillis()
                    if (nowMs - session.lastMismatchSentAtMs > 2500L) {
                        session.lastMismatchSentAtMs = nowMs
                        sendTextMessage(
                            token = token,
                            chatId = chatId,
                            text = warning,
                            removeKeyboard = false
                        )
                    }
                    pushWaitingState(session, botRunning = true)
                }
            }
        }

        return maxStaleUpdateId?.let { it + 1L }
    }

    private fun pushWaitingState(session: ActiveSession, botRunning: Boolean) {
        if (activeSession !== session) return
        if (session.botUsername.isBlank()) return
        _state.value = TelegramVerifyState.Waiting(
            sessionCode = session.sessionCode,
            botUsername = session.botUsername,
            deepLinkUrl = session.deepLinkUrl,
            expectedPhoneDisplay = session.expectedPhoneDisplay,
            remainingSeconds = remainingSecondsNow(),
            openedTelegram = session.openedTelegram,
            botRunning = botRunning,
            botStartedInTelegram = session.botStartedInTelegram,
            phoneMismatchWarning = session.phoneMismatchWarning,
            statusNote = session.statusNote
        )
    }

    private fun generateSecureCode(): String = buildString(CODE_LENGTH) {
        repeat(CODE_LENGTH) {
            append(CODE_ALPHABET[random.nextInt(CODE_ALPHABET.length)])
        }
    }

    internal fun normalizePhoneDigits(raw: String): String {
        val d = raw.filter { it.isDigit() }
        // Handle RU/KZ local 8XXXXXXXXXX -> 7XXXXXXXXXX normalization
        return if (d.length == 11 && d.startsWith("8")) "7" + d.drop(1) else d
    }

    internal fun phonesMatch(expectedDigits: String, receivedDigits: String): Boolean {
        if (expectedDigits.length < 8 || receivedDigits.length < 8) return false
        return expectedDigits == receivedDigits
    }

    private sealed interface PollOutcome {
        data class Updates(val items: JSONArray) : PollOutcome
        data object Conflict : PollOutcome
        data class RateLimited(val retryAfterSeconds: Int) : PollOutcome
        data object WebhookActive : PollOutcome
        data object NetworkError : PollOutcome
    }

    private suspend fun fetchBotUsername(token: String): String? = withContext(Dispatchers.IO) {
        runCatching {
            val conn = (URL("$API_BASE$token/getMe").openConnection() as HttpURLConnection).apply {
                requestMethod = "GET"
                connectTimeout = 8000
                readTimeout = 8000
            }
            try {
                if (conn.responseCode != 200) return@runCatching null
                val body = readStream(conn.inputStream)
                val json = JSONObject(body)
                if (!json.optBoolean("ok", false)) return@runCatching null
                json.optJSONObject("result")?.optString("username")?.takeIf { it.isNotBlank() }
            } finally {
                conn.disconnect()
            }
        }.getOrNull()
    }

    private suspend fun pollUpdatesOnce(token: String, offset: Long?): PollOutcome = withContext(Dispatchers.IO) {
        try {
            val query = buildString {
                append("timeout=1&limit=100&allowed_updates=%5B%22message%22%5D")
                if (offset != null && offset > 0L) {
                    append("&offset=").append(offset)
                }
            }
            val conn = (URL("$API_BASE$token/getUpdates?$query").openConnection() as HttpURLConnection).apply {
                requestMethod = "GET"
                connectTimeout = 7000
                readTimeout = 9000
            }
            try {
                val code = conn.responseCode
                if (code == 409) {
                    val errText = runCatching { readStream(conn.errorStream) }.getOrDefault("")
                    return@withContext if (errText.contains("webhook", ignoreCase = true)) {
                        PollOutcome.WebhookActive
                    } else {
                        PollOutcome.Conflict
                    }
                }
                if (code == 429) {
                    val errText = runCatching { readStream(conn.errorStream) }.getOrDefault("")
                    val retrySec = runCatching {
                        JSONObject(errText).optJSONObject("parameters")?.optInt("retry_after", 3) ?: 3
                    }.getOrDefault(3)
                    return@withContext PollOutcome.RateLimited(retrySec)
                }
                if (code !in 200..299) {
                    return@withContext PollOutcome.NetworkError
                }
                val body = readStream(conn.inputStream)
                val json = JSONObject(body)
                if (!json.optBoolean("ok", false)) {
                    return@withContext PollOutcome.NetworkError
                }
                PollOutcome.Updates(json.optJSONArray("result") ?: JSONArray())
            } finally {
                conn.disconnect()
            }
        } catch (ce: CancellationException) {
            throw ce
        } catch (e: Exception) {
            Log.w(TAG, "Poll failed: ${e.javaClass.simpleName}")
            PollOutcome.NetworkError
        }
    }

    private suspend fun sendContactRequestMessage(
        token: String,
        chatId: Long,
        session: ActiveSession
    ) {
        val text = askPhoneBotMessage(session.language, session.expectedPhoneDisplay)
        val buttonLabel = sendPhoneButtonLabel(session.language)
        val keyboardButton = JSONObject().apply {
            put("text", buttonLabel)
            put("request_contact", true)
        }
        val replyMarkup = JSONObject().apply {
            put("keyboard", JSONArray().put(JSONArray().put(keyboardButton)))
            put("resize_keyboard", true)
            put("one_time_keyboard", false)
        }
        postSendMessage(token, chatId, text, replyMarkup)
    }

    private suspend fun sendTextMessage(
        token: String,
        chatId: Long,
        text: String,
        removeKeyboard: Boolean
    ) {
        val replyMarkup = if (removeKeyboard) {
            JSONObject().put("remove_keyboard", true)
        } else null
        postSendMessage(token, chatId, text, replyMarkup)
    }

    private suspend fun postSendMessage(
        token: String,
        chatId: Long,
        text: String,
        replyMarkup: JSONObject?
    ) = withContext(Dispatchers.IO) {
        runCatching {
            val payload = JSONObject().apply {
                put("chat_id", chatId)
                put("text", text)
                if (replyMarkup != null) {
                    put("reply_markup", replyMarkup)
                }
            }
            val conn = (URL("$API_BASE$token/sendMessage").openConnection() as HttpURLConnection).apply {
                requestMethod = "POST"
                doOutput = true
                connectTimeout = 8000
                readTimeout = 8000
                setRequestProperty("Content-Type", "application/json; charset=UTF-8")
            }
            try {
                OutputStreamWriter(conn.outputStream, Charsets.UTF_8).use { writer ->
                    writer.write(payload.toString())
                    writer.flush()
                }
                conn.responseCode
            } finally {
                conn.disconnect()
            }
        }
    }

    private fun readStream(stream: java.io.InputStream?): String {
        if (stream == null) return ""
        return BufferedReader(InputStreamReader(stream, Charsets.UTF_8)).use { it.readText() }
    }

    // --- Localized Bot Messages (UZ / TG / RU / EN) ---
    private fun askPhoneBotMessage(lang: AppLanguage, phone: String): String = when (lang) {
        AppLanguage.UZ -> "Assalomu alaykum! 👋\n\nБоррасон ilovasida raqamingizni tasdiqlash uchun pastdagi tugmani bosib telefon raqamingizni yuboring.\n\nKutilayotgan raqam: $phone"
        AppLanguage.TG -> "Ассалому алайкум! 👋\n\nБарои тасдиқи рақам дар барномаи Боррасон тугмаи поёниро пахш карда рақами телефони худро фиристед.\n\nРақами интизорӣ: $phone"
        AppLanguage.RU -> "Здравствуйте! 👋\n\nЧтобы подтвердить номер в приложении Боррасон, нажмите кнопку ниже и отправьте свой номер телефона.\n\nОжидаемый номер: $phone"
        AppLanguage.EN -> "Hello! 👋\n\nTo verify your phone number in Боррасон, tap the button below to share your Telegram phone number.\n\nExpected number: $phone"
    }

    private fun sendPhoneButtonLabel(lang: AppLanguage): String = when (lang) {
        AppLanguage.UZ -> "📱 Telefon raqamni yuborish"
        AppLanguage.TG -> "📱 Фиристодани рақами телефон"
        AppLanguage.RU -> "📱 Отправить номер телефона"
        AppLanguage.EN -> "📱 Share phone number"
    }

    private fun verifiedBotMessage(lang: AppLanguage, phone: String): String = when (lang) {
        AppLanguage.UZ -> "✅ Accountingiz tasdiqlandi!\n\nRaqam: $phone\nEndi ilovaga kirishingiz mumkin — qaytishingiz bilan avtomatik ochiladi."
        AppLanguage.TG -> "✅ Ҳисоби шумо тасдиқ шуд!\n\nРақам: $phone\nҲоло метавонед ба барнома ворид шавед — баъди баргаштан худкор кушода мешавад."
        AppLanguage.RU -> "✅ Ваш аккаунт подтверждён!\n\nНомер: $phone\nТеперь вы можете войти в приложение — оно откроется автоматически."
        AppLanguage.EN -> "✅ Your account is verified!\n\nNumber: $phone\nYou can return to the app now — it will open automatically."
    }

    private fun mismatchMessage(lang: AppLanguage, sharedPhone: String, expectedPhone: String): String = when (lang) {
        AppLanguage.UZ -> "❌ Telefon raqam mos kelmadi.\n\nTelegram raqamingiz: $sharedPhone\nIlovada kiritilgan: $expectedPhone\n\nIltimos, ilovaga qaytib to'g'ri raqam kiriting yoki mos Telegram akkauntdan yuboring."
        AppLanguage.TG -> "❌ Рақами телефон мувофиқат накард.\n\nРақами Telegram: $sharedPhone\nДар барнома: $expectedPhone\n\nЛутфан ба барнома баргашта рақами дурустро ворид кунед ё аз аккаунти мувофиқ фиристед."
        AppLanguage.RU -> "❌ Номер телефона не совпал.\n\nВаш номер Telegram: $sharedPhone\nВведённый в приложении: $expectedPhone\n\nВернитесь в приложение и измените номер или отправьте подходящий контакт."
        AppLanguage.EN -> "❌ Phone number does not match.\n\nYour Telegram number: $sharedPhone\nEntered in app: $expectedPhone\n\nPlease return to the app to change your number or send the matching Telegram account."
    }

    private fun ownContactRequiredMessage(lang: AppLanguage): String = when (lang) {
        AppLanguage.UZ -> "⚠️ Iltimos, boshqa odamning kontaktini emas, pastdagi tugma orqali o'zingizning telefon raqamingizni yuboring."
        AppLanguage.TG -> "⚠️ Лутфан рақами дигар касро не, балки тавассути тугмаи поён рақами худро фиристед."
        AppLanguage.RU -> "⚠️ Пожалуйста, отправьте именно свой номер телефона через кнопку ниже."
        AppLanguage.EN -> "⚠️ Please share your own phone number using the button below."
    }

    private fun missingTokenMessage(lang: AppLanguage): String = when (lang) {
        AppLanguage.UZ -> "Telegram bot tokeni sozlanmagan. Tokenni Admin panel → Botni sozlash bo'limida, Telegram bot/token faylida yoki AI Studio → Secrets da kiriting."
        AppLanguage.TG -> "Токени Telegram-бот танзим нашудааст. Онро дар Admin → Танзими бот, файли Telegram bot/token ё AI Studio → Secrets ворид кунед."
        AppLanguage.RU -> "Токен Telegram-бота не настроен. Укажите его в Админ-панель → Настройка бота, в файле Telegram bot/token или в AI Studio → Secrets."
        AppLanguage.EN -> "Telegram bot token is not configured. Add it in Admin Panel → Bot Settings, Telegram bot/token file, or AI Studio → Secrets."
    }

    private fun invalidPhoneMessage(lang: AppLanguage): String = when (lang) {
        AppLanguage.UZ -> "Telefon raqamni to'liq kiriting"
        AppLanguage.TG -> "Рақами телефонро пурра ворид кунед"
        AppLanguage.RU -> "Введите номер телефона полностью"
        AppLanguage.EN -> "Please enter a complete phone number"
    }

    private fun botConnectErrorMessage(lang: AppLanguage): String = when (lang) {
        AppLanguage.UZ -> "Telegram botga ulanib bo'lmadi. Internet yoki bot tokenini tekshirib qayta urinib ko'ring."
        AppLanguage.TG -> "Ба Telegram-бот пайваст шудан нашуд. Интернетро санҷида дубора кӯшиш кунед."
        AppLanguage.RU -> "Не удалось подключиться к Telegram-боту. Проверьте интернет или токен бота."
        AppLanguage.EN -> "Could not connect to Telegram bot. Check your internet connection or bot token."
    }

    private fun expiredMessage(lang: AppLanguage): String = when (lang) {
        AppLanguage.UZ -> "5 daqiqalik tasdiqlash muddati tugadi. Bot to'xtatildi — raqam kiritishga qaytilmoqda."
        AppLanguage.TG -> "Муҳлати 5-дақиқаии тасдиқ ба охир расид. Бармегардем ба ворид кардани рақам."
        AppLanguage.RU -> "5-минутное время подтверждения истекло. Бот остановлен — возвращаемся к вводу номера."
        AppLanguage.EN -> "The 5-minute verification window expired. Returning to phone number entry."
    }

    private fun sharedBotBusyNote(lang: AppLanguage): String = when (lang) {
        AppLanguage.UZ -> "Bot navbat bilan ishlayapti — xabaringiz avtomatik tekshirilmoqda..."
        AppLanguage.TG -> "Бот бо навбат кор мекунад — паёми шумо худкор санҷида мешавад..."
        AppLanguage.RU -> "Бот обрабатывает очередь — ваше подтверждение проверяется автоматически..."
        AppLanguage.EN -> "Bot is processing concurrent requests — checking automatically..."
    }

    private fun webhookActiveNote(lang: AppLanguage): String = when (lang) {
        AppLanguage.UZ -> "Botda webhook faol bo'lgani uchun getUpdates bloklangan."
        AppLanguage.TG -> "Дар бот webhook фаъол аст."
        AppLanguage.RU -> "У бота активен webhook — получение обновлений заблокировано."
        AppLanguage.EN -> "Bot currently has an active webhook blocking updates."
    }
}
