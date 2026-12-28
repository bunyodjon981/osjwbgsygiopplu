package com.example.ui.i18n

enum class PhoneCountry(
    val language: AppLanguage,
    val dialCode: String,
    val isoCode: String,
    val flagEmoji: String,
    val displayName: String,
    val maxDigits: Int,
    val placeholder: String
) {
    UZ(
        language = AppLanguage.UZ,
        dialCode = "+998",
        isoCode = "UZ",
        flagEmoji = "🇺🇿",
        displayName = "O'zbekiston",
        maxDigits = 9,
        placeholder = "(90) 123-45-67"
    ),
    TG(
        language = AppLanguage.TG,
        dialCode = "+992",
        isoCode = "TG",
        flagEmoji = "🇹🇯",
        displayName = "Тоҷикистон",
        maxDigits = 9,
        placeholder = "(90) 123-45-67"
    ),
    RU(
        language = AppLanguage.RU,
        dialCode = "+7",
        isoCode = "RU",
        flagEmoji = "🇷🇺",
        displayName = "Россия",
        maxDigits = 10,
        placeholder = "(999) 123-45-67"
    ),
    US(
        language = AppLanguage.EN,
        dialCode = "+1",
        isoCode = "US",
        flagEmoji = "🇺🇸",
        displayName = "United States",
        maxDigits = 10,
        placeholder = "(415) 555-0199"
    );

    fun formatDigits(digits: String): String {
        val d = digits.filter { it.isDigit() }.take(maxDigits)
        return if (maxDigits == 10) {
            buildString {
                for (i in d.indices) {
                    if (i == 0) append("(")
                    append(d[i])
                    if (i == 2 && d.length > 3) append(") ")
                    if (i == 5 && d.length > 6) append("-")
                    if (i == 7 && d.length > 8) append("-")
                }
            }
        } else {
            buildString {
                for (i in d.indices) {
                    if (i == 0) append("(")
                    append(d[i])
                    if (i == 1 && d.length > 2) append(") ")
                    if (i == 4 && d.length > 5) append("-")
                    if (i == 6 && d.length > 7) append("-")
                }
            }
        }
    }

    fun formatFull(digits: String): String = "$dialCode ${formatDigits(digits)}".trim()

    companion object {
        fun fromLanguage(language: AppLanguage): PhoneCountry = when (language) {
            AppLanguage.UZ -> UZ
            AppLanguage.TG -> TG
            AppLanguage.RU -> RU
            AppLanguage.EN -> US
        }
    }
}
