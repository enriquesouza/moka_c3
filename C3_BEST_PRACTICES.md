# C3 best practices (house style)

C3 is not C. Write with the language's types, optionals, slices, `foreach`, enums, generic collections and the C3 0.8.6 standard library (`lib/std`).

## 1. A value has the type of what it is
- **String is only for text** (names, titles, messages, protocol text being parsed or written). Never a String for a number, a flag, a date, an id, a status, or one value out of a fixed set.
- Whole numbers are `int`/`long`/`usz`/`sz`; decimals are `double`; flags are `bool`.
- `char` is only for a byte inside a codec or byte-level protocol parser. Never a char as a small int or as a flag.
- **Points in time are `DateTime`/`TzDateTime`** (`std::time::datetime`). Monotonic instants come from `std::time::clock` (`Clock`). **Spans are `Duration`/`NanoDuration`.** Never `long milliseconds` for a time or a deadline. Never a date as String. Text date formats live only at the JSON/SQL/HTTP edge (`@JsonDtFormat`, the sql_c3 binders).
- **Closed sets are enums**: states, kinds, refusal reasons, outcomes, methods, header classes, status lines. Use associated values or methods for their text/number (`enum HttpMethod : (String text)`). Never int codes, never parallel arrays, never sets of String constants.
- **Absent values**: a fault/optional `T?` for results, `Maybe{T}` for nullable fields. Never a `T*` used only to say "maybe", never a sentinel (`-1`, `0`, `""`, `null`).
- **Errors are faults**: `fn T? f(...)`, then `if (catch err = f(...))` / `if (try v = f(...))`. Never `bool f(..., T* out)` in new code, never magic negative returns, never `!!`.

## 2. Collections
- A collection that grows is `List{T}` (built with the allocator in scope). A keyed lookup is `HashMap{K, V}`. Never a fixed array plus a separate `int count` field.
- Fixed arrays only for values that are really fixed-size (a 16-byte address, a digest, a read scratch buffer); their size is `.len`.
- Views are slices `T[]`. Iterate with `foreach` / `foreach_r` (with index when needed). Never `for (int i = 0; i <= n - 1; i = i + 1)`, never `i = i + 1`, never `while (i < len) { s[i] … i++ }`.

## 3. Text without C loops
- Use the `String` methods: `trim`/`trim_charset`, `starts_with`/`ends_with`, `strip_prefix`/`strip_suffix`, `index_of`/`index_of_char`/`index_of_chars`/`rindex_of*`, `contains`, `count`, `split`/`tokenize`/`tokenize_all`/`split_to_buffer`, `to_lower_copy`/`to_upper_copy`, `compare_to_ignore_case`, `to_integer`/`to_long`/`to_int`/`to_double`. Build with `string::format`/`string::join`/`DString`.
- Codecs come from the stdlib: `encoding::hex`, `encoding::base64`, `net::url_encoding`.
- Character classes come from `char.is_digit/is_xdigit/is_alpha/is_alnum/is_space/is_blank/is_cntrl/is_graph`, `char.from_hex`, and `AsciiCharset` (`ascii::@create_set` + `.contains`).
- Never accumulate digits by hand (`v = v * 10 + c - '0'`). Never parse hex or decimal by hand. When the grammar must be strict, check it, then call the stdlib converter. The converters skip blanks and accept `0x`/`0b`/`0o`.
- A byte loop is allowed only when no stdlib call states the rule (for example "every byte is a token character"). Then write it as `foreach (c : text)` with a named predicate. No index arithmetic.

## 4. Memory
- A function that allocates receives the `Allocator` and passes it down. It never switches to `tmem` behind the caller's back.
- Use `mem::copy`/`mem::move`/`mem::clear`/`mem::equals` and slice assignment instead of copy loops. Use `@pool` for scratch and `defer` for cleanup.

## 5. Control flow and style
- No ternary and no if used as an expression. Braces on every body. snake_case functions/vars/fields, PascalCase types, SCREAMING_SNAKE consts and enum values. No comments in `src`.
- Early return with `if (catch …)`. `switch` over an enum covers every value without `default` when it can.
- Never recreate a stdlib function.

## 6. Edges
- JSON only through `json_c3`. SQL only through `sql_c3`, with bound parameters. HTTP text only inside `http_server_c3` parsing/writing.

## 7. When C-style code is allowed to stay
- Byte-exact protocol or security code where the stdlib semantics differ, and the difference is pinned by a test: strict decimal grammar, IPv4/IPv6 with embedded IPv4, constant-time compare, base64 canonical pad bits, chunked/HTTP framing.
- FFI structs and libc/socket calls.
- Hot paths where a test or benchmark proves the C3 form is slower.
