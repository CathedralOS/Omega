# Typed field visitation

The [local program](local/main.omg) visits forty fields with five distinct types. The callback checks each field’s declaration position, name, and qualified type. It reads the value through a shared borrow and updates the caller’s count, sum, and ordered checksum. The program traps if a field was skipped, duplicated, read with the wrong type, or visited out of order.

The callback dispatches Boolean and unsigned values to separate nested machines. The unsigned machine requires an integer type. The compiler must preserve the callback’s type argument when checking that nested call.

The [invalid program](invalid_local/main.omg) excludes `u8` from the callback’s requirement. The first field is a `u8`, so the compiler must reject the callback application when it checks the visit.

Run both with `./target/release/xtask sample-gate --filter typed_reflection`.
