# Domain membership cast

Both programs cast a `u32` into `u32::Positive` and pass it to a machine that subtracts one. The [positive program](positive/main.omg) starts with 10 and checks that the result is 9. The [negative program](invalid_cast/main.omg) changes the input to zero. The checker must reject the cast that initializes `pos` because zero fails the domain predicate `self > 0`. [Domain casts](../../../../wiki/spec/language/domains.md#domain-casts)
