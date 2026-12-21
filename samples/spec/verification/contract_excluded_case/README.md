# Contract-excluded case

A generic machine may omit a case when its contract proves the case impossible. Here, the default domain of `Value<T>` admits `Integer` only for `i32` and `Boolean` only for `bool8`. The contract on `extract_int` establishes `T == i32`, so its match can return the integer payload with a single arm. The contract on `extract_flag` establishes the corresponding fact for `bool8`. [Coverage and domain tests](../../../../wiki/spec/language/patterns.md#coverage-and-domain-tests) · [Static type equality](../../../../wiki/spec/language/generics.md#static-type-equality)

The [positive](local/main.omg) checks two distinct integers and both Boolean values. The [negative twin](invalid_local/main.omg) removes only the contract on `extract_int`. The generic body must then cover `Boolean`, even though `main` only calls this extractor with integers. Its [expected diagnostic](invalid_local/expected.txt) names the missing case.

The sibling sample starts from the opposite end. Matching a case establishes the type equation in that arm. [Recovering a type equation from a case](../../language/case_type_equation_recovery/README.md)
