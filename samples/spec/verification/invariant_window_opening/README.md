# Restoring a data invariant before return

Both programs move the lower bound of an ordered pair beyond its old upper bound. The first write opens an invariant window. The positive sets the upper bound to the new bound before returning, then checks that both fields are 20. The invalid sets it to the old bound. Its diagnostics identify the unclosed window at return and the field write that opened it. [Invariant windows](../../../../wiki/spec/language/dependent_values.md#invariant-windows)
