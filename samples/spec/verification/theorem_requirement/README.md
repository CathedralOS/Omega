# Checking a supplied theorem’s premise

The [positive program](positive/main.omg) passes `sum_nonneg_lemma` as the proof argument to `checked_double`. The alias `DoubleNonnegative` requires a value between 0 and 100. The caller supplies 21, so `checked_double` can cite the theorem on that value and return 42.

The [invalid twin](invalid_requirement/main.omg) supplies the same theorem and still calls `checked_double` with 21. Inside that machine it changes only the citation to `Lemma(-1)`. The checker must reject the premise of the supplied theorem at that citation. [Explicit proof parameters](../../../../wiki/spec/proofs/mathematical_bindings.md)
