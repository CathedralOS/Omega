# Calling a machine that may diverge

The helper returns 42 for the test input. Its public signature permits divergence, so every caller must allow it. The positive declares `terminates?`. The invalid omits that one permission. Both enter the same helper and check the same result. [Termination](../../../../wiki/spec/language/termination.md)
