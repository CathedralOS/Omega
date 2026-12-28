# Omega conformance inputs

[All conformance tests](../README.md) · [Bootstrap compiler](../../../../bootstrap/omega/compiler/)

[main_compiler_request.epsilon](main_compiler_request.epsilon) runs the public compiler request. [main.epsilon](main.epsilon) accepts a single source for diagnostic checks. [program.omg](program.omg) and [expected.txt](expected.txt) form the smoke test.

The [executable gate](../../interpreted/omega-executable/) checks ten [control batches](matrix/). Each batch fits a fresh evaluator invocation. The [compiled harness](../../lib/compiled/) and [conformance checker](../check/) also exercise [lexing and arithmetic](lexing/), [storage and loans](storage/) and [case values](values/).
