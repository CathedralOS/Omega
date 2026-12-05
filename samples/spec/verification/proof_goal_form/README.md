# An inequality over signed products

`accept_pair` requires the sum of two squares to be at least twice the product of its inputs. In `local`, the caller states that requirement too. The entry supplies three and seven, which satisfy the inequality, and the call returns.

Removing only the caller’s requirement asks the checker to derive the inequality for arbitrary signed inputs. It holds because the square of their difference is nonnegative. The current prover lacks that rule. The sibling expects an incomplete source check at the call, naming the proof goal and provision 36. [Unproved goal forms](../../../../wiki/spec/build/compiler_request.md#unproved-goal-form-publication)
