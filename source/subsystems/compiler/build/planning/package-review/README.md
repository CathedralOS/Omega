# Package review

The [project build](../../README.md) checks what a package may do and how
its entry points call host services.

| Question | Caller | Check |
| --- | --- | --- |
| Which services need an audit? | [Build policy](../../../../../application/project_build/entry/product/build_policy.omg) | [Critical service changes and preparation rules](policy_and_preparations.omg) |
| Does the returned plan match the signature and target? | [Calling policy evaluation](../../../../../application/project_build/entry/activation/calling_policy.omg) | [Boundary entry and result validation](calling_policy_plan.omg) |

[Policy tests](package_review_test.omg) and [calling plan tests](calling_policy_plan_test.omg)
cover accepted requests and refusals.

[Rust package review](../../../../../../source-rust/subsystems/compiler/build/planning/package_review/README.md)
