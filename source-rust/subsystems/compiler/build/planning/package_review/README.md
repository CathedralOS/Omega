# Package review

[Planning](../mod.rs) passes a [review input](input.rs) to
[package review](package_review.rs). Follow the [policy](policy.rs) into
the check responsible for the decision.

- [Authority review](authority_review/mod.rs) covers hosted services,
  native execution, terminal permissions and unsafe use.
- [Declaration review](declaration_review/mod.rs) checks carried types,
  signatures, callable contracts and representation suppliers.
- [Provider review](provider_review/mod.rs) matches implementations to the
  approved declarations, grants and calling conventions.

[Preparations](preparations.rs) · [Hosted package review](../../../../../../source/subsystems/compiler/build/planning/package-review/README.md)
