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

A source file can supply both Build and Product. [Declaration review](declaration_review/declarations.rs)
projects both contracts and keeps a single row only when their identities and
all retained fields agree. A duplicate within either scope still fails review.

[Callable review](callables.rs) uses executable bodies or the
exact mathematical declaration owners from the [accepted source](../../../source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/production/accepted.rs).
[Contract review](contracts.rs) reads resolved syntax and checks the operand types.
A proved law can have several guarantees and no executable body. An assumed
law supplies no checked body.

[Preparations](preparations.rs) · [Hosted package review](../../../../../../source/subsystems/compiler/build/planning/package-review/README.md)

An executed `Build::accept_boundary` records a decision by a Build machine.
Review retains the issuer and exact subject separately from provider plans.
A private provider may have no published plan, and accepting a single native
requirement does not accept the other methods of its service.
