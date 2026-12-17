//! Run the access policy a demanded domain selects and record what its plan
//! says (`wiki/spec/language/domains.md`, "Domain-owned read and write
//! authority"; `wiki/spec/resources/access.md`, "Plans and admitted supply").
//!
//! `domain Ticket::Stamped access StampAccess;` leaves who may write
//! `ticket as +Stamped` to `StampAccess::plan`. Psi 05 cannot answer that
//! from the declaration, so before it runs, this owner calls the selected
//! `plan` once per demanded domain through the checked selected-call entry
//! (`PreparedBuildMachineProgram::plan_selected`), with the domain
//! subject's semantic schema as its argument. Only a result it can state in
//! full becomes `CheckedDomainAccessPlan` on the domain's policy:
//!
//! - the returned schema must be the argument the policy received;
//! - every route must be a description the program's own checked
//!   `reflect::callable(..)` queries produce, matched on declaration,
//!   callable application and source revision together, so a route names
//!   exactly one declaration of this program;
//! - reader and writer rules stay attached for the canonical operation
//!   checks against the actual function and borrowed storage;
//! - inaccessible fields permit no operation on their storage; other field
//!   observations and required reach still need a backing judgment.
//!
//! A plan this pass cannot judge is recorded as
//! `AccessPlanJudgment::Unjudged` with the reason: every use that needs the
//! plan stays refused, exactly as for a plan nobody ran.
//!
//! `Issuance::Only { routes: [] }` stays a deny-all list and
//! `Issuance::Unrestricted` stays unrestricted. Domains the Build prelude
//! declares (the Build seal) are supplied by the Build itself, not by
//! source issuance, and are left as they are. A domain whose policy
//! application already carries a deferred refusal stays refused where it is
//! demanded.

mod returned_plan;
pub(crate) mod side_table;
