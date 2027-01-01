// Discovers policy-governed `Item::Domain` declarations, executes their
// access-policy machines through `settle_side_table_demands`, and decodes the
// returned `AccessPlan` values (`wiki/spec/language/domains.md`, "Domain-owned
// read and write authority"; `wiki/spec/resources/access.md`, "Plans and
// admitted supply"). `side_table.rs` scans frozen syntax and side-tables to
// build `SideTableDomainAccessDemand` entries and decodes returned
// `BuildTimeValue` records using the strict field/case/array readers in
// `returned_plan.rs`.

// `Issuance::Only { routes: [] }` remains a deny-all list and
// `Issuance::Unrestricted` remains unrestricted; any malformed record, missing
// field, or unknown issuance variant fails closed rather than falling back to
// open access. Domains without an `access_policy` clause are skipped by
// discovery and refused if explicitly requested.

mod returned_plan;
pub(crate) mod side_table;
