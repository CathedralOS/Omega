// Wire codecs for the four secondary module-level tables: reborrow restoration records,
// installed-interrupt registrations, proof recursive components, and unoptimized machine
// behaviors. Each submodule defines its layout declaratively through `wire_record!` and
// `wire_enum!` from `wire_fields`, so fields serialize sequentially in declaration order
// and every enum variant carries an explicit numeric wire tag.
//
// @Volatile: Field order and variant discriminants across these submodules are part of
// the Psi wire format and must stay in sync with `encoding.md` and `spec_tag_tables`.

// These codecs only enforce binary framing, non-zero IDs, and known enum tags; semantic
// cross-checks (for example verifying installed-interrupt registrars or recursive-component
// contracts) live in `foundation_validation` rather than here.

pub(crate) mod borrow_wire;
pub(crate) mod installed_interrupt_wire;
pub(crate) mod recursive_component_wire;
pub(crate) mod unoptimized_behavior_wire;
