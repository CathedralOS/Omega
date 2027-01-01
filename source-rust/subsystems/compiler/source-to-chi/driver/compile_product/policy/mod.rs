// We admit Build-authored and Build-executed Product policy over frozen
// `SyntaxTrees` + Stage 02 `ResolvedSideTable` + `SourceMap`. `product_policy`
// coordinates admission across five lanes: service audits and deferred service
// descriptions (`declarations`), root bindings/grants and opaque
// representations (`declaration_lookup`), crash/authority/service exclusions
// (`behavior_exclusions`), native bindings, and native exports. `layout_scopes`
// assembles per-target layout checking scopes from admitted roots and
// providers, while `retained_application` canonicalizes and re-anchors closed
// static operand graphs across assembly boundaries.

// Scope boundary: this module checks Build request provenance, activation, and
// Product declaration visibility, failing closed on any missing author or
// cross-package private reference. We never execute Build code or prove
// Product machine bodies here.

pub(super) mod behavior_exclusions;
#[path = "declaration_lookup/declaration_lookup.rs"]
pub(crate) mod declaration_lookup;
pub(super) mod declarations;
pub(crate) mod layout_scopes;
pub(super) mod product_policy;
pub(super) mod retained_application;
