//! Source-owned provider selection inputs retain the exact authored origin.
//! Native planning receives the closed canonical selections instead.
#![forbid(unsafe_code)]

use semantic_vocabulary::PackageKeyIdentity;
use semantic_vocabulary::source_selections::{
    CompositionMode, NativeBindingProducer, ProductTarget,
};
use symbols::SymbolHandle;
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::source_state;

/// Exact prepared application coordinate. Only the source owner can join it
/// to its private arena; native consumers use the full canonical identity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProviderApplicationId {
    index: u32,
    generation: u32,
}

impl ProviderApplicationId {
    pub const fn from_parts(index: u32, generation: u32) -> Self {
        Self { index, generation }
    }
    pub const fn arena_index(self) -> u32 {
        self.index
    }
    pub const fn generation(self) -> u32 {
        self.generation
    }
    pub const fn is_valid(self) -> bool {
        self.index != 0
    }
}

impl Default for ProviderApplicationId {
    fn default() -> Self {
        Self::from_parts(0, 0)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeBindingSelection {
    pub application: Option<ProviderApplicationId>,
    pub subject: SymbolHandle,
    pub requirement: SymbolHandle,
    pub requirement_identity: String,
    pub service_declaration: [u8; 32],
    pub target: ProductTarget,
    pub locator: semantic_vocabulary::NativeBindingLocator,
    pub producer: NativeBindingProducer,
    pub source_occurrence_digest: [u8; 32],
    pub supplier_package: PackageKeyIdentity,
    pub source_span: source_text::SourceSpan,
}

/// One completed Build invocation and the exact binding it produced.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeBuildSupply {
    pub selection: NativeBindingSelection,
    pub evaluation: std::sync::Arc<build_model::receipts::NativeBuildEvaluation>,
}

/// Source-free summary of a closed requirement application used to validate
/// native bindings without `TypedTrees`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClosedRequirementApplicationSummary {
    pub template: SymbolHandle,
    pub declaring_trait: SymbolHandle,
    pub signature_symbol: SymbolHandle,
}

/// Source-free summary of a boundary trait requirement declaration used to
/// validate and materialize native bindings without `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRequirementSummary {
    pub owner_symbol: SymbolHandle,
    pub owner_is_boundary: bool,
    pub owner_has_static_parameters: bool,
    pub requirement_symbol: SymbolHandle,
    pub declared_in_owner: bool,
    pub callable_identity: String,
}

/// Source-free lookup surface for validating native binding selections and
/// resolving applied requirement identities without reading `TypedTrees`.
pub trait NativeBindingRequirementLookup {
    fn requirement_summary(&self, symbol: SymbolHandle) -> Option<BoundaryRequirementSummary>;

    fn closed_requirement_application(
        &self,
        symbol: SymbolHandle,
    ) -> Option<ClosedRequirementApplicationSummary>;

    fn product_requirement_application(
        &self,
        application: ProviderApplicationId,
    ) -> Result<ClosedRequirementApplicationSummary, String>;

    fn requirement_application_matches_owner_scope(
        &self,
        requirement: SymbolHandle,
        owner: SymbolHandle,
    ) -> bool;
}

#[cfg(feature = "legacy-typed-trees")]
impl NativeBindingRequirementLookup for source_state::TypedTrees {
    fn requirement_summary(&self, symbol: SymbolHandle) -> Option<BoundaryRequirementSummary> {
        let (owner, requirement) = self.trait_machine_signature(symbol)?;
        let declaration = self
            .closed_requirement_application(symbol)
            .map_or(symbol, |closed| closed.template);
        let declared_in_owner = self
            .trait_machine_signatures(owner)
            .iter()
            .any(|signature| signature.symbol == declaration);
        let owner_has_static_parameters =
            !self.trait_type_parameters(owner).is_empty() || !owner.lifetime_parameters.is_empty();
        Some(BoundaryRequirementSummary {
            owner_symbol: owner.symbol,
            owner_is_boundary: owner.is_boundary,
            owner_has_static_parameters,
            requirement_symbol: requirement.symbol,
            declared_in_owner,
            callable_identity: self.trait_requirement_callable_identity_text(owner, requirement),
        })
    }

    fn closed_requirement_application(
        &self,
        symbol: SymbolHandle,
    ) -> Option<ClosedRequirementApplicationSummary> {
        let closed = source_state::TypedTrees::closed_requirement_application(self, symbol)?;
        Some(ClosedRequirementApplicationSummary {
            template: closed.template,
            declaring_trait: closed.declaring_trait,
            signature_symbol: symbol,
        })
    }

    fn product_requirement_application(
        &self,
        application: ProviderApplicationId,
    ) -> Result<ClosedRequirementApplicationSummary, String> {
        let closed = source_state::TypedTrees::product_requirement_application(
            self,
            source_application(application),
        )?;
        Ok(ClosedRequirementApplicationSummary {
            template: closed.template,
            declaring_trait: closed.declaring_trait,
            signature_symbol: closed.signature.symbol,
        })
    }

    fn requirement_application_matches_owner_scope(
        &self,
        requirement: SymbolHandle,
        owner: SymbolHandle,
    ) -> bool {
        let Some((trait_definition, _)) = self.trait_machine_signature(requirement) else {
            return false;
        };
        if trait_definition.symbol != owner {
            return false;
        }
        let scope =
            source_state::trait_definition::AppliedTraitScope::abstract_scope(trait_definition);
        self.requirement_application_matches_contract_scope(requirement, &scope)
    }
}

impl NativeBuildSupply {
    fn materialization_with_identity(
        &self,
        requirement_identity: String,
    ) -> build_model::receipts::NativeBindingMaterialization {
        build_model::receipts::NativeBindingMaterialization {
            requirement_identity,
            service_declaration: self.selection.service_declaration,
            target: self.selection.target.canonical_name().to_owned(),
            locator: self.selection.locator.clone(),
            producer_identity: self.selection.producer.callable_identity.clone(),
            supplier_package: self.selection.supplier_package,
            source_occurrence_digest: self.selection.source_occurrence_digest,
            evaluation: std::sync::Arc::clone(&self.evaluation),
        }
    }

    pub fn materialization(&self) -> build_model::receipts::NativeBindingMaterialization {
        self.materialization_with_identity(self.selection.requirement_identity.clone())
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn materialization_for(
        &self,
        typed: &source_state::TypedTrees,
        requirement: SymbolHandle,
    ) -> Result<Option<build_model::receipts::NativeBindingMaterialization>, String> {
        self.materialization_for_with(typed, requirement)
    }

    /// Source-free materialization lookup backed by [`NativeBindingRequirementLookup`].
    pub fn materialization_for_with(
        &self,
        lookup: &dyn NativeBindingRequirementLookup,
        requirement: SymbolHandle,
    ) -> Result<Option<build_model::receipts::NativeBindingMaterialization>, String> {
        let Some(identity) = self
            .selection
            .requirement_identity_for_with(lookup, requirement)?
        else {
            return Ok(None);
        };
        Ok(Some(self.materialization_with_identity(identity)))
    }
}

impl NativeBindingSelection {
    /// A binding of a generic method supplies its checked applications. An
    /// explicitly applied binding still supplies only that exact application.
    /// The original Build occurrence and evaluation remain the binding's origin.
    #[cfg(feature = "legacy-typed-trees")]
    pub fn requirement_identity_for(
        &self,
        typed: &source_state::TypedTrees,
        requirement: SymbolHandle,
    ) -> Result<Option<String>, String> {
        self.requirement_identity_for_with(typed, requirement)
    }

    /// Source-free requirement identity resolution backed by
    /// [`NativeBindingRequirementLookup`].
    pub fn requirement_identity_for_with(
        &self,
        lookup: &dyn NativeBindingRequirementLookup,
        requirement: SymbolHandle,
    ) -> Result<Option<String>, String> {
        if requirement != self.requirement {
            if self.application.is_some() {
                return Ok(None);
            }
            let Some(closed) = lookup.closed_requirement_application(requirement) else {
                return Ok(None);
            };
            if closed.template != self.requirement || closed.declaring_trait != self.subject {
                return Ok(None);
            }
        }
        require_canonical_requirement_with(self, lookup)?;
        let authored = lookup
            .requirement_summary(self.requirement)
            .ok_or("native binding lost its authored requirement signature")?;
        if authored.callable_identity != self.requirement_identity {
            return Err("native binding lost its checked requirement identity".into());
        }
        if requirement != self.requirement
            && !lookup
                .requirement_application_matches_owner_scope(requirement, authored.owner_symbol)
        {
            return Err("native binding application changed its declaring trait scope".into());
        }
        let actual = lookup
            .requirement_summary(requirement)
            .filter(|actual| {
                actual.owner_symbol == authored.owner_symbol
                    && actual.requirement_symbol == requirement
            })
            .ok_or("native binding application lost its exact requirement signature")?;
        Ok(Some(actual.callable_identity))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProviderSelectionIdentity {
    pub symbol: SymbolHandle,
    pub application: ProviderApplicationId,
    pub applied: bool,
    pub application_identity: Option<String>,
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub canonical_path: String,
    pub authored_path: String,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProviderOperatorFamilyCoordinate {
    pub symbol: SymbolHandle,
    pub requirement_identity: String,
    pub static_parameter_count: usize,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProviderOperatorFamilySelection {
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub canonical_path: String,
    pub authored_path: String,
    coordinates: Vec<ProviderOperatorFamilyCoordinate>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProviderSelectionSubject {
    BoundaryTrait(ProviderSelectionIdentity),
    BoundaryRequirement(ProviderSelectionIdentity),
    BoundaryOperatorFamily(ProviderOperatorFamilySelection),
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProviderSelection {
    pub target: Option<ProductTarget>,
    pub subject: ProviderSelectionSubject,
    pub provider_type: ProviderSelectionIdentity,
    /// Constant declarations used to name the record, starting at the Build operand.
    pub record_constants: Vec<SymbolHandle>,
    pub composition_mode: CompositionMode,
    pub origin: source_declarations::declaration_selection::BuildSelectionOrigin,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetProviderDefaults {
    pub target: Option<String>,
    pub machines: Vec<symbols::SymbolHandle>,
    pub selections: Vec<ProviderSelection>,
}
impl ProviderOperatorFamilySelection {
    pub fn new(
        package: Option<semantic_vocabulary::PackageKeyIdentity>,
        canonical_path: String,
        authored_path: String,
        mut coordinates: Vec<ProviderOperatorFamilyCoordinate>,
    ) -> Result<Self, String> {
        if coordinates.is_empty() {
            return Err(format!(
                "boundary-operator family `{authored_path}` contains no applicable coordinates"
            ));
        }
        coordinates.sort_unstable_by(|left, right| {
            left.requirement_identity.cmp(&right.requirement_identity)
        });
        for pair in coordinates.windows(2) {
            if pair[0].requirement_identity == pair[1].requirement_identity {
                return Err(format!(
                    "boundary-operator family `{authored_path}` contains ambiguous coordinate `{}`",
                    pair[0].requirement_identity
                ));
            }
        }
        Ok(Self {
            package,
            canonical_path,
            authored_path,
            coordinates,
        })
    }
    pub fn coordinates(&self) -> &[ProviderOperatorFamilyCoordinate] {
        &self.coordinates
    }
}
impl ProviderSelectionSubject {
    pub fn package(&self) -> Option<semantic_vocabulary::PackageKeyIdentity> {
        match self {
            Self::BoundaryTrait(identity) | Self::BoundaryRequirement(identity) => identity.package,
            Self::BoundaryOperatorFamily(family) => family.package,
        }
    }
    pub fn canonical_path(&self) -> &str {
        match self {
            Self::BoundaryTrait(identity) | Self::BoundaryRequirement(identity) => {
                &identity.canonical_path
            }
            Self::BoundaryOperatorFamily(family) => &family.canonical_path,
        }
    }
    pub fn authored_path(&self) -> &str {
        match self {
            Self::BoundaryTrait(identity) | Self::BoundaryRequirement(identity) => {
                &identity.authored_path
            }
            Self::BoundaryOperatorFamily(family) => &family.authored_path,
        }
    }
    pub fn same_declaration_as(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::BoundaryTrait(left), Self::BoundaryTrait(right)) => {
                left.symbol == right.symbol
                    && left.application_identity == right.application_identity
            }
            (Self::BoundaryRequirement(left), Self::BoundaryRequirement(right)) => {
                left.symbol == right.symbol
                    && left.application_identity == right.application_identity
            }
            (Self::BoundaryOperatorFamily(left), Self::BoundaryOperatorFamily(right)) => {
                left.package == right.package && left.canonical_path == right.canonical_path
            }
            _ => false,
        }
    }
}

#[cfg(feature = "legacy-typed-trees")]
pub fn application_id(
    handle: arena::Handle<source_state::product_operand::ProductOperandApplication>,
) -> ProviderApplicationId {
    ProviderApplicationId::from_parts(handle.arena_index(), handle.generation())
}

#[cfg(feature = "legacy-typed-trees")]
pub fn source_application(
    id: ProviderApplicationId,
) -> arena::Handle<source_state::product_operand::ProductOperandApplication> {
    arena::Handle::from_parts(id.arena_index(), id.generation())
}

/// Publication needs the same boundary and closed arguments that Build
/// selected. The evaluation receipt separately authenticates the locator.
#[cfg(feature = "legacy-typed-trees")]
pub fn require_canonical_requirement(
    selection: &NativeBindingSelection,
    typed: &source_state::TypedTrees,
) -> Result<(), String> {
    require_canonical_requirement_with(selection, typed)
}

/// Source-free canonical requirement validation backed by
/// [`NativeBindingRequirementLookup`].
pub fn require_canonical_requirement_with(
    selection: &NativeBindingSelection,
    lookup: &dyn NativeBindingRequirementLookup,
) -> Result<(), String> {
    let (subject, requirement) = requirement_owner_with(lookup, selection.requirement)?;
    if subject != selection.subject {
        return Err("native binding changes its declaring boundary trait".into());
    }
    if let Some(application) = selection.application {
        let closed = lookup.product_requirement_application(application)?;
        if closed.declaring_trait != subject || closed.signature_symbol != requirement {
            return Err("native binding application selects another closed requirement".into());
        }
    } else if lookup.closed_requirement_application(requirement).is_some() {
        return Err("native binding lost its complete requirement application".into());
    }
    Ok(())
}

/// The boundary trait that declares `symbol` as one of its requirements. A
/// boundary with static parameters is bound only as a complete application.
#[cfg(feature = "legacy-typed-trees")]
pub fn requirement_owner(
    typed: &source_state::TypedTrees,
    symbol: SymbolHandle,
) -> Result<(SymbolHandle, SymbolHandle), String> {
    requirement_owner_with(typed, symbol)
}

/// Source-free boundary requirement owner lookup backed by
/// [`NativeBindingRequirementLookup`].
pub fn requirement_owner_with(
    lookup: &dyn NativeBindingRequirementLookup,
    symbol: SymbolHandle,
) -> Result<(SymbolHandle, SymbolHandle), String> {
    let summary = lookup
        .requirement_summary(symbol)
        .filter(|summary| summary.owner_is_boundary && summary.requirement_symbol == symbol)
        .ok_or("native binding requirement lost its exact boundary declaration")?;
    if !summary.declared_in_owner {
        return Err("native binding requirement has no exact declaring requirement".into());
    }
    if summary.owner_has_static_parameters {
        return Err("native binding needs its complete declaring trait application".into());
    }
    Ok((summary.owner_symbol, symbol))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sym(raw: u32) -> SymbolHandle {
        SymbolHandle::from_parts(raw, 1)
    }

    fn pkg(tag: u8) -> PackageKeyIdentity {
        let mut digest = [0u8; 32];
        digest[0] = tag;
        PackageKeyIdentity::from_digest(digest).expect("non-zero package key")
    }

    #[test]
    fn provider_application_id_round_trips_and_validates() {
        let default = ProviderApplicationId::default();
        assert!(!default.is_valid());
        assert_eq!(default.arena_index(), 0);
        assert_eq!(default.generation(), 0);

        let id = ProviderApplicationId::from_parts(7, 3);
        assert!(id.is_valid());
        assert_eq!(id.arena_index(), 7);
        assert_eq!(id.generation(), 3);
    }

    #[test]
    fn operator_family_selection_sorts_and_rejects_empty_or_ambiguous() {
        assert!(
            ProviderOperatorFamilySelection::new(
                None,
                "pkg::Ops".into(),
                "Ops".into(),
                Vec::new(),
            )
            .is_err()
        );

        let family = ProviderOperatorFamilySelection::new(
            Some(pkg(1)),
            "pkg::Ops".into(),
            "Ops".into(),
            vec![
                ProviderOperatorFamilyCoordinate {
                    symbol: sym(3),
                    requirement_identity: "op::c".into(),
                    static_parameter_count: 1,
                },
                ProviderOperatorFamilyCoordinate {
                    symbol: sym(1),
                    requirement_identity: "op::a".into(),
                    static_parameter_count: 2,
                },
                ProviderOperatorFamilyCoordinate {
                    symbol: sym(2),
                    requirement_identity: "op::b".into(),
                    static_parameter_count: 0,
                },
            ],
        )
        .expect("sorted unique coordinates");
        let ordered: Vec<_> = family
            .coordinates()
            .iter()
            .map(|c| c.requirement_identity.as_str())
            .collect();
        assert_eq!(ordered, ["op::a", "op::b", "op::c"]);

        // Duplicate requirement_identity rejected as ambiguous.
        assert!(
            ProviderOperatorFamilySelection::new(
                Some(pkg(1)),
                "pkg::Ops".into(),
                "Ops".into(),
                vec![
                    ProviderOperatorFamilyCoordinate {
                        symbol: sym(1),
                        requirement_identity: "op::b".into(),
                        static_parameter_count: 0,
                    },
                    ProviderOperatorFamilyCoordinate {
                        symbol: sym(2),
                        requirement_identity: "op::b".into(),
                        static_parameter_count: 0,
                    },
                ],
            )
            .is_err()
        );
    }

    #[test]
    fn provider_selection_subject_compares_declarations_by_kind() {
        let id = ProviderSelectionIdentity {
            symbol: sym(50),
            application: ProviderApplicationId::from_parts(1, 1),
            applied: true,
            application_identity: Some("<u64>".into()),
            package: Some(pkg(9)),
            canonical_path: "pkg::Clock".into(),
            authored_path: "Clock".into(),
        };
        let t1 = ProviderSelectionSubject::BoundaryTrait(id.clone());
        let mut id_diff = id.clone();
        id_diff.application_identity = Some("<u32>".into());
        let t2 = ProviderSelectionSubject::BoundaryTrait(id_diff);
        let req = ProviderSelectionSubject::BoundaryRequirement(id.clone());

        assert!(t1.same_declaration_as(&ProviderSelectionSubject::BoundaryTrait(id)));
        assert!(!t1.same_declaration_as(&t2));
        assert!(!t1.same_declaration_as(&req));
        assert_eq!(t1.package(), Some(pkg(9)));
        assert_eq!(t1.canonical_path(), "pkg::Clock");
        assert_eq!(t1.authored_path(), "Clock");

        let mk_fam = |tag| {
            ProviderSelectionSubject::BoundaryOperatorFamily(
                ProviderOperatorFamilySelection::new(
                    Some(pkg(tag)),
                    "pkg::Clock".into(),
                    "Clock".into(),
                    vec![ProviderOperatorFamilyCoordinate {
                        symbol: sym(1),
                        requirement_identity: "op::a".into(),
                        static_parameter_count: 0,
                    }],
                )
                .unwrap(),
            )
        };
        assert!(mk_fam(5).same_declaration_as(&mk_fam(5)));
        assert!(!mk_fam(5).same_declaration_as(&mk_fam(6)));
    }

    #[derive(Default)]
    struct StubRequirementLookup {
        summaries: Vec<BoundaryRequirementSummary>,
        closed_applications: Vec<(SymbolHandle, ClosedRequirementApplicationSummary)>,
        product_applications: Vec<(ProviderApplicationId, ClosedRequirementApplicationSummary)>,
        scope_matches: bool,
    }

    impl NativeBindingRequirementLookup for StubRequirementLookup {
        fn requirement_summary(&self, symbol: SymbolHandle) -> Option<BoundaryRequirementSummary> {
            self.summaries
                .iter()
                .find(|entry| entry.requirement_symbol == symbol)
                .cloned()
        }

        fn closed_requirement_application(
            &self,
            symbol: SymbolHandle,
        ) -> Option<ClosedRequirementApplicationSummary> {
            self.closed_applications
                .iter()
                .find(|(key, _)| *key == symbol)
                .map(|(_, summary)| *summary)
        }

        fn product_requirement_application(
            &self,
            application: ProviderApplicationId,
        ) -> Result<ClosedRequirementApplicationSummary, String> {
            self.product_applications
                .iter()
                .find(|(key, _)| *key == application)
                .map(|(_, summary)| *summary)
                .ok_or_else(|| "missing product requirement application".into())
        }

        fn requirement_application_matches_owner_scope(
            &self,
            _requirement: SymbolHandle,
            _owner: SymbolHandle,
        ) -> bool {
            self.scope_matches
        }
    }

    #[test]
    fn source_free_requirement_lookup_validates_direct_and_applied_bindings() {
        let owner = sym(10);
        let template_req = sym(11);
        let applied_req = sym(12);
        let lookup = StubRequirementLookup {
            summaries: vec![
                BoundaryRequirementSummary {
                    owner_symbol: owner,
                    owner_is_boundary: true,
                    owner_has_static_parameters: false,
                    requirement_symbol: template_req,
                    declared_in_owner: true,
                    callable_identity: "pkg::Boundary::op".into(),
                },
                BoundaryRequirementSummary {
                    owner_symbol: owner,
                    owner_is_boundary: true,
                    owner_has_static_parameters: false,
                    requirement_symbol: applied_req,
                    declared_in_owner: true,
                    callable_identity: "pkg::Boundary::op<u64>".into(),
                },
            ],
            closed_applications: vec![(
                applied_req,
                ClosedRequirementApplicationSummary {
                    template: template_req,
                    declaring_trait: owner,
                    signature_symbol: applied_req,
                },
            )],
            product_applications: Vec::new(),
            scope_matches: true,
        };

        let selection = NativeBindingSelection {
            application: None,
            subject: owner,
            requirement: template_req,
            requirement_identity: "pkg::Boundary::op".into(),
            service_declaration: [1; 32],
            target: ProductTarget::from_canonical_name("linux_x86_64").expect("valid target"),
            locator: semantic_vocabulary::NativeBindingLocator::Syscall { number: 1 },
            producer: NativeBindingProducer {
                callable_identity: "build::bind".into(),
                package: pkg(1),
                declaration_path: "build::bind".into(),
            },
            source_occurrence_digest: [3; 32],
            supplier_package: pkg(1),
            source_span: source_text::SourceSpan::default(),
        };

        assert_eq!(
            requirement_owner_with(&lookup, template_req).expect("valid boundary owner"),
            (owner, template_req)
        );
        assert!(require_canonical_requirement_with(&selection, &lookup).is_ok());
        assert_eq!(
            selection
                .requirement_identity_for_with(&lookup, template_req)
                .expect("direct requirement resolves"),
            Some("pkg::Boundary::op".to_owned())
        );
        assert_eq!(
            selection
                .requirement_identity_for_with(&lookup, applied_req)
                .expect("applied generic requirement resolves"),
            Some("pkg::Boundary::op<u64>".to_owned())
        );

        // Fail closed when the declaring trait scope no longer matches.
        let mismatched_scope = StubRequirementLookup {
            scope_matches: false,
            ..lookup
        };
        assert!(
            selection
                .requirement_identity_for_with(&mismatched_scope, applied_req)
                .is_err()
        );
    }
}
