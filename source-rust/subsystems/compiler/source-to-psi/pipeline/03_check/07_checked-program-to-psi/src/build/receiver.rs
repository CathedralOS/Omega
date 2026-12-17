//! The checked source entry identifies the one published parameter that may borrow the host’s BuildPlan.

#[cfg(feature = "legacy-typed-trees")]
use crate::AcceptedTerminalSource;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::{
    FrozenTypedTrees, TypedTrees, machine::Machine, types::TypeReferenceNode,
};
use semantic_vocabulary::{MachineId, StructuralTypeId};
use terminal_psi::{
    InvocationCodeScope, StructuralAccess, StructuralParameterDeclaration, TerminalModule,
};

/// Source-free view of one emitted structural record's declaration and storage
/// identity, used to validate a Build entry's `BuildPlan` receiver without
/// reading `FrozenTypedTrees`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuildReceiverRecordSummary<'a> {
    pub record: StructuralTypeId,
    pub declaration: symbols::SymbolHandle,
    pub storage_identity: &'a str,
}

/// Source context for verifying that a selected Build entry machine is a free
/// machine whose single entry parameter is an executable mutable borrow of the
/// exact toolchain `BuildPlan` type.
pub trait BuildReceiverSourceContext {
    fn build_plan_receiver_symbol(
        &self,
        selected: symbols::SymbolHandle,
    ) -> Result<symbols::SymbolHandle, String>;
}

impl<T: BuildReceiverSourceContext + ?Sized> BuildReceiverSourceContext for std::sync::Arc<T> {
    fn build_plan_receiver_symbol(
        &self,
        selected: symbols::SymbolHandle,
    ) -> Result<symbols::SymbolHandle, String> {
        (**self).build_plan_receiver_symbol(selected)
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl BuildReceiverSourceContext for TypedTrees {
    fn build_plan_receiver_symbol(
        &self,
        selected: symbols::SymbolHandle,
    ) -> Result<symbols::SymbolHandle, String> {
        let machine = self
            .machine(selected)
            .ok_or("prepared Build program lost its selected entry")?;
        source_receiver(self, machine)
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl BuildReceiverSourceContext for FrozenTypedTrees {
    fn build_plan_receiver_symbol(
        &self,
        selected: symbols::SymbolHandle,
    ) -> Result<symbols::SymbolHandle, String> {
        let typed: &TypedTrees = self;
        typed.build_plan_receiver_symbol(selected)
    }
}

/// Fail-closed [`BuildReceiverSourceContext`] for source-free publications
/// that carry no Build entry receiver metadata.
#[derive(Debug, Default, Clone, Copy)]
pub struct SourceFreeBuildReceiverContext;

impl BuildReceiverSourceContext for SourceFreeBuildReceiverContext {
    fn build_plan_receiver_symbol(
        &self,
        _selected: symbols::SymbolHandle,
    ) -> Result<symbols::SymbolHandle, String> {
        Err("Build entry receiver metadata is unavailable in source-free context".into())
    }
}

/// Pre-checked [`BuildReceiverSourceContext`] backed by a single flat
/// `(selected, build_plan_symbol)` pair rather than `FrozenTypedTrees`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StaticBuildReceiverContext {
    pub selected: symbols::SymbolHandle,
    pub build_plan_symbol: symbols::SymbolHandle,
}

impl BuildReceiverSourceContext for StaticBuildReceiverContext {
    fn build_plan_receiver_symbol(
        &self,
        selected: symbols::SymbolHandle,
    ) -> Result<symbols::SymbolHandle, String> {
        if selected == self.selected {
            Ok(self.build_plan_symbol)
        } else {
            Err("prepared Build program lost its selected entry".into())
        }
    }
}

/// Flat, AST-free summary of one entry-state parameter for [`SideTableBuildReceiverContext`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuildReceiverParameterFact<'a> {
    pub is_const: bool,
    pub is_erased: bool,
    pub reference_access: Option<language_core::ReferenceAccess>,
    pub referee_symbol: Option<symbols::SymbolHandle>,
    pub referee_is_data: bool,
    pub referee_name: &'a str,
    pub referee_source_id: Option<source_text::SourceId>,
}

/// Side-table [`BuildReceiverSourceContext`] backed by flat parameter facts and
/// [`source_symbol_table::source_inputs::SourceMap`] without `FrozenTypedTrees`
/// or `SyntaxTrees`.
pub struct SideTableBuildReceiverContext<'a> {
    pub sources: &'a source_symbol_table::source_inputs::SourceMap,
    pub selected: symbols::SymbolHandle,
    pub is_free_root_machine: bool,
    pub has_entry_state: bool,
    pub entry_parameters: &'a [BuildReceiverParameterFact<'a>],
}

impl BuildReceiverSourceContext for SideTableBuildReceiverContext<'_> {
    fn build_plan_receiver_symbol(
        &self,
        selected: symbols::SymbolHandle,
    ) -> Result<symbols::SymbolHandle, String> {
        if selected != self.selected {
            return Err("prepared Build program lost its selected entry".into());
        }
        if !self.is_free_root_machine {
            return Err("Build entry must be a free machine in the selected Build source".into());
        }
        if !self.has_entry_state {
            return Err("Build entry has no source entry state".into());
        }
        let [parameter] = self.entry_parameters else {
            return Err("Build activation requires its one original BuildPlan parameter".into());
        };
        if parameter.is_const
            || parameter.is_erased
            || parameter.reference_access != Some(language_core::ReferenceAccess::Mutable)
        {
            return Err("Build entry requires an executable mutable borrow of BuildPlan".into());
        }
        let Some(build_plan_symbol) = parameter.referee_symbol else {
            return Err("Build entry receiver must name the exact toolchain BuildPlan type".into());
        };
        if !parameter.referee_is_data || parameter.referee_name != "BuildPlan" {
            return Err("Build entry receiver must name the exact toolchain BuildPlan type".into());
        }
        let is_toolchain_build_prelude = parameter
            .referee_source_id
            .and_then(|source_id| self.sources.get(source_id))
            .is_some_and(|file| {
                file.origin == source_admission::SourceOrigin::Toolchain
                    && source_admission::source_identity::is_build_prelude_path(&file.path)
            });
        if !is_toolchain_build_prelude {
            return Err("Build entry receiver must name the exact toolchain BuildPlan type".into());
        }
        Ok(build_plan_symbol)
    }
}

/// Identifies the parameter the host may lend its Build to after source checking.
#[derive(Debug)]
pub struct CheckedBuildReceiver {
    invocation: InvocationCodeScope,
    machine: MachineId,
    receiver: StructuralParameterDeclaration,
    storage_identity: String,
    declaration_identity: String,
}

#[cfg(feature = "legacy-typed-trees")]
fn source_receiver(typed: &TypedTrees, machine: &Machine) -> Result<symbols::SymbolHandle, String> {
    let parent = typed.symbols.get(machine.symbol).parent;
    if !parent.is_valid()
        || !matches!(
            typed.symbols.get(parent).kind,
            symbols::SymbolKind::Root | symbols::SymbolKind::Module
        )
        || machine.attached_data.is_some()
    {
        return Err("Build entry must be a free machine in the selected Build source".into());
    }
    let entry = typed
        .machine_states(machine)
        .first()
        .ok_or("Build entry has no source entry state")?;
    let Some([parameter]) = typed.state_parameters(entry).as_array() else {
        return Err("Build activation requires its one original BuildPlan parameter".into());
    };
    if parameter.is_const || parameter.relevance.is_erased() {
        return Err("Build entry requires an executable mutable borrow of BuildPlan".into());
    }
    let TypeReferenceNode::Reference {
        referee,
        access: language_core::ReferenceAccess::Mutable,
        ..
    } = typed
        .type_reference_table
        .type_reference(parameter.type_reference)
    else {
        return Err("Build entry requires an executable mutable borrow of BuildPlan".into());
    };
    let TypeReferenceNode::Named { symbol, .. } =
        typed.type_reference_table.type_reference(*referee)
    else {
        return Err("Build entry receiver must name the exact toolchain BuildPlan type".into());
    };
    if !typed.is_exact_toolchain_build_prelude_data(*symbol, "BuildPlan") {
        return Err("Build entry receiver must name the exact toolchain BuildPlan type".into());
    }
    Ok(*symbol)
}

/// Validate and construct a [`CheckedBuildReceiver`] from checked module and
/// source-record metadata via [`BuildReceiverSourceContext`], without reading
/// `FrozenTypedTrees` directly.
#[cfg(feature = "legacy-typed-trees")]
pub fn check_build_receiver(
    module: &TerminalModule,
    entry_id: Option<MachineId>,
    is_invocation: bool,
    entry_symbol: Option<symbols::SymbolHandle>,
    source_records: &[BuildReceiverRecordSummary<'_>],
    selected: symbols::SymbolHandle,
    source: &dyn BuildReceiverSourceContext,
) -> Result<CheckedBuildReceiver, String> {
    let entry_id = entry_id
        .filter(|_| is_invocation && entry_symbol == Some(selected))
        .ok_or("Build entry differs from its accepted invocation root")?;
    let build = source.build_plan_receiver_symbol(selected)?;
    let entry = module
        .machine(entry_id)
        .ok_or("Build entry has no accepted machine")?;
    let [parameter] = entry.structural_parameters.as_slice() else {
        return Err("Build activation requires its one original structural receiver".into());
    };
    if !entry.parameters.is_empty()
        || entry.parameter_order != [terminal_psi::BoundaryParameterKind::Structural]
        || parameter.position != 0
        || parameter.access != StructuralAccess::MutableBorrow
    {
        return Err("accepted Build entry lost its one mutable Build receiver".into());
    }
    let mut records = source_records
        .iter()
        .filter(|row| row.record == parameter.structural_type);
    let (Some(record), None) = (records.next(), records.next()) else {
        return Err("accepted Build receiver has no unique source record".into());
    };
    if record.declaration != build {
        return Err(
            "accepted Build receiver differs from the exact toolchain Build declaration".into(),
        );
    }
    let storage = terminal_psi::find_structural_type(
        &module.types.structural_types,
        parameter.structural_type,
    )
    .ok_or("accepted Build receiver has no storage declaration")?;
    if module.identities.text(storage.identity) != Some(record.storage_identity) {
        return Err("accepted Build receiver lost its source storage identity".into());
    }
    let declaration_identity = entry
        .declaration
        .as_ref()
        .and_then(|declaration| module.identities.text(declaration.semantic_declaration))
        .ok_or("accepted Build entry has no checked semantic declaration")?
        .to_owned();
    Ok(CheckedBuildReceiver {
        invocation: module
            .identities
            .invocation_scope()
            .cloned()
            .ok_or("Build receiver has no accepted invocation owner")?,
        machine: entry.id,
        receiver: parameter.clone(),
        storage_identity: record.storage_identity.to_owned(),
        declaration_identity,
    })
}

#[cfg(feature = "legacy-typed-trees")]
impl AcceptedTerminalSource {
    /// Identify the toolchain BuildPlan borrow on this invocation's selected source declaration.
    pub fn build_receiver(
        &self,
        selected: symbols::SymbolHandle,
    ) -> Result<CheckedBuildReceiver, String> {
        let elaboration = self.closure().elaboration();
        let entry_id = self.entry();
        let entry_symbol = entry_id.and_then(|id| elaboration.machines.get(id).copied());
        let records: Vec<BuildReceiverRecordSummary<'_>> = self
            .source_records()
            .iter()
            .map(|row| BuildReceiverRecordSummary {
                record: row.record,
                declaration: row.declaration,
                storage_identity: row.storage_identity.as_str(),
            })
            .collect();
        check_build_receiver(
            &elaboration.module,
            entry_id,
            self.is_invocation(),
            entry_symbol,
            &records,
            selected,
            self.source().as_ref(),
        )
    }
}

impl CheckedBuildReceiver {
    /// Check the actual invocation before the host lends its Build to this parameter.
    pub fn parameter_for<'module>(
        &self,
        module: &'module TerminalModule,
    ) -> Result<&'module StructuralParameterDeclaration, String> {
        if module.identities.invocation_scope() != Some(&self.invocation)
            || module.entry
                != Some(semantic_vocabulary::TargetMachineCallable::Machine(
                    self.machine,
                ))
        {
            return Err("Build receiver belongs to a different accepted invocation".into());
        }
        let entry = module
            .machine(self.machine)
            .ok_or("published Build entry is absent")?;
        let declaration = entry
            .declaration
            .as_ref()
            .ok_or("published Build entry lost its declaration")?;
        if module.identities.text(declaration.semantic_declaration)
            != Some(self.declaration_identity.as_str())
        {
            return Err(
                "published Build entry differs from its admitted source declaration".into(),
            );
        }
        let [parameter] = entry.structural_parameters.as_slice() else {
            return Err("published Build entry lost its one receiver".into());
        };
        if !entry.parameters.is_empty()
            || entry.parameter_order != [terminal_psi::BoundaryParameterKind::Structural]
            || parameter.position != 0
            || parameter != &self.receiver
            || parameter.access != StructuralAccess::MutableBorrow
        {
            return Err("published Build entry differs from its admitted mutable receiver".into());
        }
        let storage = terminal_psi::find_structural_type(
            &module.types.structural_types,
            self.receiver.structural_type,
        )
        .ok_or("published Build receiver has no storage declaration")?;
        if module.identities.text(storage.identity) != Some(self.storage_identity.as_str()) {
            return Err(
                "published Build receiver differs from its admitted storage identity".into(),
            );
        }
        Ok(parameter)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BuildReceiverRecordSummary, SourceFreeBuildReceiverContext, StaticBuildReceiverContext,
        check_build_receiver,
    };
    use semantic_vocabulary::{
        BlockId, ContractId, EdgeId, MachineId, PlaceId, StructuralTypeId, TargetMachineCallable,
    };
    use terminal_psi::{
        Block, BoundaryParameterKind, CheckedMachineDeclaration, NominalDeclarationIdentity,
        StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityTableBuilder,
        TerminalModule, Terminator, TypeDeclarations,
    };

    fn test_handle(index: u32) -> symbols::SymbolHandle {
        symbols::SymbolHandle::from_parts(index, 1)
    }

    #[test]
    fn check_build_receiver_works_without_frozen_typed_trees() {
        let entry_id = MachineId::new(1).unwrap();
        let structural_id = StructuralTypeId::new(1).unwrap();
        let entry_block = BlockId::new(1).unwrap();
        let contract_id = ContractId::new(1).unwrap();
        let place_id = PlaceId::new(1).unwrap();
        let edge_id = EdgeId::new(1).unwrap();
        let entry_symbol = test_handle(10);
        let build_plan_symbol = test_handle(20);

        let mut identities = TerminalIdentityTableBuilder::for_invocation();
        let storage_identity = identities.intern("build::BuildPlan#storage");
        let declaration_identity = identities.intern("build::BuildPlan#decl");
        let entry_machine_id = identities.intern("build::entry");
        let entry_state_id = identities.intern("build::entry::start");
        let entry_semantic = identities.intern("build::entry#semantic");
        let entry_callable = identities.intern("build::entry#callable");
        let unit_result = identities.intern("unit");

        let mut module = TerminalModule {
            identities: identities.build(),
            types: TypeDeclarations {
                structural_types: vec![StructuralTypeDeclaration {
                    id: structural_id,
                    identity: storage_identity,
                    declaration_identity,
                    shape: StructuralTypeShape::Record {
                        fields: Vec::new(),
                        storage: terminal_psi::StructuralRecordStorage::Packed,
                    },
                    owns_linear_claim: false,
                    quotient_carrier: None,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: false,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    scalar_restriction: None,
                    requires: Vec::new(),
                }],
                ..Default::default()
            },
            entry: Some(TargetMachineCallable::Machine(entry_id)),
            ..TerminalModule::declarations()
        };
        let mut machine = crate::empty_test_machine(entry_id, entry_block, contract_id);
        machine.contract.declaration = Some(CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(entry_machine_id),
            state: NominalDeclarationIdentity::new(entry_state_id),
            semantic_declaration: entry_semantic,
            parameter_types: Vec::new(),
            callable: entry_callable,
            result_type: unit_result,
            contract: [0u8; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        });
        machine
            .contract
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place: place_id,
                position: 0,
                structural_type: structural_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::MutableBorrow,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            });
        machine
            .contract
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        machine.blocks.push(Block::plain(
            entry_block,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: edge_id,
                cleanup_actions: Vec::new(),
            },
        ));
        module.machines.push(machine);

        let records = [BuildReceiverRecordSummary {
            record: structural_id,
            declaration: build_plan_symbol,
            storage_identity: "build::BuildPlan#storage",
        }];

        // Fail closed when source-free context has no receiver metadata.
        let err = check_build_receiver(
            &module,
            Some(entry_id),
            true,
            Some(entry_symbol),
            &records,
            entry_symbol,
            &SourceFreeBuildReceiverContext,
        )
        .unwrap_err();
        assert!(err.contains("source-free"));

        // Succeed with flat StaticBuildReceiverContext (zero FrozenTypedTrees).
        let static_context = StaticBuildReceiverContext {
            selected: entry_symbol,
            build_plan_symbol,
        };
        let checked = check_build_receiver(
            &module,
            Some(entry_id),
            true,
            Some(entry_symbol),
            &records,
            entry_symbol,
            &static_context,
        )
        .expect("static build receiver context must validate without FrozenTypedTrees");
        let parameter = checked
            .parameter_for(&module)
            .expect("checked receiver must match published module");
        assert_eq!(parameter.structural_type, structural_id);
        assert_eq!(parameter.access, StructuralAccess::MutableBorrow);
    }

    #[test]
    fn side_table_build_receiver_context_validates_and_fails_closed() {
        use super::{
            BuildReceiverParameterFact, BuildReceiverSourceContext, SideTableBuildReceiverContext,
        };
        use source_admission::{SourceFile, SourceOrigin, SourceResolutionStratum};
        use source_provenance::DependencyScope;
        use source_symbol_table::source_inputs::SourceMap;
        use std::path::PathBuf;
        use std::sync::Arc;

        let make_file = |id: usize, path: &str, source: &str, origin: SourceOrigin| SourceFile {
            source_id: source_text::SourceId(id),
            path: PathBuf::from(path),
            package_root: PathBuf::new(),
            package_identity: None,
            dependency_scope: DependencyScope::Product,
            origin,
            resolution_stratum: SourceResolutionStratum::Base,
            source: Arc::from(source),
        };

        let prelude_id = source_text::SourceId(0);
        let user_spoof_id = source_text::SourceId(1);
        let sources = SourceMap::from_files(vec![
            make_file(
                0,
                "<build-prelude>",
                "data BuildPlan {}",
                SourceOrigin::Toolchain,
            ),
            make_file(1, "spoof.omg", "data BuildPlan {}", SourceOrigin::User),
        ]);

        let entry_symbol = test_handle(10);
        let build_plan_symbol = test_handle(20);
        let valid_param = [BuildReceiverParameterFact {
            is_const: false,
            is_erased: false,
            reference_access: Some(language_core::ReferenceAccess::Mutable),
            referee_symbol: Some(build_plan_symbol),
            referee_is_data: true,
            referee_name: "BuildPlan",
            referee_source_id: Some(prelude_id),
        }];

        // Positive case: free machine with `@mutable BuildPlan` from `<build-prelude>`.
        let valid_context = SideTableBuildReceiverContext {
            sources: &sources,
            selected: entry_symbol,
            is_free_root_machine: true,
            has_entry_state: true,
            entry_parameters: &valid_param,
        };
        assert_eq!(
            valid_context
                .build_plan_receiver_symbol(entry_symbol)
                .expect("valid side-table BuildPlan receiver must pass"),
            build_plan_symbol
        );

        // Negative twin 1: mismatched selected symbol fails closed.
        let err = valid_context
            .build_plan_receiver_symbol(test_handle(99))
            .unwrap_err();
        assert!(err.contains("lost its selected entry"));

        // Negative twin 2: shared `@BuildPlan` fails closed.
        let shared_param = [BuildReceiverParameterFact {
            reference_access: Some(language_core::ReferenceAccess::Shared),
            ..valid_param[0]
        }];
        let shared_context = SideTableBuildReceiverContext {
            entry_parameters: &shared_param,
            ..valid_context
        };
        let err = shared_context
            .build_plan_receiver_symbol(entry_symbol)
            .unwrap_err();
        assert!(err.contains("executable mutable borrow"));

        // Negative twin 3: zero parameters fails closed.
        let zero_context = SideTableBuildReceiverContext {
            entry_parameters: &[],
            ..valid_context
        };
        let err = zero_context
            .build_plan_receiver_symbol(entry_symbol)
            .unwrap_err();
        assert!(err.contains("one original BuildPlan parameter"));

        // Negative twin 4: user-authored `data BuildPlan {}` (not `<build-prelude>`) fails closed.
        let spoof_param = [BuildReceiverParameterFact {
            referee_source_id: Some(user_spoof_id),
            ..valid_param[0]
        }];
        let spoof_context = SideTableBuildReceiverContext {
            entry_parameters: &spoof_param,
            ..valid_context
        };
        let err = spoof_context
            .build_plan_receiver_symbol(entry_symbol)
            .unwrap_err();
        assert!(err.contains("exact toolchain BuildPlan type"));
    }
}
