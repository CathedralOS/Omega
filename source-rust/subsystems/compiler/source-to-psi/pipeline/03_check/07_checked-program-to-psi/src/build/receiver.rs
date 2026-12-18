// Verifies that a Build entry machine's sole parameter is an executable mutable borrow of the toolchain `BuildPlan` type for the `build` module.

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
    pub selected: symbols::SymbolHandle, // Entry machine symbol chosen for this Build activation.
    pub is_free_root_machine: bool,      // Must be a free machine, not a trait/type member.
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
        // Name matching alone is not enough — user code can declare its own
        // `data BuildPlan`. Require toolchain origin and the Build prelude path
        // so only the real host carrier is accepted.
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
    invocation: InvocationCodeScope, // Must match the target module's invocation scope at lend time.
    machine: MachineId,              // Published entry machine holding the receiver parameter.
    receiver: StructuralParameterDeclaration,
    storage_identity: String, // Canonical storage identity of `BuildPlan` in this module.
    declaration_identity: String, // Canonical semantic declaration identity of the entry machine.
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
