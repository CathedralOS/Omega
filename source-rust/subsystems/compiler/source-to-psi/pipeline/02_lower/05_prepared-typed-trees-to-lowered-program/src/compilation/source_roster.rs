//! Scoped source roots and normalization selected by Build. The source owner
//! prepares and judges this roster before a product can publish its code.

use diagnostics::Diagnostic;
use lowered_source_publication::source_roster::SourceCompilationRoster;
use lowered_source_publication::{Compilation, LoweredSourcePublication};
use prepared_source::PreparedTypedTrees;
use terminal_check_tables::program::Elaboration;

/// Lower the exact roots and their normalizations over the frozen owner.
/// The lowered program retains the roster so a later publication cannot
/// substitute different roots.
pub(super) fn lower_roster(
    roster: SourceCompilationRoster,
    typed: PreparedTypedTrees,
) -> Result<LoweredSourcePublication, Vec<Diagnostic>> {
    lower_roster_demanded(roster, typed, None)
}

pub(super) fn lower_roster_concrete_witnesses(
    roster: SourceCompilationRoster,
    typed: PreparedTypedTrees,
    concrete_witnesses: &[usize],
) -> Result<LoweredSourcePublication, Vec<Diagnostic>> {
    Ok(lower_roster_closure_demanded(roster, &typed, None)?.finish(
        crate::compilation::MutableStubMode::Except(concrete_witnesses),
        None,
    ))
}

pub(super) fn lower_roster_demanded(
    roster: SourceCompilationRoster,
    typed: PreparedTypedTrees,
    demanded: Option<std::sync::Arc<crate::source_state::references::DeclarationSelection>>,
) -> Result<LoweredSourcePublication, Vec<Diagnostic>> {
    Ok(lower_roster_closure_demanded(roster, &typed, demanded)?.complete())
}

/// A roster lowered as far as its closure. Product provider settlement reads
/// the closure to decide whether the roster needs other providers or layouts;
/// only the roster it keeps is completed into a lowered program, so the
/// conformance witnesses of a discarded roster are never prepared.
pub struct LoweredRosterClosure<'source> {
    owner: &'source PreparedTypedTrees,
    roster: SourceCompilationRoster,
    prepared: crate::compilation::PreparedClosure<'source>,
}

/// Lower the closure of the exact roots and their normalizations over the
/// frozen owner (`LoweredRosterClosure`).
pub(super) fn lower_roster_closure(
    roster: SourceCompilationRoster,
    typed: &PreparedTypedTrees,
) -> Result<LoweredRosterClosure<'_>, Vec<Diagnostic>> {
    lower_roster_closure_demanded(roster, typed, None)
}

pub(super) fn lower_roster_closure_demanded(
    roster: SourceCompilationRoster,
    typed: &PreparedTypedTrees,
    demanded: Option<std::sync::Arc<crate::source_state::references::DeclarationSelection>>,
) -> Result<LoweredRosterClosure<'_>, Vec<Diagnostic>> {
    let address_type = roster.address_model.as_ref().map_or_else(
        semantic_vocabulary::IntegerType::supported_address_representation,
        |model| model.carrier.as_checking(),
    );
    let prepared = {
        let calling = roster.normalization.calling.borrow(typed.trees());
        crate::compilation::prepare_closure_with_address_type_and_demand(
            typed,
            Compilation {
                declaration_metadata: &roster.declaration_metadata,
                entries: roster.publication_entries(),
                subjects: std::slice::from_ref(&roster.subject),
                purpose: source_provenance::DependencyScope::Product,
                selected: &roster.selected,
                bindings: &roster.bindings,
                supplies: &roster.supplies,
                calling: calling.selection(),
                providers: roster.normalization.providers(typed.trees()),
            },
            terminal_codec::TerminalPublication::Portable,
            address_type,
            demanded,
        )?
    };
    Ok(LoweredRosterClosure {
        owner: typed,
        roster,
        prepared,
    })
}

impl<'source> LoweredRosterClosure<'source> {
    /// The frozen source the closure was lowered from.
    pub fn source(&self) -> &'source PreparedTypedTrees {
        self.owner
    }

    pub fn roster(&self) -> &SourceCompilationRoster {
        &self.roster
    }

    /// The lowered closure, when the bound shapes formed and reading it
    /// refused nothing.
    pub fn closure(&self) -> Option<&Elaboration> {
        self.prepared.closure()
    }

    /// The roster, for lowering again with more supplies.
    pub fn into_roster(self) -> SourceCompilationRoster {
        self.roster
    }

    /// Prepare everything the closure owes besides itself and bind the
    /// result to its source and roster. This is the lowered program
    /// [`crate::RosterLowering`] produces for the same roster.
    pub fn complete(self) -> LoweredSourcePublication {
        self.finish(crate::compilation::MutableStubMode::None, None)
    }

    /// The Product driver can retry this roster with concrete mutable callees
    /// when the conservative requirement lacks facts the witness needs.
    pub fn complete_with_mutable_stubs(self) -> LoweredSourcePublication {
        self.finish(crate::compilation::MutableStubMode::All, None)
    }

    /// Complete a product using the provider bodies chosen by target settlement.
    pub fn complete_with_settled_providers(
        self,
        synchronization_providers: Vec<(
            semantic_vocabulary::BoundaryMachineId,
            semantic_vocabulary::MachineId,
        )>,
    ) -> LoweredSourcePublication {
        self.finish(
            crate::compilation::MutableStubMode::All,
            Some(synchronization_providers),
        )
    }

    fn finish(
        self,
        mutable_stubs: crate::compilation::MutableStubMode<'_>,
        synchronization_providers: Option<
            Vec<(
                semantic_vocabulary::BoundaryMachineId,
                semantic_vocabulary::MachineId,
            )>,
        >,
    ) -> LoweredSourcePublication {
        let publication = terminal_codec::TerminalPublication::Portable;
        let purpose = if self.roster.inspection_root.is_some() {
            terminal_check_tables::RootPurpose::Inspection
        } else {
            terminal_check_tables::RootPurpose::Execution
        };
        let mut completed = self.prepared.complete(purpose, mutable_stubs);
        if let Some(synchronization_providers) = synchronization_providers
            && let terminal_check_tables::TerminalCompilation::Prepared(prepared) =
                &mut completed.program
        {
            prepared.synchronization_providers = synchronization_providers;
        }
        crate::compilation::bind_source(
            self.owner.clone(),
            publication,
            completed,
            Some(self.roster),
        )
    }
}
