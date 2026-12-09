//! Orchestrate reading, witness construction, body lowering, and storage-plan
//! finalization for Stage 05.

mod finish;
mod forms;
mod program;
mod storage;
mod witnesses;

#[cfg(test)]
pub(crate) use finish::{capture_source_questions, finish_reading};
pub(crate) use forms::{
    CalleeSummaries, CalleeSummary, is_generic_template, prepare_generic_forms, read_bodies,
    template_of,
};
#[cfg(any(test, feature = "test-support"))]
pub use forms::{
    elaborate, elaborate_alternatives, elaborate_closure, elaborate_for, elaborate_generic,
    elaborate_generic_forms,
};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use program::lower_generic;
#[cfg(test)]
pub(crate) use program::lower_program;
pub(crate) use program::prepare_call_components;
#[cfg(any(test, feature = "test-support"))]
pub use program::{lower_bodies, lower_generic};
#[cfg(test)]
pub(crate) use storage::install_storage_plan;
#[cfg(any(test, feature = "test-support"))]
pub use witnesses::{CallableDeclaration, elaborate_callable_witness, elaborate_witness};
pub(crate) use witnesses::{
    WitnessInputs, callable_refinement_body, prepare_callback_witness, prepare_witness,
    selected_witness_is_declared,
};

use crate::publication::PreparedProgram;
use crate::shared::SharedReading;
use crate::source_state::TypedTrees;
use crate::{Compilation, read};
use finish::{BodyScope, finish_reading_into};
use semantic_vocabulary::MachineId;
use terminal_check_tables::Refusal;

#[cfg(any(test, feature = "test-support"))]
pub(crate) fn elaborate_source_for<'source>(
    typed: &'source TypedTrees,
    compilation: Compilation<'_>,
    publication: terminal_codec::TerminalPublication,
    captures: SharedReading,
    domain_schemas: &[prepared_source::DomainSchema],
) -> Result<PreparedProgram<'source>, Vec<Refusal>> {
    elaborate_source_with_address_type_for(
        typed,
        compilation,
        publication,
        captures,
        domain_schemas,
        semantic_vocabulary::IntegerType::supported_address_representation(),
    )
}

#[cfg(any(test, feature = "test-support"))]
pub(crate) fn elaborate_source_with_address_type_for<'source>(
    typed: &'source TypedTrees,
    compilation: Compilation<'_>,
    publication: terminal_codec::TerminalPublication,
    captures: SharedReading,
    domain_schemas: &[prepared_source::DomainSchema],
    address_type: semantic_vocabulary::IntegerType,
) -> Result<PreparedProgram<'source>, Vec<Refusal>> {
    elaborate_source_with_address_type_and_demand_for(
        typed,
        compilation,
        publication,
        captures,
        domain_schemas,
        address_type,
        None,
    )
}

pub(crate) fn elaborate_source_with_address_type_and_demand_for<'source>(
    typed: &'source TypedTrees,
    compilation: Compilation<'_>,
    publication: terminal_codec::TerminalPublication,
    captures: SharedReading,
    domain_schemas: &[prepared_source::DomainSchema],
    address_type: semantic_vocabulary::IntegerType,
    demanded: Option<std::sync::Arc<crate::source_state::references::DeclarationSelection>>,
) -> Result<PreparedProgram<'source>, Vec<Refusal>> {
    let shared_for_warm = captures.clone();
    let mut program = read::Program::with_captures(typed, false, compilation.purpose, captures);
    program.address_type = address_type;
    program.local_summary_scope = Some(read::LocalSummaryScope::Compilation(
        compilation.subjects.to_vec(),
    ));
    program.demanded_toolchain_scope = demanded;
    program.publication = publication;
    program.declaration_metadata = compilation.declaration_metadata.to_vec();
    if let Some(providers) = compilation.providers {
        program.index_selected_boundary_providers(providers);
    }
    let first = MachineId::new(1).expect("1 is nonzero");
    let alone = |refused: Refusal| vec![refused];
    program
        .build_entry_context(first, compilation.purpose, compilation.entries)
        .map_err(alone)?;
    // Every claimed declaration and every body is read even after one is
    // refused, so one compilation names every machine the checker cannot
    // read yet (`read::Program::keep`). The first entry is the exception:
    // it is machine 1, the frame every other refusal is reported in.
    program.collected = Some(Vec::new());
    let parallel_machines = worker_budget::current_workers() > 1;
    let mut read_all_bodies = || -> Result<_, Vec<Refusal>> {
        let entry = if let Some((entry, others)) = compilation.entries.split_first() {
            let entry = program.machine(*entry).map_err(alone)?;
            program
                .fixed_contracts
                .push(read::FixedContract::Interface(entry));
            for other in others {
                match program.machine(*other) {
                    Ok(other) => program
                        .fixed_contracts
                        .push(read::FixedContract::Interface(other)),
                    Err(refused) => program.keep(Err(refused)).map_err(alone)?,
                }
            }
            Some(entry)
        } else {
            // A source check still claims every subject declaration. It creates
            // a declaration module, not an executable entry inferred from a name
            // or from whichever subject machine happens to be read first.
            None
        };
        for selected in compilation.selected {
            let read = program.selected_declarations(first, std::slice::from_ref(selected));
            program.keep(read).map_err(alone)?;
        }
        for supply in compilation.supplies {
            let read = program.supplied_slots(first, std::slice::from_ref(supply));
            program.keep(read).map_err(alone)?;
        }
        program
            .subject_declarations(
                first,
                compilation.subjects,
                compilation.purpose,
                domain_schemas,
            )
            .map_err(alone)?;
        let bodies = read_bodies(&mut program, first).map_err(alone)?;
        Ok((entry, bodies))
    };
    let (entry, bodies) = if parallel_machines
        && compilation.purpose == source_provenance::DependencyScope::Product
        && !compilation.declaration_metadata.is_empty()
    {
        let (_, res) = worker_budget::join(
            || {
                if !compilation.subjects.is_empty() {
                    worker_budget::join(
                        || {
                            let _ = shared_for_warm.calling_catalog(typed, compilation.purpose);
                        },
                        || {
                            let _ = shared_for_warm.declaration_references(typed);
                        },
                    );
                } else {
                    let _ = shared_for_warm.calling_catalog(typed, compilation.purpose);
                }
            },
            read_all_bodies,
        );
        res?
    } else {
        read_all_bodies()?
    };
    // Past reading, each step works over the whole closure, so the first
    // refusal there ends it, except the storage plan of each machine
    // (`finish_storage`).
    let refused = program.collected.take().unwrap_or_default();
    if !refused.is_empty() {
        return Err(refused);
    }
    let mut further = Vec::new();
    let mut elaboration = finish_reading_into(
        program,
        entry,
        bodies,
        Some(typed),
        compilation.calling,
        compilation.providers,
        &mut further,
        parallel_machines,
        BodyScope::All,
        None,
    )
    .map_err(|first| {
        let mut refused = vec![first];
        refused.append(&mut further);
        refused
    })?;
    elaboration.selected_calls = crate::compilation::prepare_selected_signatures(
        typed,
        &elaboration.program,
        &elaboration.source,
    )
    .map_err(alone)?;
    Ok(elaboration)
}
