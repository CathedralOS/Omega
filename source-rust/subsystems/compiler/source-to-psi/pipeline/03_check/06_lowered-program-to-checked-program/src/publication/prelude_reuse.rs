// Stage 06 proof reuse for the immutable Build prelude (`VerifiedBuildPrelude`).
//
// Nearly every build script lowers to its own entry plus the same few toolchain
// machines. The first accepted Build with a given prelude freezes that prelude's
// module, checking tables and verified results behind one `Arc`. Later Builds
// compare themselves with the frozen copy and borrow its results. Reads take no
// lock and hash nothing.
//
// A closure reuses a frozen prelude only when everything outside its entry body
// is structurally equal: every other machine and its prepared checking tables,
// all types, interfaces, scalars and layouts, and every identity text except the
// entry's own names. Freezing requires that no shared declaration mentions those
// names. Any difference sends the whole closure through ordinary checking, and
// results freeze only after `conclude` accepts the closure that produced them.

use std::sync::{Arc, RwLock};

use arena::IdTable;
use semantic_vocabulary::{EdgeId, MachineId, PlaceId};
use terminal_check_tables::MachineTables;
use terminal_check_tables::program::Elaboration;
use terminal_codec::ObligationEvidenceSeal;
use terminal_psi::{
    CheckedMachineDeclaration, ExecutionDeclarations, ScalarDeclarations,
    StructuralCaseDeclaration, StructuralEstablishmentRoute, StructuralFieldDeclaration,
    StructuralFieldType, StructuralTypeShape, TerminalIdentityIndex, TerminalMachine,
    TerminalModule,
};

use crate::discharge::MachineDischarge;
use crate::{ProofWorkPolicy, VerifiedAffine, minted};

/// The verified preludes of one immutable `BuildPrelude`, one per distinct
/// prelude closure its build scripts lower to. Cleared once Build planning ends
/// so Product compilation never retains Build prelude modules or checking tables.
#[derive(Debug, Default)]
pub struct VerifiedBuildPreludes {
    entries: RwLock<Vec<Arc<VerifiedBuildPrelude>>>,
}

impl VerifiedBuildPreludes {
    pub fn clear(&self) {
        if let Ok(mut guard) = self.entries.write() {
            guard.clear();
            guard.shrink_to_fit();
        }
    }

    fn matching(
        &self,
        module: &TerminalModule,
        tables: &IdTable<MachineId, MachineTables>,
    ) -> Option<Arc<VerifiedBuildPrelude>> {
        let guard = self.entries.read().ok()?;
        guard
            .iter()
            .find(|prelude| prelude.closure.matches(module, tables))
            .map(Arc::clone)
    }

    fn freeze(&self, prelude: VerifiedBuildPrelude) {
        let Ok(mut guard) = self.entries.write() else {
            return;
        };
        let PreludeClosure { module, tables } = &prelude.closure;
        if guard
            .iter()
            .any(|frozen| frozen.closure.matches(module, tables))
        {
            return;
        }
        guard.push(Arc::new(prelude));
    }
}

/// One frozen prelude closure and the results its first accepted Build proved.
#[derive(Debug)]
pub(crate) struct VerifiedBuildPrelude {
    closure: PreludeClosure,
    affine: VerifiedAffine,
    discharges: IdTable<MachineId, MachineDischarge>, // Every machine but the entry; seals are in `reused_seals`.
}

/// Verified Stage 06 outputs for one prelude machine.
pub(crate) struct VerifiedPreludeMachine<'a> {
    pub(crate) borrowed_header_ends: &'a [(EdgeId, PlaceId)],
    pub(crate) claims: &'a minted::ReceivedClaims,
    discharge: &'a MachineDischarge,
}

impl VerifiedPreludeMachine<'_> {
    pub(crate) fn discharge_and_seals(&self) -> (MachineDischarge, Vec<ObligationEvidenceSeal>) {
        let mut discharge = copy_proved_discharge(self.discharge);
        let seals = std::mem::take(&mut discharge.reused_seals);
        (discharge, seals)
    }
}

/// Copy a discharge without failures or deferred warnings; only such a
/// discharge is frozen.
fn copy_proved_discharge(discharge: &MachineDischarge) -> MachineDischarge {
    MachineDischarge {
        verdicts: discharge.verdicts.clone(),
        uses: discharge.uses.clone(),
        windows: discharge.windows.clone(),
        #[cfg(any(test, feature = "test-support"))]
        weakened_joins: Vec::new(),
        conflicts: Vec::new(),
        counterexamples: Vec::new(),
        branch_warnings: crate::discharge::empty_branch_warnings(),
        reused_seals: discharge.reused_seals.clone(),
    }
}

/// Everything Stage 06 reads about a prelude machine, as it stood after
/// `prepare_discharge_collecting`. The entry's own rows are present but ignored.
#[derive(Debug)]
struct PreludeClosure {
    module: TerminalModule,
    tables: IdTable<MachineId, MachineTables>,
}

impl PreludeClosure {
    fn matches(&self, module: &TerminalModule, tables: &IdTable<MachineId, MachineTables>) -> bool {
        same_outside_entry(&self.module, module)
            && self.tables.len() == tables.len()
            && self.tables.iter().zip(tables.iter()).skip(1).all(
                |((frozen_id, frozen), (live_id, live))| {
                    frozen_id == live_id && same_tables(frozen, live, &module.machines)
                },
            )
    }
}

/// The shared preludes and which lowered machines came only from toolchain files.
#[derive(Clone, Copy)]
pub struct VerifiedPreludeRequest<'a> {
    pub preludes: &'a VerifiedBuildPreludes,
    pub prelude_source_mask: &'a [bool],
}

/// Chosen after `prepare_discharge_collecting` and before `check_affine`.
pub(crate) struct PreludeClosurePlan {
    reuse: Option<Arc<VerifiedBuildPrelude>>,
    /// Present when no frozen prelude matches. Keeps this closure's inputs, which
    /// `finish_discharge` releases, until the verdict decides whether to freeze.
    pub(crate) capture: Option<PendingPrelude>,
}

impl PreludeClosurePlan {
    #[cfg(test)]
    pub(crate) fn has_any_hits(&self) -> bool {
        self.reuse.is_some()
    }

    pub(crate) fn hit_for_slot(&self, slot: usize) -> Option<VerifiedPreludeMachine<'_>> {
        let prelude = self.reuse.as_ref()?;
        let machine = prelude.closure.module.machines.get(slot)?.id;
        let discharge = prelude.discharges.get(machine)?;
        let VerifiedAffine {
            borrow_ends,
            claims,
        } = &prelude.affine;
        let claims = claims
            .binary_search_by_key(&machine, |(owner, _)| *owner)
            .ok()
            .map(|position| &claims[position].1)?;
        let borrowed_header_ends = borrow_ends
            .binary_search_by_key(&machine, |(owner, _)| *owner)
            .map_or(&[][..], |position| &borrow_ends[position].1);
        Some(VerifiedPreludeMachine {
            borrowed_header_ends,
            claims,
            discharge,
        })
    }
}

pub(crate) struct PendingPrelude {
    closure: PreludeClosure,
    /// Set once the closure's affine check and discharge have both succeeded.
    pub(crate) affine: Option<VerifiedAffine>,
}

/// Compare every part of two modules that a machine other than the entry can
/// read. Exhaustive destructuring makes a new field fail to compile here.
fn same_outside_entry(frozen: &TerminalModule, live: &TerminalModule) -> bool {
    let TerminalModule {
        vocabulary_marker,
        identities: _, // Compared by `same_identities`.
        entry,
        machines,
        wave_bodies,
        types,
        scalars,
        interfaces,
        access,
        execution,
        proofs,
        layouts,
    } = frozen;
    let ScalarDeclarations {
        scalar_applications: _, // Empty in every eligible closure; its unused proof scope holds source spans.
        folded_constants,
        float_meaning_projections,
        float_meaning_equalities,
        scalar_predicate_definitions,
    } = scalars;
    let ExecutionDeclarations {
        callables,
        packages,
        unoptimized_behavior,
        declaration_contracts,
        suspension_call_plan_count,
        suspension_call_sites,
        suspension_call_plans,
        task_activation_demands,
    } = execution;
    let ([frozen_entry, frozen_machines @ ..], [live_entry, live_machines @ ..]) =
        (machines.as_slice(), live.machines.as_slice())
    else {
        return false;
    };
    frozen_entry.id == live_entry.id
        && frozen_machines == live_machines
        && ((wave_bodies.is_empty() && live.wave_bodies.is_empty())
            || (wave_bodies.spans().len() == live.wave_bodies.spans().len()
                && (1..machines.len()).all(|slot| {
                    wave_bodies.materialize_blocks(slot)
                        == live.wave_bodies.materialize_blocks(slot)
                })))
        && *vocabulary_marker == live.vocabulary_marker
        && *entry == live.entry
        && *types == live.types
        && *folded_constants == live.scalars.folded_constants
        && *float_meaning_projections == live.scalars.float_meaning_projections
        && *float_meaning_equalities == live.scalars.float_meaning_equalities
        && *scalar_predicate_definitions == live.scalars.scalar_predicate_definitions
        && *interfaces == live.interfaces
        && *access == live.access
        && *callables == live.execution.callables
        && *packages == live.execution.packages
        && *declaration_contracts == live.execution.declaration_contracts
        && *suspension_call_plan_count == live.execution.suspension_call_plan_count
        && *suspension_call_sites == live.execution.suspension_call_sites
        && *suspension_call_plans == live.execution.suspension_call_plans
        && *task_activation_demands == live.execution.task_activation_demands
        && *proofs == live.proofs
        && *layouts == live.layouts
        && unoptimized_behavior
            .iter()
            .filter(|behavior| behavior.machine != frozen_entry.id)
            .eq(live
                .execution
                .unoptimized_behavior
                .iter()
                .filter(|behavior| behavior.machine != live_entry.id))
        && same_identities(frozen, live)
}

/// The names that declare the entry itself. Its parameter and result types are
/// shared declarations, so they are not among them.
fn entry_names(module: &TerminalModule) -> Option<[TerminalIdentityIndex; 4]> {
    let declaration = module.machines.first()?.declaration.as_ref()?;
    Some([
        declaration.machine.identity(),
        declaration.state.identity(),
        declaration.semantic_declaration,
        declaration.callable,
    ])
}

/// Equal indices must mean the same text, except where both scripts name their
/// own entry. Freezing proved that nothing else mentions those names.
fn same_identities(frozen: &TerminalModule, live: &TerminalModule) -> bool {
    let own_names = entry_names(frozen);
    if own_names != entry_names(live) {
        return false;
    }
    let mut position = 0;
    loop {
        let index = TerminalIdentityIndex(position);
        match (frozen.identities.text(index), live.identities.text(index)) {
            (None, None) => return true,
            (Some(frozen_text), Some(live_text)) => {
                let own = index != TerminalIdentityIndex::ABSENT
                    && own_names.is_some_and(|names| names.contains(&index));
                if frozen.identities.is_invocation_local(index)
                    != live.identities.is_invocation_local(index)
                    || (!own && frozen_text != live_text)
                {
                    return false;
                }
            }
            (Some(_), None) | (None, Some(_)) => return false,
        }
        let Some(following) = position.checked_add(1) else {
            return false;
        };
        position = following;
    }
}

/// Whether a declaration outside the entry body mentions one of the entry's own
/// names. Forms this walk does not follow count as mentioning one.
fn shared_declarations_mention_entry(module: &TerminalModule) -> bool {
    let Some(names) = entry_names(module) else {
        return false;
    };
    let named = |index: TerminalIdentityIndex| {
        index != TerminalIdentityIndex::ABSENT && names.contains(&index)
    };
    let field_type_named = |field_type: &StructuralFieldType| match field_type {
        StructuralFieldType::Erased { type_identity, .. } => named(*type_identity),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Structural(_) => false,
    };
    let fields_named = |fields: &[StructuralFieldDeclaration]| {
        fields.iter().any(|field| {
            named(field.declaration_identity)
                || named(field.identity)
                || field_type_named(&field.field_type)
        })
    };
    let cases_named = |cases: &[StructuralCaseDeclaration]| {
        cases.iter().any(|case_row| {
            named(case_row.declaration_identity)
                || named(case_row.identity)
                || fields_named(&case_row.fields)
        })
    };
    let callable_named = |declaration: &CheckedMachineDeclaration| {
        declaration.specialization.is_some()
            || named(declaration.machine.identity())
            || named(declaration.state.identity())
            || named(declaration.semantic_declaration)
            || named(declaration.callable)
            || named(declaration.result_type)
            || declaration.parameter_types.iter().copied().any(named)
    };
    let types_named = module.types.structural_types.iter().any(|row| {
        named(row.declaration_identity)
            || named(row.identity)
            || row
                .nominal_cleanup
                .as_ref()
                .is_some_and(|cleanup| named(cleanup.declaration.identity()))
            || row
                .scalar_restriction
                .as_ref()
                .is_some_and(field_type_named)
            || match &row.shape {
                StructuralTypeShape::Record { fields, .. } => fields_named(fields),
                StructuralTypeShape::Sum { cases } => cases_named(cases),
                StructuralTypeShape::Mixed { fields, cases }
                | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                    fields_named(fields) || cases_named(cases)
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => false,
            }
    });
    let domains_named = module.types.structural_domains.iter().any(|domain| {
        named(domain.identity)
            || named(domain.subject_identity)
            || domain
                .establishment_routes
                .iter()
                .flatten()
                .any(|route| match route {
                    StructuralEstablishmentRoute::CheckedRequirement {
                        declaration,
                        requirement_identity: identity,
                    }
                    | StructuralEstablishmentRoute::BoundaryRequirement {
                        declaration,
                        requirement_identity: identity,
                    }
                    | StructuralEstablishmentRoute::ExactMachine {
                        declaration,
                        machine_identity: identity,
                    } => named(declaration.identity()) || named(*identity),
                })
    });
    let boundaries_named = module.interfaces.boundary_machines.iter().any(|boundary| {
        named(boundary.identity)
            || named(boundary.owner.identity())
            || boundary.declaration.as_ref().is_some_and(|checked| {
                !checked.method_arguments.is_empty()
                    || checked.operational_dependencies.is_some()
                    || callable_named(&checked.source)
            })
    });
    let catalog = &module.layouts.native_layouts;
    types_named
        || domains_named
        || boundaries_named
        || module
            .types
            .structural_referents
            .iter()
            .any(|referent| named(referent.identity))
        || module
            .interfaces
            .services
            .iter()
            .any(|service| named(service.identity))
        || module.machines.iter().skip(1).any(|machine| {
            machine.selected_application.is_some()
                || machine.declaration.as_ref().is_some_and(callable_named)
        })
        || catalog.records().any(|record| {
            named(record.data_identity)
                || named(record.policy_identity)
                || named(record.semantic_identity)
                || catalog.fields(record).map_or(true, |fields| {
                    fields.iter().any(|field| named(field.declaration_identity))
                })
        })
}

/// Compare the prepared checking tables of one machine. Exhaustive destructuring
/// makes a new field fail to compile here.
fn same_tables(frozen: &MachineTables, live: &MachineTables, machines: &[TerminalMachine]) -> bool {
    let MachineTables {
        cpu_obligations,
        has_body_law_contract,
        values,
        knowledge,
        propositions,
        places,
        roots,
        obligations,
        edges,
        invocations,
        collection_contracts,
        erased_field_terms,
        mutable_omission_constructions,
        mutable_omission_stores,
        omitted_field_initializations,
        omission_scope_exits,
        quotient_soundness,
        applied_operations,
        restated_ensures,
        realized_guarantees,
        record_index_equalities,
        index_arguments,
        crash_summaries,
        forwarded_suppliers,
    } = frozen;
    *cpu_obligations == live.cpu_obligations
        && *has_body_law_contract == live.has_body_law_contract
        && *erased_field_terms == live.erased_field_terms
        && *mutable_omission_constructions == live.mutable_omission_constructions
        && *mutable_omission_stores == live.mutable_omission_stores
        && *omitted_field_initializations == live.omitted_field_initializations
        && *omission_scope_exits == live.omission_scope_exits
        && *quotient_soundness == live.quotient_soundness
        && *applied_operations == live.applied_operations
        && *restated_ensures == live.restated_ensures
        && *realized_guarantees == live.realized_guarantees
        && *record_index_equalities == live.record_index_equalities
        && *forwarded_suppliers == live.forwarded_suppliers
        && match (index_arguments.as_deref(), live.index_arguments.as_deref()) {
            (None, None) => true,
            (Some(frozen), Some(live)) => {
                frozen.scalars == live.scalars && frozen.operations == live.operations
            }
            (Some(_), None) | (None, Some(_)) => false,
        }
        && values.iter().eq(live.values.iter())
        && places.iter().eq(live.places.iter())
        && roots.iter().eq(live.roots.iter())
        && obligations.iter().eq(live.obligations.iter())
        && edges.iter().eq(live.edges.iter())
        && invocations.iter().eq(live.invocations.iter())
        && collection_contracts
            .iter()
            .eq(live.collection_contracts.iter())
        && knowledge.len() == live.knowledge.len()
        && knowledge
            .iter()
            .zip(live.knowledge.iter())
            .all(|(frozen_row, live_row)| {
                frozen_row == live_row
                    && propositions.get(frozen_row.1.proposition)
                        == live.propositions.get(live_row.1.proposition)
            })
        && crash_summaries.len() == live.crash_summaries.len()
        && machines
            .iter()
            .filter(|machine| crash_summaries.get(machine.id).is_some())
            .count()
            == crash_summaries.len()
        && machines
            .iter()
            .all(|machine| crash_summaries.get(machine.id) == live.crash_summaries.get(machine.id))
}

fn closure_is_eligible(
    elaboration: &Elaboration,
    carried: &[crate::Carried<'_>],
    laws: &[crate::laws::LawJudgment],
    identities: Option<&terminal_check_tables::mathematics::IdentityTable>,
    retention: crate::discharge::DischargeRetention,
    policy: ProofWorkPolicy,
) -> bool {
    if policy != ProofWorkPolicy::default()
        || !carried.is_empty()
        || !laws.is_empty()
        || identities.is_some()
        || !elaboration.calling_policy_requests.is_empty()
        || !elaboration.static_schemas.is_empty()
        || !elaboration.requirements.is_empty()
        || !elaboration.nominal_calls.is_empty()
        || !elaboration.generic_binders.is_empty()
    {
        return false;
    }
    // The snapshot is taken before discharge and stores no branch warnings.
    // Optional deferred inputs and discarded inputs share identical proof data.
    let retention_matches = matches!(
        retention,
        crate::discharge::DischargeRetention::ReleaseProofEvidence {
            seal_operations: true,
            advisories: crate::AdvisoryRequest::Deferred | crate::AdvisoryRequest::Discard,
            fact_accounting: crate::FactAccountingMode::Disabled,
        }
    );
    if !retention_matches {
        return false;
    }
    let module = &elaboration.module;
    let interfaces = &module.interfaces;
    if !interfaces.calling_signatures.is_empty()
        || !interfaces.calling_abi_signatures.is_empty()
        || !interfaces.calling_policy_requests.is_empty()
        || !interfaces.service_schemas.is_empty()
        || !interfaces.provider_selections.is_empty()
        || !interfaces.provider_exports.is_empty()
        || !interfaces.external_providers.is_empty()
        || !interfaces.provider_candidates.is_empty()
        || !interfaces.provider_instance_requirements.is_empty()
        || !interfaces.boundary_application_candidates.is_empty()
        || !interfaces.callback_applications.is_empty()
        || !interfaces.installed_interrupt_registrations.is_empty()
        || !interfaces.boundary_application_demands.is_empty()
    {
        return false;
    }
    let execution = &module.execution;
    if !execution.callables.contracts.is_empty()
        || !execution.callables.descriptors.is_empty()
        || !execution.callables.declaration_envelopes.is_empty()
        || execution.packages != Default::default()
        || !execution.declaration_contracts.is_empty()
        || !execution.suspension_call_sites.is_empty()
        || !execution.suspension_call_plans.is_empty()
        || !execution.task_activation_demands.is_empty()
    {
        return false;
    }
    // A default section also holds no identity whose text would need comparing.
    let types = &module.types;
    module.access == Default::default()
        && module.proofs == Default::default()
        && module.scalars.scalar_applications.is_empty()
        && module.scalars.scalar_applications.conditions == Default::default()
        && types.opaque_representations.is_empty()
        && types.structural_qualification_changes.is_empty()
        && types.scalar_qualifications == Default::default()
        && types.mathematical_carriers.is_empty()
        && types.identity_formations == Default::default()
        && types.quotients == Default::default()
}

/// Whether every machine but the entry came only from toolchain files and calls
/// only other such machines, so no script's code can change what it proves.
fn machines_outside_entry_are_closed(
    module: &TerminalModule,
    prelude_source_mask: &[bool],
) -> bool {
    let machines = &module.machines;
    machines.len() > 1
        && prelude_source_mask.len() == machines.len()
        && machines.iter().enumerate().all(|(slot, machine)| {
            usize::try_from(machine.id.get() - 1).is_ok_and(|position| position == slot)
        })
        && machines
            .iter()
            .zip(prelude_source_mask)
            .skip(1)
            .all(|(machine, from_toolchain)| {
                *from_toolchain
                    && !machine.blocks.is_empty()
                    && machine.callable_invocations().next().is_none()
                    && machine.module_invocations().all(|invocation| {
                        let callee = invocation.inputs.callee.get();
                        callee > 1
                            && usize::try_from(callee).is_ok_and(|callee| callee <= machines.len())
                    })
            })
}

/// Chooses between reusing a frozen prelude and capturing this closure's, once
/// `prepare_discharge_collecting` has fixed the module and its tables.
pub(crate) fn plan_closure_reuse(
    context: VerifiedPreludeRequest<'_>,
    elaboration: &Elaboration,
    carried: &[crate::Carried<'_>],
    laws: &[crate::laws::LawJudgment],
    identities: Option<&terminal_check_tables::mathematics::IdentityTable>,
    retention: crate::discharge::DischargeRetention,
    policy: ProofWorkPolicy,
) -> Option<PreludeClosurePlan> {
    let module = &elaboration.module;
    let tables = &elaboration.tables.machines;
    if !machines_outside_entry_are_closed(module, context.prelude_source_mask)
        || tables.len() != module.machines.len()
        || !closure_is_eligible(elaboration, carried, laws, identities, retention, policy)
    {
        return None;
    }
    if let Some(prelude) = context.preludes.matching(module, tables) {
        return Some(PreludeClosurePlan {
            reuse: Some(prelude),
            capture: None,
        });
    }
    if shared_declarations_mention_entry(module) {
        return None;
    }
    Some(PreludeClosurePlan {
        reuse: None,
        capture: Some(PendingPrelude {
            closure: PreludeClosure {
                module: module.clone(),
                tables: tables.clone(),
            },
            affine: None,
        }),
    })
}

/// Freezes a captured prelude after `conclude` accepted its closure. A prelude
/// with any missing or refused result is dropped whole.
pub(crate) fn freeze_accepted_prelude(
    preludes: &VerifiedBuildPreludes,
    pending: PendingPrelude,
    accepted: &crate::publication::AcceptedClosure,
) {
    let PendingPrelude { closure, affine } = pending;
    let Some(affine) = affine else {
        return;
    };
    let proved: Option<Vec<_>> = closure
        .module
        .machines
        .iter()
        .skip(1)
        .map(|machine| {
            let discharge = accepted.discharge.machines.get(machine.id)?;
            let proved = discharge.conflicts.is_empty()
                && discharge.counterexamples.is_empty()
                && discharge.verdicts.values().all(Result::is_ok)
                && discharge.uses.iter().all(|row| row.verdict.is_ok())
                && discharge.windows.iter().all(|row| row.verdict.is_ok())
                && affine
                    .claims
                    .binary_search_by_key(&machine.id, |(owner, _)| *owner)
                    .is_ok();
            proved.then(|| {
                let mut frozen = copy_proved_discharge(discharge);
                frozen.reused_seals = accepted
                    .seals
                    .iter()
                    .filter(|seal| seal.machine == machine.id)
                    .cloned()
                    .collect();
                (machine.id, frozen)
            })
        })
        .collect();
    if let Some(Ok(discharges)) = proved.map(IdTable::from_rows) {
        preludes.freeze(VerifiedBuildPrelude {
            closure,
            affine,
            discharges,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_check_tables::{PreparedCompilation, RootPurpose, TerminalCompilation};

    const HELPER: &str = r#"
machine helper_leaf(value: u64) -> u64
requires value < 100u64
ensures result == value + 1u64
{
    value + 1u64
}
"#;
    const OTHER_HELPER: &str = r#"
machine helper_leaf(value: u64) -> u64
requires value < 100u64
ensures result == value + 2u64
{
    value + 2u64
}
"#;
    const ENTRY: &str = r#"
machine entry(input: u64) -> u64
requires input < 50u64
{
    helper_leaf(input)
}
"#;
    const OTHER_ENTRY: &str = r#"
machine entry(input: u64) -> u64
requires input < 50u64
{
    helper_leaf(input + 1u64)
}
"#;

    fn lower(helper: &str, entry: &str) -> Elaboration {
        let elaboration = crate::test_pipeline::lower_source_with_core_and_publication(
            &format!("{helper}{entry}"),
            Some("entry"),
            terminal_codec::TerminalPublication::Invocation,
        );
        assert_eq!(elaboration.module.machines.len(), 2);
        elaboration
    }

    fn plan(
        preludes: &VerifiedBuildPreludes,
        elaboration: &Elaboration,
        prelude_source_mask: &[bool],
    ) -> Option<PreludeClosurePlan> {
        plan_closure_reuse(
            VerifiedPreludeRequest {
                preludes,
                prelude_source_mask,
            },
            elaboration,
            &[],
            &[],
            None,
            crate::discharge::DischargeRetention::ReleaseProofEvidence {
                seal_operations: true,
                advisories: crate::AdvisoryRequest::Deferred,
                fact_accounting: crate::FactAccountingMode::Disabled,
            },
            ProofWorkPolicy::default(),
        )
    }

    /// Freeze the prelude of an elaboration as captured, without judging it.
    fn freeze(preludes: &VerifiedBuildPreludes, elaboration: &Elaboration) {
        let pending = plan(preludes, elaboration, &[false, true])
            .and_then(|planned| planned.capture)
            .expect("an unseen prelude is captured");
        let helper = elaboration.module.machines[1].id;
        let empty = MachineDischarge {
            verdicts: IdTable::default(),
            uses: Vec::new(),
            windows: Vec::new(),
            weakened_joins: Vec::new(),
            conflicts: Vec::new(),
            counterexamples: Vec::new(),
            branch_warnings: crate::discharge::empty_branch_warnings(),
            reused_seals: Vec::new(),
        };
        preludes.freeze(VerifiedBuildPrelude {
            closure: pending.closure,
            affine: VerifiedAffine {
                borrow_ends: std::sync::Arc::from([]),
                claims: vec![(helper, Ok(Default::default()))],
            },
            discharges: IdTable::from_rows([(helper, empty)]).expect("one row"),
        });
    }

    fn reused(preludes: &VerifiedBuildPreludes, elaboration: &Elaboration) -> bool {
        let planned = plan(preludes, elaboration, &[false, true]);
        let hit = planned
            .as_ref()
            .is_some_and(PreludeClosurePlan::has_any_hits);
        if let Some(planned) = &planned {
            assert!(
                planned.hit_for_slot(0).is_none(),
                "the entry is never reused"
            );
            assert_eq!(planned.hit_for_slot(1).is_some(), hit);
            assert!(planned.hit_for_slot(2).is_none());
        }
        hit
    }

    fn frozen_count(preludes: &VerifiedBuildPreludes) -> usize {
        preludes
            .entries
            .read()
            .expect("verified build preludes")
            .len()
    }

    #[test]
    fn reuse_ignores_the_entry_body_and_refuses_every_other_change() {
        let preludes = VerifiedBuildPreludes::default();
        let original = lower(HELPER, ENTRY);
        assert!(!reused(&preludes, &original));
        freeze(&preludes, &original);

        assert!(reused(&preludes, &lower(HELPER, ENTRY)));
        assert!(reused(&preludes, &lower(HELPER, OTHER_ENTRY)));
        assert!(!reused(&preludes, &lower(OTHER_HELPER, ENTRY)));

        let helper = original.module.machines[1].id;
        let mut changed_tables = original.clone();
        changed_tables
            .tables
            .machines
            .get_mut(helper)
            .expect("helper tables")
            .has_body_law_contract = true;
        assert!(!reused(&preludes, &changed_tables));

        let mut changed_behavior = original.clone();
        changed_behavior.module.execution.unoptimized_behavior.push(
            terminal_psi::UnoptimizedMachineBehavior {
                machine: helper,
                operations: Vec::new(),
            },
        );
        assert!(!reused(&preludes, &changed_behavior));

        let mut changed_identities = original.clone();
        changed_identities.module.identities = Default::default();
        assert!(!reused(&preludes, &changed_identities));

        // A machine from a script is neither reused nor frozen.
        assert!(plan(&preludes, &original, &[false, false]).is_none());
        assert!(plan(&preludes, &original, &[false]).is_none());
    }

    #[test]
    fn each_distinct_prelude_freezes_once() {
        let preludes = VerifiedBuildPreludes::default();
        let original = lower(HELPER, ENTRY);
        let racing = VerifiedBuildPreludes::default();
        freeze(&racing, &original);
        freeze(&preludes, &original);
        // A concurrent Build that captured the same prelude adds no copy.
        let duplicate = Arc::into_inner(
            racing
                .entries
                .into_inner()
                .expect("verified build preludes")
                .pop()
                .expect("frozen"),
        )
        .expect("sole owner of the racing prelude");
        preludes.freeze(duplicate);
        assert_eq!(frozen_count(&preludes), 1);

        let other = lower(OTHER_HELPER, ENTRY);
        freeze(&preludes, &other);
        assert_eq!(frozen_count(&preludes), 2);
        assert!(reused(&preludes, &original));
        assert!(reused(&preludes, &other));
    }

    #[test]
    fn a_declaration_naming_the_entry_is_never_frozen() {
        let mut elaboration = lower(HELPER, ENTRY);
        assert!(!shared_declarations_mention_entry(&elaboration.module));
        let own_name = elaboration.module.machines[0]
            .declaration
            .as_ref()
            .expect("declared entry")
            .callable;
        elaboration.module.machines[1]
            .contract
            .declaration
            .as_mut()
            .expect("declared helper")
            .result_type = own_name;
        assert!(shared_declarations_mention_entry(&elaboration.module));
        assert!(
            plan(
                &VerifiedBuildPreludes::default(),
                &elaboration,
                &[false, true]
            )
            .is_none()
        );
    }

    #[test]
    fn reused_results_publish_the_same_module_and_seals_as_checking() {
        use crate::publication as owner;
        let judge = |preludes: &VerifiedBuildPreludes, elaboration: &Elaboration, advisories| {
            let outcome = owner::judge_compilation_judgment(
                TerminalCompilation::Prepared(PreparedCompilation::new(
                    RootPurpose::Execution,
                    elaboration.clone(),
                )),
                owner::CompilationJudgmentRequest {
                    verified_prelude: Some(VerifiedPreludeRequest {
                        preludes,
                        prelude_source_mask: &[false, true],
                    }),
                    ..owner::CompilationJudgmentRequest::new(
                        ProofWorkPolicy::default(),
                        owner::CompilationJudgmentOptions::production(
                            advisories,
                            crate::FactAccountingMode::Disabled,
                        ),
                    )
                },
            );
            owner::accept_compilation_judgment(outcome.judgment)
                .expect("the closure is accepted")
                .closure
        };
        let shared = VerifiedBuildPreludes::default();
        judge(
            &shared,
            &lower(HELPER, ENTRY),
            crate::AdvisoryRequest::Discard,
        );
        assert_eq!(frozen_count(&shared), 1);

        let other_script = lower(HELPER, OTHER_ENTRY);
        let reused = judge(&shared, &other_script, crate::AdvisoryRequest::Discard);
        assert_eq!(
            frozen_count(&shared),
            1,
            "the second script borrowed the first's results"
        );
        let checked = judge(
            &VerifiedBuildPreludes::default(),
            &other_script,
            crate::AdvisoryRequest::Deferred,
        );
        assert_eq!(reused.elaboration.module, checked.elaboration.module);
        assert_eq!(reused.seals, checked.seals);
        let helper = checked.elaboration.module.machines[1].id;
        assert!(checked.seals.iter().any(|seal| seal.machine == helper));
    }

    #[test]
    fn a_refused_closure_freezes_nothing() {
        let preludes = VerifiedBuildPreludes::default();
        let refuse = |advisories| {
            let Err(refused) = crate::judge_publication(
                TerminalCompilation::Prepared(PreparedCompilation::new(
                    RootPurpose::Execution,
                    lower(HELPER, &ENTRY.replace("input < 50u64", "input < 500u64")),
                )),
                crate::PublicationJudgmentRequest {
                    advisories,
                    verified_prelude: Some(VerifiedPreludeRequest {
                        preludes: &preludes,
                        prelude_source_mask: &[false, true],
                    }),
                    ..Default::default()
                },
            ) else {
                panic!("accepted an unproved helper precondition");
            };
            refused
        };
        let public = refuse(crate::AdvisoryRequest::Deferred);
        let transient = refuse(crate::AdvisoryRequest::Discard);
        assert_eq!(public.diagnostics, transient.diagnostics);
        assert_eq!(frozen_count(&preludes), 0);
    }
}
