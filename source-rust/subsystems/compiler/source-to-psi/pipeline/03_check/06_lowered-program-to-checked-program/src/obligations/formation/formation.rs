//! A condition cannot justify arithmetic needed to state that condition.
//! Form declarations before their clauses enter proof knowledge. These local
//! logical observations have no runtime representation or transferable receipt;
//! every partial computation uses the ordinary scalar goal and proof kernel.

mod checking;
mod clause_applications;
mod clauses;
mod content_projections;
mod replay;
mod scope;

use semantic_vocabulary::{ContentPlaceVersion as Version, MachineId, PlaceId, Proposition};
use std::cell::OnceCell;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{MachineContract, StructuralAccess, TerminalModule};
use terminal_semantics::content_transformations::declarations as content_guarantees;
use terminal_semantics::substitution::clauses::ClauseBindings;

use scope::{BindingError, Facts, Scope};

#[cfg(test)]
pub(crate) use checking::module;
use checking::{add_contract_root_defaults, crash_clauses, owes};
pub(crate) use replay::FormedModule;
pub use replay::{ReplayScope, prepare_replay};

pub(crate) fn contract(
    module: &TerminalModule,
    diagnostic: MachineId,
    contract: &MachineContract,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    content_guarantees::contract(module, contract).map_err(|detail| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            diagnostic,
            Construct::Machine,
            detail,
        )
    })?;
    let guards: Vec<_> = crash_clauses(&contract.crash_routes)
        .chain(
            contract
                .declared_crash_routes
                .iter()
                .flat_map(|routes| crash_clauses(routes)),
        )
        .collect();
    if !owes(
        contract
            .requires
            .iter()
            .chain(&contract.source_checked_requires)
            .chain(contract.ensures.iter().map(|clause| &clause.proposition))
            .chain(
                contract
                    .outcome_specific_ensures
                    .iter()
                    .map(|clause| &clause.proposition),
            )
            .chain(guards.iter().copied()),
    ) {
        return Ok(());
    }
    let mut scope = Scope::for_signature(
        module,
        diagnostic,
        contract
            .parameters
            .iter()
            .chain(&contract.erased_scalar_formals)
            .copied()
            .collect(),
        &contract.structural_parameters,
        &contract.result,
        activity,
    );
    let ensures_clauses: Vec<Proposition> = contract
        .ensures
        .iter()
        .map(|clause| clause.proposition.clone())
        .collect();
    let all_clauses: Vec<Proposition> = contract
        .requires
        .iter()
        .chain(&contract.source_checked_requires)
        .chain(&ensures_clauses)
        .chain(
            contract
                .outcome_specific_ensures
                .iter()
                .map(|clause| &clause.proposition),
        )
        .chain(guards.iter().copied())
        .cloned()
        .collect();
    let ordered = OnceCell::new();
    for root_index in 0..scope.roots.len() {
        let root = scope.roots[root_index];
        if !root.result && root.access != StructuralAccess::WriteOnlyBorrow {
            add_contract_root_defaults(&mut scope, &ordered, root_index, &all_clauses)?;
        }
    }
    scope.clauses(&contract.requires, "callable requires")?;
    // Source-checked contracts are independently retained interfaces, not an
    // additional premise that can establish the executable input contract.
    let entry = scope.facts.clone();
    scope.clauses(&contract.source_checked_requires, "source requires")?;
    scope.facts = entry.clone();
    for guard in guards {
        scope.clauses(std::slice::from_ref(guard), "crash guard")?;
        scope.facts = entry.clone();
    }
    scope.completion = true;
    let completion_clauses: Vec<Proposition> = ensures_clauses
        .iter()
        .chain(
            contract
                .outcome_specific_ensures
                .iter()
                .map(|clause| &clause.proposition),
        )
        .cloned()
        .collect();
    for root_index in 0..scope.roots.len() {
        let root = scope.roots[root_index];
        if root.result || root.access != StructuralAccess::Owned {
            add_contract_root_defaults(&mut scope, &ordered, root_index, &completion_clauses)?;
        }
    }
    scope.clauses(&ensures_clauses, "normal ensures")?;
    let normal = scope.facts.clone();
    for clause in &contract.outcome_specific_ensures {
        scope.clauses(std::slice::from_ref(&clause.proposition), "outcome ensures")?;
        scope.facts = normal.clone();
    }
    Ok(())
}

#[cfg(test)]
mod refusal_tests {
    use super::*;
    use semantic_vocabulary::{ScalarType, ValueId};
    use terminal_psi::{StructuralAccess, TerminalMachineResult, TerminalModule};

    #[test]
    fn formation_scope_distinguishes_malformed_violation_and_unsupported() {
        let m1 = MachineId::new(1).unwrap();
        let module = TerminalModule::for_entry(m1);
        let mut activity = crate::ProofSearchActivity::default();
        let scope = Scope::for_signature(
            &module,
            m1,
            Vec::new(),
            &[],
            &TerminalMachineResult::Unit,
            &mut activity,
        );
        assert_eq!(
            scope
                .error(BindingError::Malformed("bad table"), "owner")
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            scope
                .error(BindingError::Violation("write-only alignment"), "owner")
                .reason,
            RefusalReason::Violation
        );
        assert_eq!(
            scope
                .error(BindingError::Unsupported("depth limit"), "owner")
                .reason,
            RefusalReason::Unsupported
        );
    }

    #[test]
    fn write_only_location_alignment_refuses_as_violation_and_missing_value_as_foreign_identity() {
        let typed = crate::prepare_fixture(crate::tests::rankings::typed_with_ranking_catalog(
            "data Word [copy] { value: u64; } machine entry(w: @Word) -> u64 { w.value }",
        ));
        let prepared = crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[],
                subjects: &[None],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower")
        .program;
        let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) = prepared
        else {
            panic!("expected prepared compilation");
        };
        let elaboration = prepared.closure.expect("fixture closure must elaborate");
        let module = &elaboration.module;
        let m1 = module.machines[0].id;
        let ty_id = module.machines[0].structural_parameters[0].structural_type;
        let mut activity = crate::ProofSearchActivity::default();
        let mut scope = Scope::for_signature(
            module,
            m1,
            Vec::new(),
            &[terminal_psi::StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type: ty_id,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::WriteOnlyBorrow,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            }],
            &TerminalMachineResult::Unit,
            &mut activity,
        );
        let u64_ty = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let align_err = scope
            .structural_read(
                PlaceId::new(1).unwrap(),
                &[semantic_vocabulary::ScalarReadProjection::Alignment],
                u64_ty,
            )
            .expect_err("write-only root alignment must be refused");
        assert_eq!(
            scope.error(align_err, "callable requires").reason,
            RefusalReason::Violation
        );

        let missing_val = scope
            .value(ValueId::new(9).unwrap(), ScalarType::Boolean)
            .expect_err("undeclared input value must be refused");
        assert_eq!(
            scope.error(missing_val, "callable requires").reason,
            RefusalReason::ForeignIdentity
        );
    }
}
