// Reconstructs pending layout-dependent call, return, and array-extent
// predicate conditions at the exact block that invokes or constructs them.

use super::*;
use terminal_psi::ScalarPredicateCondition;

pub fn layout_call_conditions(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<Vec<(ObligationId, ScalarPredicateCondition)>, &'static str> {
    layout_call_conditions_from(&DescriptorRowSource::new(module), machine)
}

/// `layout_call_conditions`, reading borrowed-storage rows from the module's
/// shared analyses.
pub fn layout_call_conditions_in(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
) -> Result<Vec<(ObligationId, ScalarPredicateCondition)>, &'static str> {
    layout_call_conditions_from(&DescriptorRowSource::of(analyses), machine)
}

fn layout_call_conditions_from(
    rows: &DescriptorRowSource<'_, '_>,
    machine: &TerminalMachine,
) -> Result<Vec<(ObligationId, ScalarPredicateCondition)>, &'static str> {
    let module = rows.module();
    let applications = &module.scalars.scalar_applications;
    if applications.declarations().is_empty() {
        return Ok(Vec::new());
    }
    let owner = applications
        .proof_scope
        .callable_declaration(TargetMachineCallable::Machine(machine.id));
    let index = OnceCell::new();
    let dominators = OnceCell::new();
    let values = OnceCell::new();
    let storage = storage::StorageQueries::new(&values);
    let branches = OnceCell::new();
    let mut conditions = Vec::new();
    for block in &machine.blocks {
        let paths = OnceCell::new();
        let terminator_cut = (block.id, block.operations.len());
        let calls = block
            .operations
            .iter()
            .enumerate()
            .filter_map(|(op_index, operation)| {
                let inputs = operation.module_invocation()?.declared();
                Some((
                    (block.id, op_index),
                    inputs.callee,
                    inputs.required_contract,
                    inputs.arguments,
                    inputs.requirement_obligations,
                ))
            })
            .chain(block.terminator.module_invocation().map(|inputs| {
                let inputs = inputs.declared();
                (
                    terminator_cut,
                    inputs.callee,
                    inputs.required_contract,
                    inputs.arguments,
                    inputs.requirement_obligations,
                )
            }))
            .chain(block.terminator.cleanup_rosters().flat_map(|(_, actions)| {
                actions.iter().filter_map(move |action| {
                    let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    else {
                        return None;
                    };
                    let inputs = cleanup.module_invocation().declared();
                    Some((
                        terminator_cut,
                        inputs.callee,
                        inputs.required_contract,
                        inputs.arguments,
                        inputs.requirement_obligations,
                    ))
                })
            }))
            .chain(block.boundary_invocations().map(|call| {
                (
                    terminator_cut,
                    TargetMachineCallable::Boundary(call.boundary),
                    None,
                    &[][..],
                    call.requirement_obligations,
                )
            }));
        for (cut, callee, required, arguments, obligations) in calls {
            // Only paired clauses consume substitutions. Tracing an operand
            // can otherwise build the borrowed-storage closure for no goal.
            if obligations.is_empty() {
                continue;
            }
            let Some(clauses) = module.invocation_requires(callee, required) else {
                continue;
            };
            if clauses.is_empty() {
                continue;
            }
            let substitutions: Vec<(ValueId, ScalarTerm)> =
                if let TargetMachineCallable::Machine(callee_id) = callee
                    && !arguments.is_empty()
                    && let Some(contract) = module.invocation_machine_contract(callee_id, required)
                    && contract.parameters.len() == arguments.len()
                {
                    let mut trace = GroundRange {
                        module,
                        rows,
                        index: index.get_or_init(|| MachineScalarIndex::new(machine)),
                        storage: &storage,
                        dominators: &dominators,
                        branches: &branches,
                        allow_interval_bounds: false,
                        boundary_results: BoundaryResults::Available,
                        active: Vec::new(),
                        steps: Vec::new(),
                        remaining: 4096,
                    };
                    contract
                        .parameters
                        .iter()
                        .zip(arguments)
                        .filter_map(|(formal, actual)| {
                            trace
                                .exact_operand(*actual, cut)
                                .map(|term| (formal.id, term))
                        })
                        .collect()
                } else {
                    Vec::new()
                };
            for (clause, obligation) in clauses.iter().zip(obligations) {
                let substituted = if !substitutions.is_empty() {
                    substitute_scalar_values(clause, &|id| {
                        substitutions
                            .iter()
                            .find(|(target, _)| *target == id)
                            .map(|(_, term)| term)
                    })
                } else {
                    None
                };
                // Skip reflexive tautologies (already proved) and clauses
                // observing symbolic layouts (cannot be evaluated until
                // generic parameters are instantiated).
                let candidate = match &substituted {
                    Some(prop) if !is_reflexive_tautology(prop) => prop,
                    Some(_) => continue,
                    None => clause,
                };
                if clause_observes_symbolic_layout(module, candidate) {
                    continue;
                }
                let condition = applications.layout_predicate(
                    owner,
                    || {
                        format!(
                            "layout-dependent call requirement {} of {callee:?}",
                            obligation.get()
                        )
                    },
                    candidate,
                    || {
                        paths
                            .get_or_init(|| {
                                let mut trace = GroundRange {
                                    module,
                                    rows,
                                    index: index.get_or_init(|| MachineScalarIndex::new(machine)),
                                    storage: &storage,
                                    dominators: &dominators,
                                    branches: &branches,
                                    allow_interval_bounds: false,
                                    boundary_results: BoundaryResults::Available,
                                    active: Vec::new(),
                                    steps: Vec::new(),
                                    remaining: 4096,
                                };
                                trace.call_guards(
                                    block.id,
                                    branches.get_or_init(|| guards::branches(machine)),
                                )
                            })
                            .as_slice()
                    },
                )?;
                if let Some(condition) = condition {
                    conditions.push((*obligation, condition));
                }
            }
        }
    }
    if conditions.len() > 1 {
        conditions.sort_unstable_by_key(|(obligation, _)| *obligation);
        if conditions.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("layout call requirements reuse an obligation identity");
        }
    }
    Ok(conditions)
}

/// `layout_return_conditions`, reading borrowed-storage rows from the module's
/// shared analyses.
pub fn layout_return_conditions_in(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
) -> Result<Vec<(semantic_vocabulary::EdgeId, u32, ScalarPredicateCondition)>, &'static str> {
    layout_return_conditions_from(&DescriptorRowSource::of(analyses), machine)
}

fn layout_return_conditions_from(
    rows: &DescriptorRowSource<'_, '_>,
    machine: &TerminalMachine,
) -> Result<Vec<(semantic_vocabulary::EdgeId, u32, ScalarPredicateCondition)>, &'static str> {
    let module = rows.module();
    let applications = &module.scalars.scalar_applications;
    if applications.declarations().is_empty() || machine.contract.ensures.is_empty() {
        return Ok(Vec::new());
    }
    let terminal_psi::TerminalMachineResult::Scalar(declared_result) = &machine.result else {
        return Ok(Vec::new());
    };
    let owner = applications
        .proof_scope
        .callable_declaration(TargetMachineCallable::Machine(machine.id));
    let index = OnceCell::new();
    let dominators = OnceCell::new();
    let values = OnceCell::new();
    let storage = storage::StorageQueries::new(&values);
    let branches = OnceCell::new();
    let mut conditions = Vec::new();
    for block in &machine.blocks {
        let terminal_psi::Terminator::Return { edge, value, .. } = &block.terminator else {
            continue;
        };
        let cut = (block.id, block.operations.len());
        let returned = {
            let mut trace = GroundRange {
                module,
                rows,
                index: index.get_or_init(|| MachineScalarIndex::new(machine)),
                storage: &storage,
                dominators: &dominators,
                branches: &branches,
                allow_interval_bounds: false,
                boundary_results: BoundaryResults::Available,
                active: Vec::new(),
                steps: Vec::new(),
                remaining: 4096,
            };
            trace.exact_operand(*value, cut)
        };
        let Some(returned) = returned else {
            continue;
        };
        let paths = OnceCell::new();
        for (clause_index, clause) in machine.contract.ensures.iter().enumerate() {
            let Ok(clause_ordinal) = u32::try_from(clause_index) else {
                continue;
            };
            let Some(substituted) =
                substitute_scalar_value(&clause.proposition, declared_result.id, &returned)
            else {
                continue;
            };
            if is_reflexive_tautology(&substituted)
                || clause_observes_symbolic_layout(module, &substituted)
            {
                continue;
            }
            let condition = applications.layout_predicate(
                owner,
                || {
                    format!(
                        "layout-dependent ensures clause {} at return edge {}",
                        clause_ordinal,
                        edge.get()
                    )
                },
                &substituted,
                || {
                    paths
                        .get_or_init(|| {
                            let mut trace = GroundRange {
                                module,
                                rows,
                                index: index.get_or_init(|| MachineScalarIndex::new(machine)),
                                storage: &storage,
                                dominators: &dominators,
                                branches: &branches,
                                allow_interval_bounds: false,
                                boundary_results: BoundaryResults::Available,
                                active: Vec::new(),
                                steps: Vec::new(),
                                remaining: 4096,
                            };
                            trace.call_guards(
                                block.id,
                                branches.get_or_init(|| guards::branches(machine)),
                            )
                        })
                        .as_slice()
                },
            )?;
            if let Some(condition) = condition {
                conditions.push((*edge, clause_ordinal, condition));
            }
        }
    }
    Ok(conditions)
}

fn is_reflexive_tautology(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::Truth => true,
        Proposition::Equal(left, right) | Proposition::LessOrEqual(left, right) => left == right,
        Proposition::Conjunction(parts) => {
            !parts.is_empty() && parts.iter().all(is_reflexive_tautology)
        }
        _ => false,
    }
}

fn substitute_scalar_value(
    proposition: &Proposition,
    target: ValueId,
    replacement: &ScalarTerm,
) -> Option<Proposition> {
    substitute_scalar_values(proposition, &|id| (id == target).then_some(replacement))
}

fn substitute_scalar_values<'a>(
    proposition: &Proposition,
    lookup: &impl Fn(ValueId) -> Option<&'a ScalarTerm>,
) -> Option<Proposition> {
    Some(match proposition {
        Proposition::Truth => Proposition::Truth,
        Proposition::Falsehood => Proposition::Falsehood,
        Proposition::Equal(left, right) => Proposition::Equal(
            substitute_scalar_term(left, lookup)?,
            substitute_scalar_term(right, lookup)?,
        ),
        Proposition::LessThan(left, right) => Proposition::LessThan(
            substitute_scalar_term(left, lookup)?,
            substitute_scalar_term(right, lookup)?,
        ),
        Proposition::LessOrEqual(left, right) => Proposition::LessOrEqual(
            substitute_scalar_term(left, lookup)?,
            substitute_scalar_term(right, lookup)?,
        ),
        Proposition::Conjunction(parts) => Proposition::Conjunction(
            parts
                .iter()
                .map(|part| substitute_scalar_values(part, lookup))
                .collect::<Option<Vec<_>>>()?,
        ),
        Proposition::Disjunction(parts) => Proposition::Disjunction(
            parts
                .iter()
                .map(|part| substitute_scalar_values(part, lookup))
                .collect::<Option<Vec<_>>>()?,
        ),
        Proposition::Implication {
            premise,
            conclusion,
        } => Proposition::Implication {
            premise: Box::new(substitute_scalar_values(premise, lookup)?),
            conclusion: Box::new(substitute_scalar_values(conclusion, lookup)?),
        },
        _ => return None,
    })
}

fn substitute_scalar_term<'a>(
    term: &ScalarTerm,
    lookup: &impl Fn(ValueId) -> Option<&'a ScalarTerm>,
) -> Option<ScalarTerm> {
    Some(match term {
        ScalarTerm::Value { id, .. } => lookup(*id)?.clone(),
        ScalarTerm::Integer { .. } | ScalarTerm::Boolean(_) | ScalarTerm::Application { .. } => {
            term.clone()
        }
        _ => return None,
    })
}

/// Reconstruct pending extent-equality conditions for array literals whose
/// target type has a target-dependent `ArrayExtent::Application`.
pub fn array_extent_literal_conditions(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<Vec<ScalarPredicateCondition>, &'static str> {
    array_extent_literal_conditions_from(&DescriptorRowSource::new(module), machine)
}

/// `array_extent_literal_conditions`, reading borrowed-storage rows from the
/// module's shared analyses.
pub fn array_extent_literal_conditions_in(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
) -> Result<Vec<ScalarPredicateCondition>, &'static str> {
    array_extent_literal_conditions_from(&DescriptorRowSource::of(analyses), machine)
}

fn array_extent_literal_conditions_from(
    rows: &DescriptorRowSource<'_, '_>,
    machine: &TerminalMachine,
) -> Result<Vec<ScalarPredicateCondition>, &'static str> {
    let module = rows.module();
    let applications = &module.scalars.scalar_applications;
    if applications.declarations().is_empty() {
        return Ok(Vec::new());
    }
    let owner = applications
        .proof_scope
        .callable_declaration(TargetMachineCallable::Machine(machine.id));
    let index = OnceCell::new();
    let dominators = OnceCell::new();
    let values = OnceCell::new();
    let storage = storage::StorageQueries::new(&values);
    let branches = OnceCell::new();
    let mut conditions = Vec::new();
    for block in &machine.blocks {
        let paths = OnceCell::new();
        for operation in &block.operations {
            let count = match &operation.kind {
                OperationKind::EstablishScalarArray { elements } => elements.len(),
                OperationKind::EstablishStructuralArray { elements } => elements.len(),
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::AtomicFence { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. } => continue,
            };
            let Some(result) = operation.result.structural() else {
                continue;
            };
            let Some(terminal_psi::StructuralTypeShape::FixedArray {
                length: terminal_psi::ArrayExtent::Application(application),
                ..
            }) = module
                .structural_type(result.structural_type)
                .map(|declaration| &declaration.shape)
            else {
                continue;
            };
            let scalar_type = applications
                .declaration(*application)
                .and_then(|declaration| declaration.scalar_type())
                .ok_or("array literal extent has no declared scalar application")?;
            let Some(integer) = scalar_type.as_integer() else {
                return Err("array literal extent is not an integer application");
            };
            let literal = u64::try_from(count)
                .ok()
                .and_then(|count| {
                    ScalarTerm::integer(integer, IntegerValue::Unsigned(u128::from(count))).ok()
                })
                .ok_or("array literal count does not fit in its extent carrier")?;
            let goal = Proposition::Equal(
                ScalarTerm::Application {
                    application: *application,
                    scalar_type,
                },
                literal,
            );
            let condition = applications.layout_predicate(
                owner,
                || {
                    format!(
                        "array literal length ({count}) matches target-dependent extent in {:?}",
                        machine.id
                    )
                },
                &goal,
                || {
                    paths
                        .get_or_init(|| {
                            let mut trace = GroundRange {
                                module,
                                rows,
                                index: index.get_or_init(|| MachineScalarIndex::new(machine)),
                                storage: &storage,
                                dominators: &dominators,
                                branches: &branches,
                                allow_interval_bounds: false,
                                boundary_results: BoundaryResults::Available,
                                active: Vec::new(),
                                steps: Vec::new(),
                                remaining: 4096,
                            };
                            trace.call_guards(
                                block.id,
                                branches.get_or_init(|| guards::branches(machine)),
                            )
                        })
                        .as_slice()
                },
            )?;
            if let Some(condition) = condition {
                conditions.push(condition);
            }
        }
    }
    Ok(conditions)
}

fn clause_observes_symbolic_layout(module: &TerminalModule, clause: &Proposition) -> bool {
    let mut symbolic = false;
    clause.visit_scalar_terms(|term| {
        if let ScalarTerm::Application { application, .. } = term
            && let Some(terminal_psi::ScalarApplication::LayoutObservation { subject, .. }) =
                module.scalars.scalar_applications.declaration(*application)
            && crate::layout_is_symbolic(&module.types.structural_types, *subject)
        {
            symbolic = true;
        }
    });
    symbolic
}
