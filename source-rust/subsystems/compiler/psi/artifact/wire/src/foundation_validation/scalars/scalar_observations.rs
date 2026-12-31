// Validates structural reads, scalar field terms, and `DeclarationIdentity` clauses in
// machine invariants, erased arguments, crash guards, and boundary contracts.

use crate::codec_error::{CodecError, malformed};
use semantic_vocabulary::{
    IntegerSign, IntegerType, PlaceId, Proposition, ScalarReadProjection, ScalarTerm, ScalarType,
    StructuralTypeId, ValueId,
};
#[cfg(test)]
use terminal_psi::TerminalModule;
use terminal_psi::{
    ArrayExtent, BoundaryMachineDeclaration, StructuralAccess, StructuralTypeShape, TerminalMachine,
};
use terminal_semantics::{
    StructuralDeclarations, canonical_structural_path_tip, structural_read_scalar_type,
};

pub(crate) fn machine<'machine>(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &'machine TerminalMachine,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
) -> Result<(), CodecError> {
    use terminal_semantics::ValueTypes;
    let module = analyses.module();
    let root = |place| {
        let parameter = machine.signature_structural_parameter(place).or_else(|| {
            let semantic_vocabulary::StructuralPlaceKind::BlockParameter { block, position } =
                machine.structural_place(place)?.kind
            else {
                return None;
            };
            machine
                .block(&block)?
                .structural_parameters
                .get(position as usize)
                .filter(|parameter| parameter.place == place)
        });
        if parameter.is_some_and(|parameter| parameter.access == StructuralAccess::WriteOnlyBorrow)
        {
            return None;
        }
        super::super::structural_place_type(machine, place).or_else(|| match &machine.result {
            terminal_psi::TerminalMachineResult::Structural(result) if result.place == place => {
                Some(result.structural_type)
            }
            terminal_psi::TerminalMachineResult::Unit
            | terminal_psi::TerminalMachineResult::Scalar(_)
            | terminal_psi::TerminalMachineResult::Structural(_) => None,
        })
    };
    let value = |id| {
        scalar_index
            .value_type(id)
            .or_else(|| {
                machine
                    .result
                    .scalar_ref()
                    .filter(|result| result.id == id)
                    .map(|result| result.scalar_type)
            })
            .or_else(|| {
                machine
                    .contract
                    .erased_scalar_formals
                    .iter()
                    .find(|formal| formal.id == id)
                    .map(|formal| formal.scalar_type)
            })
            .or_else(|| {
                machine
                    .blocks
                    .iter()
                    .flat_map(|block| &block.erased_scalar_formals)
                    .find(|formal| formal.id == id)
                    .map(|formal| formal.scalar_type)
            })
    };
    // Callable clauses use their formal namespace, including bodyless declarations.
    // `canonical_order` guarantees `scalar_block_invariants` are sorted by `(machine, header)`.
    let invariants = &module.proofs.scalar_block_invariants;
    let start = invariants.partition_point(|row| row.machine < machine.id);
    for invariant in &invariants[start..] {
        if invariant.machine != machine.id {
            break;
        }
        validate(
            analyses,
            Some(machine.id),
            &invariant.predicate,
            &root,
            &value,
        )?;
    }
    let mut scratch_scalars: Vec<(&'machine ScalarTerm, bool)> = Vec::new();
    let mut validate_erased = |terms: &'machine [ScalarTerm]| -> Result<(), CodecError> {
        if !terms.is_empty() {
            scratch_scalars.clear();
            scratch_scalars.extend(terms.iter().map(|term| (term, false)));
            validate_terms_in_place(analyses, &mut scratch_scalars, None, &root, &value)?;
        }
        Ok(())
    };
    let validate_route_guards =
        |routes: &[terminal_psi::CrashRouteBucket]| -> Result<(), CodecError> {
            for route in routes.iter().flat_map(|row| &row.alternatives) {
                if let terminal_psi::CrashRouteGuard::Predicate(predicate) = route {
                    validate(
                        analyses,
                        Some(machine.id),
                        predicate.proposition(),
                        &root,
                        &value,
                    )?;
                }
            }
            Ok(())
        };
    for operation in machine.operations() {
        use terminal_psi::OperationKind;
        let (arguments, routes): (&[ScalarTerm], &[terminal_psi::CrashRouteBucket]) =
            if let OperationKind::Call {
                erased_arguments,
                crash_continuations,
                ..
            }
            | OperationKind::CallUnit {
                erased_arguments,
                crash_continuations,
                ..
            }
            | OperationKind::CallMachine {
                erased_arguments,
                crash_continuations,
                ..
            }
            | OperationKind::CallStructuralScalar {
                erased_arguments,
                crash_continuations,
                ..
            }
            | OperationKind::CallStructuralWithScalarArguments {
                erased_arguments,
                crash_continuations,
                ..
            } = &operation.kind
            {
                (erased_arguments, crash_continuations)
            } else if let OperationKind::CallStructural {
                crash_continuations,
                ..
            } = &operation.kind
            {
                (&[], crash_continuations)
            } else {
                (&[], &[])
            };
        validate_erased(arguments)?;
        validate_route_guards(routes)?;
    }
    for block in &machine.blocks {
        use terminal_psi::Terminator;
        if let Some(invocation) = block.terminator.module_invocation() {
            validate_erased(invocation.erased_arguments)?;
            validate_route_guards(invocation.crash_continuations)?;
        }
        match &block.terminator {
            Terminator::Jump {
                erased_arguments, ..
            } => validate_erased(erased_arguments)?,
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                validate_erased(&when_true.erased_arguments)?;
                validate_erased(&when_false.erased_arguments)?;
            }
            Terminator::Crash { site_guard, .. } => {
                for predicate in site_guard {
                    validate(
                        analyses,
                        Some(machine.id),
                        predicate.proposition(),
                        &root,
                        &value,
                    )?;
                }
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
    }
    Ok(())
}

pub(crate) fn boundary(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    boundary: &BoundaryMachineDeclaration,
) -> Result<(), CodecError> {
    let input_place = |place| {
        terminal_psi::StructuralParameterDeclaration::find_by_place(
            &boundary.structural_parameters,
            place,
        )
        .filter(|parameter| parameter.access != StructuralAccess::WriteOnlyBorrow)
        .map(|parameter| parameter.structural_type)
    };
    let input_value = |id: ValueId| {
        let position = usize::try_from(id.get()).ok()?.checked_sub(1)?;
        boundary.scalar_parameters.get(position).copied()
    };
    for proposition in boundary.scalar_requires.iter().chain(
        boundary
            .crash_routes
            .iter()
            .flat_map(|row| &row.alternatives)
            .filter_map(|guard| match guard {
                terminal_psi::CrashRouteGuard::Predicate(predicate) => {
                    Some(predicate.proposition())
                }
                _ => None,
            }),
    ) {
        validate(analyses, None, proposition, &input_place, &input_value)?;
    }
    let structural_result = boundary.structural_contract_result();
    let scalar_result = boundary.scalar_contract_result();
    for guarantee in &boundary.scalar_ensures {
        validate(
            analyses,
            None,
            guarantee,
            &|place| {
                input_place(place).or_else(|| {
                    structural_result
                        .filter(|(result, _)| *result == place)
                        .map(|(_, ty)| ty)
                })
            },
            &|id| {
                input_value(id).or_else(|| {
                    scalar_result
                        .as_ref()
                        .filter(|result| result.id == id)
                        .map(|result| result.scalar_type)
                })
            },
        )?;
    }
    Ok(())
}

pub(in crate::foundation_validation) fn validate(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    owner: Option<semantic_vocabulary::MachineId>,
    proposition: &Proposition,
    root_type: &impl Fn(PlaceId) -> Option<StructuralTypeId>,
    value_type: &impl Fn(ValueId) -> Option<ScalarType>,
) -> Result<(), CodecError> {
    validate_with_returned_stores(analyses, owner, proposition, None, root_type, value_type)
}

fn resolve_scoped_root(
    bound_binders: &[(PlaceId, StructuralTypeId)],
    root_type: &impl Fn(PlaceId) -> Option<StructuralTypeId>,
    place: PlaceId,
) -> Option<StructuralTypeId> {
    bound_binders
        .iter()
        .rev()
        .find(|(binder, _)| *binder == place)
        .map(|(_, carrier)| *carrier)
        .or_else(|| root_type(place))
}

pub(in crate::foundation_validation) fn validate_with_returned_stores(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    owner: Option<semantic_vocabulary::MachineId>,
    proposition: &Proposition,
    returned_stores: Option<&terminal_psi::MachineContract>,
    root_type: &impl Fn(PlaceId) -> Option<StructuralTypeId>,
    value_type: &impl Fn(ValueId) -> Option<ScalarType>,
) -> Result<(), CodecError> {
    if matches!(
        proposition,
        Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
    ) {
        return Ok(());
    }
    enum ValidationStep<'a> {
        Proposition(&'a Proposition),
        PopBinder,
    }
    let mut work = vec![ValidationStep::Proposition(proposition)];
    let mut bound_binders: Vec<(PlaceId, StructuralTypeId)> = Vec::new();
    let mut scalars = Vec::new();
    let flush_scoped_scalars = |scalars: &mut Vec<(&ScalarTerm, bool)>,
                                bound_binders: &[(PlaceId, StructuralTypeId)]|
     -> Result<(), CodecError> {
        if scalars.is_empty() {
            return Ok(());
        }
        let scoped_root = |place| resolve_scoped_root(bound_binders, root_type, place);
        validate_terms_in_place(analyses, scalars, returned_stores, &scoped_root, value_type)
    };
    while let Some(step) = work.pop() {
        let proposition = match step {
            ValidationStep::Proposition(proposition) => proposition,
            ValidationStep::PopBinder => {
                flush_scoped_scalars(&mut scalars, &bound_binders)?;
                bound_binders.pop();
                continue;
            }
        };
        match proposition {
            semantic_vocabulary::integer_math_comparison_operands!(left, right) => {
                let mut pending = vec![left, right];
                while let Some(term) = pending.pop() {
                    if let semantic_vocabulary::IntegerMathTerm::Embed(term) = term {
                        scalars.push((term.as_ref(), false));
                    } else {
                        pending.extend(term.operands());
                    }
                }
            }
            Proposition::DeclarationIdentity(clause) => {
                use semantic_vocabulary::{ClauseCarrier, ClauseOperand};
                if !clause.is_portable() || clause.validate().is_err() {
                    return malformed("unpublished declaration Identity in a portable proposition");
                }
                scalars.extend(clause.float_sources().map(|source| (source, false)));
                for value in &clause.values {
                    match (value.carrier, &value.operand) {
                        (ClauseCarrier::Structural(carrier), ClauseOperand::Input(subject)) => {
                            let Some(root) =
                                resolve_scoped_root(&bound_binders, root_type, subject.root())
                            else {
                                return malformed("Identity input has no readable declared root");
                            };
                            let Some(endpoint) = canonical_structural_path_tip(
                                analyses.types(),
                                root,
                                subject.path(),
                            ) else {
                                return malformed("Identity input has no exact declared endpoint");
                            };
                            if endpoint.id != carrier
                                || !matches!(
                                    endpoint.shape,
                                    terminal_psi::StructuralTypeShape::Record { .. }
                                        | terminal_psi::StructuralTypeShape::Sum { .. }
                                        | terminal_psi::StructuralTypeShape::Mixed { .. }
                                        | terminal_psi::StructuralTypeShape::TargetSum { .. }
                                        | terminal_psi::StructuralTypeShape::FixedArray { .. }
                                )
                            {
                                return malformed(
                                    "Identity input disagrees with its exact data carrier",
                                );
                            }
                        }
                        (
                            carrier,
                            ClauseOperand::Application {
                                declaration,
                                arguments,
                            },
                        ) => {
                            terminal_semantics::closed_conformances::validate_clause_application(
                                analyses,
                                owner,
                                *declaration,
                                arguments,
                                &clause.values,
                                carrier,
                            )
                            .map_err(CodecError::MalformedStructuralFoundation)?;
                        }
                        (_, ClauseOperand::Scalar(term)) => scalars.push((term, false)),
                        // Its rows passed their catalog checks when the
                        // Identity validated; its sources are checked below.
                        (ClauseCarrier::FloatMeaning(_), ClauseOperand::FloatMeaning(_)) => {}
                        (ClauseCarrier::ByteContents, ClauseOperand::ByteContents(contents)) => {
                            if let semantic_vocabulary::ByteContentsClauseValue::Observation {
                                root,
                                path,
                                ..
                            } = contents
                            {
                                let Some(root) =
                                    resolve_scoped_root(&bound_binders, root_type, *root)
                                else {
                                    return malformed(
                                        "byte-contents observation has no readable declared root",
                                    );
                                };
                                if terminal_semantics::structural_read_byte_sequence_carrier(
                                    analyses.types(),
                                    root,
                                    path,
                                )
                                .is_none()
                                {
                                    return malformed(
                                        "byte-contents observation has no readable byte-sequence endpoint",
                                    );
                                }
                                scalars.extend(contents.indices().map(|index| (index, true)));
                            }
                        }
                        _ => {
                            return malformed(
                                "unpublished declaration Identity in a portable proposition",
                            );
                        }
                    }
                }
            }
            Proposition::FloatIntegerConversion(clause) => {
                scalars.push((&clause.source, false));
                scalars.push((&clause.result, false));
            }
            Proposition::IeeeFloatIntegerExact { source, .. }
            | Proposition::IntegerIeeeFloatExact { source, .. } => scalars.push((source, false)),
            Proposition::Equal(left, right)
            | Proposition::LessThan(left, right)
            | Proposition::LessOrEqual(left, right)
            | Proposition::ScalarIeeeFloatComparison { left, right, .. }
            | Proposition::PortWritten {
                port: left,
                byte: right,
            }
            | Proposition::ModelSpecificWritten {
                index: left,
                value: right,
            } => {
                scalars.push((left, false));
                scalars.push((right, false));
            }
            Proposition::Conjunction(items) | Proposition::Disjunction(items) => {
                work.extend(items.iter().map(ValidationStep::Proposition));
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                work.push(ValidationStep::Proposition(premise));
                work.push(ValidationStep::Proposition(conclusion));
            }
            Proposition::IsMere(inner) | Proposition::Squash(inner) | Proposition::Boxed(inner) => {
                work.push(ValidationStep::Proposition(inner));
            }
            Proposition::Universal {
                carrier,
                binder,
                body,
            } => {
                if analyses.types().find_declaration(*carrier).is_none() {
                    return malformed("universal proposition names an unknown carrier type");
                }
                flush_scoped_scalars(&mut scalars, &bound_binders)?;
                bound_binders.push((*binder, *carrier));
                work.push(ValidationStep::PopBinder);
                work.push(ValidationStep::Proposition(body));
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::ContentConservation(_) => {}
        }
    }
    flush_scoped_scalars(&mut scalars, &bound_binders)
}

// A normal guarantee describes the storage the caller regains. Resolve each
// current scalar leaf separately so a covered field never grants access to
// its siblings, the entry value or another read through the same loan.
fn returned_scalar_root(
    contract: &terminal_psi::MachineContract,
    field: &ScalarTerm,
) -> Option<StructuralTypeId> {
    use semantic_vocabulary::{CanonicalStructuralPathSegment, ContentPlaceVersion};
    let (ScalarTerm::BooleanField {
        version,
        root,
        path,
        ..
    }
    | ScalarTerm::IntegerField {
        version,
        root,
        path,
        ..
    }
    | ScalarTerm::IeeeFloatField {
        version,
        root,
        path,
        ..
    }) = field
    else {
        return None;
    };
    if *version != ContentPlaceVersion::Current
        || !path
            .iter()
            .all(|step| matches!(step, CanonicalStructuralPathSegment::Field(_)))
    {
        return None;
    }
    let formal = terminal_psi::StructuralParameterDeclaration::find_by_place(
        &contract.structural_parameters,
        *root,
    )?;
    if formal.access != StructuralAccess::WriteOnlyBorrow {
        return None;
    }
    let covers_field = contract
        .published_writes
        .as_ref()?
        .iter()
        .any(|(position, written)| {
            *position == formal.position
                && written.len() <= path.len()
                && written
                    .iter()
                    .zip(path)
                    .all(|(id, step)| *step == CanonicalStructuralPathSegment::Field(*id))
        });
    covers_field.then_some(formal.structural_type)
}

// Each worklist entry carries `(term, selector)`: inside a `StructuralRead` selector we must
// check `ScalarTerm::Value` against declared scalar types and refuse to open write-only
// returned-store roots.
fn validate_terms_in_place(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    scalars: &mut Vec<(&ScalarTerm, bool)>,
    returned_stores: Option<&terminal_psi::MachineContract>,
    root_type: &impl Fn(PlaceId) -> Option<StructuralTypeId>,
    value_type: &impl Fn(ValueId) -> Option<ScalarType>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let types = analyses.types();
    let mut projections = Vec::new();
    while let Some((term, selector)) = scalars.pop() {
        if let ScalarTerm::Application {
            application,
            scalar_type,
        } = term
            && module
                .scalars
                .scalar_applications
                .declaration(*application)
                .and_then(|declaration| declaration.scalar_type())
                != Some(*scalar_type)
        {
            return malformed("scalar application term has no exact catalog carrier");
        }
        if let ScalarTerm::BooleanField { root, path, .. }
        | ScalarTerm::IntegerField { root, path, .. }
        | ScalarTerm::IeeeFloatField { root, path, .. }
        | ScalarTerm::ViewExtent { root, path, .. } = term
        {
            let Some(root) = root_type(*root).or_else(|| {
                returned_stores
                    .filter(|_| !selector)
                    .and_then(|contract| returned_scalar_root(contract, term))
            }) else {
                return malformed("scalar field predicate has no readable declared root");
            };
            let is_view_extent = matches!(term, ScalarTerm::ViewExtent { .. });
            let closed_array_extent = is_view_extent
                && matches!(
                    canonical_structural_path_tip(types, root, path).map(|row| &row.shape),
                    Some(StructuralTypeShape::FixedArray {
                        length: ArrayExtent::Literal(_),
                        ..
                    })
                );
            let actual = if closed_array_extent {
                IntegerType::new(IntegerSign::Unsigned, 64)
                    .ok()
                    .map(ScalarType::Integer)
            } else {
                projections.clear();
                projections.extend(path.iter().copied().map(ScalarReadProjection::from));
                if is_view_extent {
                    projections.push(ScalarReadProjection::Extent);
                }
                structural_read_scalar_type(types, root, &projections)
            };
            if actual != Some(term.scalar_type()) {
                return malformed(
                    "scalar field predicate disagrees with its declaration path or scalar carrier",
                );
            }
        }
        if let ScalarTerm::StructuralRead {
            root,
            path,
            scalar_type,
            ..
        } = term
        {
            let Some(root) = root_type(*root) else {
                return malformed("structural read predicate has no readable declared root");
            };
            if structural_read_scalar_type(types, root, path) != Some(*scalar_type) {
                return malformed(
                    "structural read predicate disagrees with its declaration path or scalar carrier",
                );
            }
            scalars.extend(term.operands().into_iter().map(|term| (term, true)));
        } else {
            if selector
                && let ScalarTerm::Value { id, scalar_type } = term
                && value_type(*id) != Some(*scalar_type)
            {
                return malformed("structural read selector has no exact scalar declaration");
            }
            scalars.extend(term.operands().into_iter().map(|term| (term, selector)));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::semantic_module::entry_tests::{
        plain_structural_case, plain_structural_field, plain_structural_parameter,
        plain_structural_type,
    };
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue,
        ContentPlaceVersion, ContractId, IeeeFloatFormat, IeeeFloatValue, MachineId,
        StructuralCaseSubject, StructuralFieldId,
    };
    use terminal_psi::{
        LayoutApplicationId, MachineContract, StructuralFieldType, StructuralRecordStorage,
        StructuralSumStorage, StructuralTypeDeclaration,
    };

    fn structural_decl(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            ..plain_structural_type(id, id as u32, shape)
        }
    }

    #[test]
    fn declaration_identity_accepts_target_sum_and_rejects_opaque_or_wrong_carrier() {
        let mut module = TerminalModule::declarations();
        let target_sum_id = StructuralTypeId::new(1).unwrap();
        let opaque_id = StructuralTypeId::new(2).unwrap();
        module.types.structural_types.push(structural_decl(
            1,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: Vec::new(),
                cases: vec![plain_structural_case(1, 10, Vec::new())],
            },
        ));
        module
            .types
            .structural_types
            .push(structural_decl(2, StructuralTypeShape::Opaque));
        let analyses = terminal_semantics::ModuleAnalyses::new(&module).unwrap();
        let place_target_sum = PlaceId::new(1).unwrap();
        let place_opaque = PlaceId::new(2).unwrap();
        let root_type = |place| match place {
            candidate if candidate == place_target_sum => Some(target_sum_id),
            candidate if candidate == place_opaque => Some(opaque_id),
            _ => None,
        };
        let value_type = |_| None;

        let identity_prop = |place, carrier| {
            let value = ClauseValue {
                carrier: ClauseCarrier::Structural(carrier),
                operand: ClauseOperand::Input(StructuralCaseSubject::new(place, Vec::new())),
            };
            Proposition::DeclarationIdentity(ClauseIdentity {
                values: vec![value.clone(), value],
                left: 0,
                right: 1,
            })
        };

        assert_eq!(
            validate(
                &analyses,
                None,
                &identity_prop(place_target_sum, target_sum_id),
                &root_type,
                &value_type,
            ),
            Ok(())
        );
        assert_eq!(
            validate(
                &analyses,
                None,
                &identity_prop(place_opaque, opaque_id),
                &root_type,
                &value_type,
            ),
            malformed("Identity input disagrees with its exact data carrier")
        );
        assert_eq!(
            validate(
                &analyses,
                None,
                &identity_prop(place_target_sum, opaque_id),
                &root_type,
                &value_type,
            ),
            malformed("Identity input disagrees with its exact data carrier")
        );
    }

    #[test]
    fn returned_scalar_root_allows_covered_current_ieee_float_field_only() {
        let mut module = TerminalModule::declarations();
        let record_id = StructuralTypeId::new(1).unwrap();
        let written_field = StructuralFieldId::new(1).unwrap();
        let sibling_field = StructuralFieldId::new(2).unwrap();
        let float_format = IeeeFloatFormat::Binary64;
        let float_field = |id: StructuralFieldId| {
            plain_structural_field(
                id.get(),
                id.get() as u32,
                StructuralFieldType::Scalar(ScalarType::IeeeFloat(float_format)),
            )
        };
        module.types.structural_types.push(structural_decl(
            1,
            StructuralTypeShape::Record {
                fields: vec![float_field(written_field), float_field(sibling_field)],
                storage: StructuralRecordStorage::Packed,
            },
        ));
        let analyses = terminal_semantics::ModuleAnalyses::new(&module).unwrap();
        let place = PlaceId::new(1).unwrap();
        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract
            .structural_parameters
            .push(plain_structural_parameter(
                place,
                0,
                record_id,
                StructuralAccess::WriteOnlyBorrow,
            ));
        contract.published_writes = Some(vec![(0, vec![written_field])]);

        let float_eq = |field_id, version| {
            Proposition::Equal(
                ScalarTerm::IeeeFloatField {
                    version,
                    root: place,
                    path: vec![CanonicalStructuralPathSegment::Field(field_id)],
                    format: float_format,
                },
                ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0)),
            )
        };
        let no_input_root = |_| None;
        let no_value = |_| None;

        // Covered current-version IEEE float field is readable in a normal guarantee.
        assert_eq!(
            validate_with_returned_stores(
                &analyses,
                Some(MachineId::new(1).unwrap()),
                &float_eq(written_field, ContentPlaceVersion::Current),
                Some(&contract),
                &no_input_root,
                &no_value,
            ),
            Ok(())
        );
        // Entry version of a write-only borrow remains unreadable.
        assert_eq!(
            validate_with_returned_stores(
                &analyses,
                Some(MachineId::new(1).unwrap()),
                &float_eq(written_field, ContentPlaceVersion::Entry),
                Some(&contract),
                &no_input_root,
                &no_value,
            ),
            malformed("scalar field predicate has no readable declared root")
        );
        // Uncovered sibling field remains unreadable.
        assert_eq!(
            validate_with_returned_stores(
                &analyses,
                Some(MachineId::new(1).unwrap()),
                &float_eq(sibling_field, ContentPlaceVersion::Current),
                Some(&contract),
                &no_input_root,
                &no_value,
            ),
            malformed("scalar field predicate has no readable declared root")
        );
    }

    #[test]
    fn byte_contents_clause_validates_readable_byte_views_and_rejects_forged_or_unreadable_roots() {
        use crate::{Reader, Writer};
        use psi_declaration_encoding::terms::proposition::{
            decode_proposition, encode_proposition,
        };
        use semantic_vocabulary::{ByteContentsClauseValue, ClauseCarrier, ClauseOperand};

        let mut module = TerminalModule::declarations();
        let byte_view_id = StructuralTypeId::new(1).unwrap();
        let opaque_id = StructuralTypeId::new(2).unwrap();
        let write_only_view_id = StructuralTypeId::new(3).unwrap();
        module.types.structural_types.push(structural_decl(
            1,
            StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }),
        ));
        module
            .types
            .structural_types
            .push(structural_decl(2, StructuralTypeShape::Opaque));
        module.types.structural_types.push(structural_decl(
            3,
            StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::WriteOnlyBorrow),
            }),
        ));
        let analyses = terminal_semantics::ModuleAnalyses::new(&module).unwrap();
        let place_left = PlaceId::new(1).unwrap();
        let place_right = PlaceId::new(2).unwrap();
        let place_opaque = PlaceId::new(3).unwrap();
        let place_write_only = PlaceId::new(4).unwrap();
        let place_undeclared = PlaceId::new(9).unwrap();

        let root_type = |place| match place {
            candidate if candidate == place_left || candidate == place_right => Some(byte_view_id),
            candidate if candidate == place_opaque => Some(opaque_id),
            candidate if candidate == place_write_only => Some(write_only_view_id),
            _ => None,
        };
        let value_type = |_| None;

        let valid_pair = Proposition::DeclarationIdentity(ClauseIdentity::byte_contents(
            ByteContentsClauseValue::Observation {
                version: ContentPlaceVersion::Entry,
                root: place_left,
                path: Vec::new(),
            },
            ByteContentsClauseValue::Observation {
                version: ContentPlaceVersion::Entry,
                root: place_right,
                path: Vec::new(),
            },
        ));
        // Wire encode/decode round-trip preserves exact ByteContents clause.
        let mut writer = Writer::default();
        encode_proposition(&mut writer, &valid_pair).expect("encode valid ByteContents");
        let encoded = writer.finish();
        let mut reader = Reader::new(&encoded);
        let decoded = decode_proposition(&mut reader).expect("decode valid ByteContents");
        assert_eq!(decoded, valid_pair);
        assert_eq!(
            validate(&analyses, None, &decoded, &root_type, &value_type),
            Ok(())
        );

        let valid_literal = Proposition::DeclarationIdentity(ClauseIdentity::byte_contents(
            ByteContentsClauseValue::Observation {
                version: ContentPlaceVersion::Entry,
                root: place_left,
                path: Vec::new(),
            },
            ByteContentsClauseValue::Literal(b"abc".to_vec()),
        ));
        let mut writer = Writer::default();
        encode_proposition(&mut writer, &valid_literal).expect("encode literal ByteContents");
        let encoded = writer.finish();
        let mut reader = Reader::new(&encoded);
        let decoded_literal = decode_proposition(&mut reader).expect("decode literal ByteContents");
        assert_eq!(decoded_literal, valid_literal);
        assert_eq!(
            validate(&analyses, None, &decoded_literal, &root_type, &value_type),
            Ok(())
        );

        // Undeclared root fails closed.
        let undeclared = Proposition::DeclarationIdentity(ClauseIdentity::byte_contents(
            ByteContentsClauseValue::Observation {
                version: ContentPlaceVersion::Entry,
                root: place_undeclared,
                path: Vec::new(),
            },
            ByteContentsClauseValue::Literal(b"abc".to_vec()),
        ));
        assert_eq!(
            validate(&analyses, None, &undeclared, &root_type, &value_type),
            malformed("byte-contents observation has no readable declared root")
        );

        // Non-byte-sequence endpoint fails closed.
        let forged_opaque = Proposition::DeclarationIdentity(ClauseIdentity::byte_contents(
            ByteContentsClauseValue::Observation {
                version: ContentPlaceVersion::Entry,
                root: place_opaque,
                path: Vec::new(),
            },
            ByteContentsClauseValue::Literal(b"abc".to_vec()),
        ));
        assert_eq!(
            validate(&analyses, None, &forged_opaque, &root_type, &value_type),
            malformed("byte-contents observation has no readable byte-sequence endpoint")
        );

        // WriteOnlyBorrow byte view fails closed.
        let write_only = Proposition::DeclarationIdentity(ClauseIdentity::byte_contents(
            ByteContentsClauseValue::Observation {
                version: ContentPlaceVersion::Entry,
                root: place_write_only,
                path: Vec::new(),
            },
            ByteContentsClauseValue::Literal(b"abc".to_vec()),
        ));
        assert_eq!(
            validate(&analyses, None, &write_only, &root_type, &value_type),
            malformed("byte-contents observation has no readable byte-sequence endpoint")
        );

        // Mismatched carrier/operand fails validation.
        let bad_carrier = Proposition::DeclarationIdentity(ClauseIdentity {
            values: vec![
                ClauseValue {
                    carrier: ClauseCarrier::ByteContents,
                    operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
                },
                ClauseValue {
                    carrier: ClauseCarrier::ByteContents,
                    operand: ClauseOperand::ByteContents(ByteContentsClauseValue::Literal(
                        b"abc".to_vec(),
                    )),
                },
            ],
            left: 0,
            right: 1,
        });
        assert!(validate(&analyses, None, &bad_carrier, &root_type, &value_type).is_err());
    }
}
