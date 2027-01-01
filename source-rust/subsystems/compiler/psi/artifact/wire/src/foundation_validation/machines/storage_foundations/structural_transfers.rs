// Validates owned structural value moves (`MoveStructuralValue`) and structural leaf copies,
// ensuring source custody, live domain memberships, and byte-domain obligations are preserved.

use super::*;
use terminal_semantics::descriptor_results::terminal_payload_contract;
use terminal_semantics::is_copyable_carrier;

pub(crate) fn validate_move_structural_value(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    canonical_ids: bool,
    transfer_ctx: Option<(
        terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'_>,
        &mut terminal_semantics::descriptor_results::PayloadMembershipHistory<'_>,
    )>,
    deferred_routed: Option<&mut Vec<terminal_semantics::MembershipTest>>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let OperationKind::MoveStructuralValue { source } = &operation.kind else {
        return malformed("owned value transfer dispatch differs");
    };
    let Some(result) = operation.result.structural() else {
        return malformed("owned value transfer has no structural result");
    };
    if source.access != terminal_psi::StructuralAccess::Owned
        || result.multiplicity == StructuralMultiplicity::Unrestricted
        || !result.qualification_establishments.is_empty()
        || source.place == result.place
        || (!source.path.is_empty()
            && result.multiplicity != StructuralMultiplicity::Linear
            && result.claims.iter().any(|claim| claim.path.is_empty()))
    {
        return malformed("owned value transfer requires owned custody and cannot issue authority");
    }
    let source_parameter = machine.structural_parameter(source.place);
    if source_parameter
        .is_some_and(|parameter| parameter.access != terminal_psi::StructuralAccess::Owned)
    {
        return malformed("owned value transfer requires owned custody and cannot issue authority");
    }
    let whole_multiplicity = source_parameter
        .map(|parameter| parameter.multiplicity)
        .or_else(|| {
            machine
                .producing_operation(source.place)
                .and_then(|(producer, _)| producer.result.structural())
                .map(|result| result.multiplicity)
        });
    if whole_multiplicity == Some(StructuralMultiplicity::Unrestricted)
        || (source.path.is_empty() && whole_multiplicity != Some(result.multiplicity))
    {
        return malformed("owned value transfer requires owned custody and cannot issue authority");
    }
    let root = structural_place_type(machine, source.place).ok_or(
        CodecError::MalformedStructuralFoundation("owned transfer source is absent"),
    )?;
    let selected = terminal_semantics::static_projection_tip(analyses.types(), root, &source.path)
        .ok_or(CodecError::MalformedStructuralFoundation(
            "owned transfer requires a finite owned path",
        ))?;
    let projected_package = if selected.id != result.structural_type {
        let projected = analyses
            .package_sites()
            .map_err(CodecError::MalformedStructuralFoundation)?
            .projected_structural_type(machine.id, operation.id);
        if projected != Some(result.structural_type) {
            return malformed("owned value transfer changes its carrier");
        }
        true
    } else {
        !module.execution.packages.schemas.is_empty()
            && analyses
                .package_sites()
                .map_err(CodecError::MalformedStructuralFoundation)?
                .projected_structural_type(machine.id, operation.id)
                .is_some()
    };
    if !super::super::super::is_op_result_place(machine, operation, result) {
        return malformed("owned value transfer result is not a fresh occurrence");
    }
    let declared = (if canonical_ids {
        terminal_semantics::descriptor_results::terminal_payload_contract_canonical(
            machine,
            source.place,
        )
    } else {
        terminal_payload_contract(machine, source.place)
    })
    .ok_or(CodecError::MalformedStructuralFoundation(
        "owned value transfer has no source declaration",
    ))?;
    if !declared.move_preserves_qualifications(&source.path, result) {
        let (whole, projected) = terminal_psi::StructuralPathQualification::select(
            &declared.qualifications,
            &declared.projected_qualifications,
            &source.path,
        );
        let memberships =
            terminal_semantics::structural_qualifications::Memberships { whole, projected };
        if !analyses
            .package_sites()
            .map_err(CodecError::MalformedStructuralFoundation)?
            .moved_owner_carries_indexed(
                module,
                Some(analyses.types()),
                machine,
                operation,
                selected.id,
                &memberships,
            )
        {
            return malformed("owned value transfer loses source memberships");
        }
    }
    let empty_quals =
        result.qualifications.is_empty() && result.projected_qualifications.is_empty();
    if !empty_quals || projected_package {
        validate_current_source_memberships(
            analyses,
            machine,
            operation,
            transfer_ctx,
            deferred_routed,
        )?;
    }
    if !empty_quals {
        validate_byte_transfer_qualifications(analyses, machine, operation, canonical_ids)?;
    }
    Ok(())
}

/// A call or store before the transfer can take a domain away from
/// its source, so the result may keep only what the source still
/// holds there.
fn validate_current_source_memberships(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    transfer_ctx: Option<(
        terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'_>,
        &mut terminal_semantics::descriptor_results::PayloadMembershipHistory<'_>,
    )>,
    deferred_routed: Option<&mut Vec<terminal_semantics::MembershipTest>>,
) -> Result<(), CodecError> {
    let result = match transfer_ctx {
        Some((position, analysis, history)) => {
            terminal_semantics::descriptor_results::validate_transfer_source_memberships_in_history_deferred(
                analyses,
                machine,
                operation,
                position,
                analysis,
                history,
                deferred_routed,
            )
        }
        None => terminal_semantics::descriptor_results::validate_transfer_source_memberships(
            analyses, machine, operation,
        ),
    };
    result.map_err(CodecError::MalformedStructuralFoundation)
}

fn validate_byte_transfer_qualifications(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    match terminal_semantics::byte_transfer_qualifications_hold_indexed(
        analyses.module(),
        machine,
        operation,
        Some(analyses.types()),
        canonical_ids,
    ) {
        Ok(None | Some(true)) => Ok(()),
        Ok(Some(false)) => malformed("value transfer does not establish its byte domains"),
        Err(reason) => malformed(reason),
    }
}

pub(crate) fn validate_structural_leaf_copy(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    canonical_ids: bool,
    transfer_ctx: Option<(
        terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'_>,
        &mut terminal_semantics::descriptor_results::PayloadMembershipHistory<'_>,
    )>,
    deferred_routed: Option<&mut Vec<terminal_semantics::MembershipTest>>,
) -> Result<(), CodecError> {
    let (terminal_psi::structural_leaf_copy_pair_pattern!()) = &operation.kind else {
        unreachable!("dispatched validate_structural_leaf_copy")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("leaf copy has invalid multiplicity or qualification custody");
    };
    if !result.qualification_establishments.is_empty()
        || !result.claims.is_empty()
        || (result.multiplicity != StructuralMultiplicity::Unrestricted
            && !(result.multiplicity == StructuralMultiplicity::Affine
                && is_copyable_carrier(analyses.types(), result.structural_type)))
    {
        return malformed("leaf copy has invalid multiplicity or qualification custody");
    }
    if (!result.qualifications.is_empty() || !result.projected_qualifications.is_empty())
        && !matches!(operation.kind, OperationKind::StructuralLeafCopy { .. })
    {
        return malformed("case leaf copy does not authenticate memberships");
    }
    validate_current_source_memberships(
        analyses,
        machine,
        operation,
        transfer_ctx,
        deferred_routed,
    )?;
    validate_byte_transfer_qualifications(analyses, machine, operation, canonical_ids)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::semantic_module::entry_tests::{
        plain_structural_domain, plain_structural_field, plain_structural_parameter,
        plain_structural_result, plain_structural_type, plain_value, unit_machine,
    };
    use semantic_vocabulary::{
        MachineId, OperationId, PlaceId, StructuralDomainId, StructuralPlaceKind, StructuralTypeId,
    };
    use terminal_psi::{
        BoundaryParameterKind, StructuralDomainDeclaration, StructuralOperationResult,
        StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralRecordStorage,
        StructuralTypeDeclaration, TerminalIdentityIndex, TerminalModule,
    };

    /// An owned record parameter that holds `held` and a move of it
    /// whose result claims one domain only the domain's routes may
    /// establish.
    fn routed_move(held: Vec<StructuralDomainId>) -> TerminalModule {
        let carrier = StructuralTypeId::new(1).unwrap();
        let routed = StructuralDomainId::new(1).unwrap();
        let mut module = TerminalModule::declarations();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                multiplicity: StructuralMultiplicity::Affine,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                ..plain_structural_type(
                    1,
                    TerminalIdentityIndex::ABSENT.0,
                    StructuralTypeShape::Record {
                        fields: Vec::new(),
                        storage: StructuralRecordStorage::Packed,
                    },
                )
            });
        module
            .types
            .structural_domains
            .push(StructuralDomainDeclaration {
                establishment_routes: Some(Vec::new()),
                ..plain_structural_domain(1, 1, 0, carrier)
            });
        let mut machine = unit_machine(MachineId::new(1).unwrap());
        let (source, moved) = (PlaceId::new(1).unwrap(), PlaceId::new(2).unwrap());
        let operation = OperationId::new(1).unwrap();
        machine.structural_places.extend([
            StructuralPlaceDeclaration {
                id: source,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            },
            StructuralPlaceDeclaration {
                id: moved,
                kind: StructuralPlaceKind::OperationResult {
                    producer: operation,
                    structural_type: carrier,
                },
            },
        ]);
        machine
            .structural_parameters
            .push(StructuralParameterDeclaration {
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: held.into(),
                ..plain_structural_parameter(source, 0, carrier, StructuralAccess::Owned)
            });
        machine
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        machine.blocks[0].operations.push(Operation::unsuspended(
            operation,
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: vec![routed].into(),
                ..plain_structural_result(moved, carrier)
            })),
            OperationKind::MoveStructuralValue {
                source: terminal_psi::StructuralArgument::whole(source, StructuralAccess::Owned),
            },
        ));
        module.machines.push(machine);
        module
    }

    fn validated_move(module: &TerminalModule) -> Result<(), CodecError> {
        let analyses = terminal_semantics::ModuleAnalyses::new(module).unwrap();
        let machine = &module.machines[0];
        validate_move_structural_value(
            &analyses,
            machine,
            machine.blocks[0].operations.last().unwrap(),
            false,
            None,
            None,
        )
    }

    // The positive twin's source already holds the routed domain, so
    // the move keeps it. The negative twin's source never held it,
    // and a move is not one of the domain's establishment routes.
    #[test]
    fn a_move_keeps_only_routed_domains_its_source_currently_holds() {
        let held = routed_move(vec![StructuralDomainId::new(1).unwrap()]);
        assert_eq!(validated_move(&held), Ok(()));
        assert_eq!(
            validated_move(&routed_move(Vec::new())),
            malformed("value transfer cannot establish unsupplied routed prerequisites")
        );
    }

    #[test]
    fn compact_fallthrough_retains_only_existing_membership_before_a_move() {
        let domain = StructuralDomainId::new(1).unwrap();
        for (held, expected) in [(vec![domain], true), (Vec::new(), false)] {
            let mut module = routed_move(held);
            module.machines[0].blocks[0].operations.insert(
                0,
                Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Scalar(plain_value(
                        1,
                        semantic_vocabulary::ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    )),
                    OperationKind::BooleanConstant { value: true },
                ),
            );
            let analyses = terminal_semantics::ModuleAnalyses::new(&module).unwrap();
            let machine = &module.machines[0];
            let place = analyses
                .types()
                .descriptor_location(
                    PlaceId::new(1).unwrap(),
                    StructuralTypeId::new(1).unwrap(),
                    &[],
                    None,
                )
                .unwrap();
            let queries = [0, 1].map(|ordinal| terminal_semantics::MembershipTest {
                position: (machine.entry, ordinal),
                subject: terminal_semantics::TestedMembership::Structural {
                    place: place.clone(),
                    domain,
                },
            });
            assert_eq!(
                terminal_semantics::test_memberships_in(&analyses, machine.id, &queries).unwrap(),
                [expected, expected]
            );
        }
    }

    #[test]
    fn inline_scalar_store_retires_a_whole_owner_grant() {
        use semantic_vocabulary::{ScalarType, StructuralFieldId, ValueId};
        use terminal_psi::StructuralFieldType;
        let mut module = routed_move(vec![StructuralDomainId::new(1).unwrap()]);
        let StructuralTypeShape::Record { fields, .. } =
            &mut module.types.structural_types[0].shape
        else {
            unreachable!()
        };
        let field = StructuralFieldId::new(1).unwrap();
        let boolean = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
        fields.push(plain_structural_field(
            1,
            1,
            StructuralFieldType::Scalar(boolean),
        ));
        let machine = &mut module.machines[0];
        let value = ValueId::new(1).unwrap();
        machine.parameters.push(plain_value(1, boolean));
        machine.parameter_order.push(BoundaryParameterKind::Scalar);
        assert_eq!(validated_move(&module), Ok(()));
        module.machines[0].blocks[0].operations.insert(
            0,
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Unit,
                OperationKind::StructuralScalarFieldStore {
                    destination: PlaceId::new(1).unwrap(),
                    path: Vec::new(),
                    field,
                    value,
                    range_obligation: None,
                },
            ),
        );
        assert_eq!(
            validated_move(&module),
            malformed("value transfer cannot establish unsupplied routed prerequisites")
        );
    }
}
