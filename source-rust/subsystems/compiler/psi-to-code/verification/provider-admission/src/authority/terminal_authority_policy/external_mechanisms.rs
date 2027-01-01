// Derives canonical `TerminalMechanismIdentity` values for normalized foreign
// imports (after re-validating their calling plan) and checked Linux syscalls.

use calling_conventions::{BoundaryEntryPlan, CallSignature};
use semantic_vocabulary::{
    ClosedScalarType, IeeeFloatFormat, IntegerCarrier, IntegerSign, StructuralDomainId,
    StructuralTypeId,
};
use terminal_authority_receipts::{
    CheckedSyscallArgumentContractIdentity, SyscallTerminalMechanismIdentity,
    TerminalMechanismIdentity,
};
use terminal_psi::{
    StructuralAccess, StructuralDomainDeclaration, StructuralMultiplicity, StructuralPathSegment,
    TerminalIdentityIndex, TerminalModule, structural_path_encoding::SegmentTag,
};

use crate::digest_encoder::DomainDigestEncoder;

const SYSCALL_ARGUMENT_CONTRACT_DOMAIN: &[u8] = b"omega.checked-syscall-argument-contract.v3\0";

pub(crate) fn normalized_foreign_terminal_mechanism(
    locator: &target::NormalizedForeignLocator,
    boundary_entry_plan: &BoundaryEntryPlan,
    callback_context: Option<&calling_conventions::CallbackMaterializationContext>,
) -> Result<TerminalMechanismIdentity, String> {
    let signature = CallSignature::of_placements(
        &boundary_entry_plan.call.parameters,
        boundary_entry_plan.call.result.as_ref(),
    );
    let (validated, mismatch) = match callback_context {
        Some(context) => (
            calling_conventions::validate_boundary_entry_plan_with_callback_materializations(
                boundary_entry_plan.clone(),
                &signature,
                context,
            ),
            "normalized foreign callback boundary plan is not canonical",
        ),
        None => (
            calling_conventions::validate_boundary_entry_plan(
                boundary_entry_plan.clone(),
                &signature,
            ),
            "normalized foreign boundary plan is not canonical",
        ),
    };
    let validated = validated.map_err(|diagnostic| diagnostic.to_string())?;
    if validated.plan() != boundary_entry_plan {
        return Err(mismatch.into());
    }
    Ok(
        terminal_authority_receipts::NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
            locator,
            build_providers::plans::BoundaryCallingPlanCommitment::from_digest(
                validated.contract_commitment_digest(),
            ),
        )
        .into(),
    )
}

pub(crate) fn conservative_syscall_terminal_mechanism(
    target: target::TargetProfile,
    number: i64,
    calls: &crate::bindings::boundary_calls::BoundaryCalls<'_>,
    boundary: semantic_vocabulary::BoundaryMachineId,
    closed: &terminal_codec::ClosedTerminalModule,
) -> Result<TerminalMechanismIdentity, String> {
    if calls.plan().psi != closed.identity() {
        return Err("syscall plan differs from its retained closed module".to_owned());
    }
    if target.platform_family() != target::TargetPlatformFamily::Linux {
        return Err(format!(
            "direct syscall argument-contract checking does not support target `{}`",
            target.target_name(),
        ));
    }
    let number = u32::try_from(number)
        .map_err(|_| "direct syscall number does not fit the checked u32 domain".to_owned())?;
    let module = closed.module();
    let declaration = calls.declaration(boundary).map_err(|declaration_count| {
        format!(
            "direct syscall boundary {boundary:?} resolves to {declaration_count} checked declarations",
        )
    })?;
    if module.boundary_machine(boundary) != Some(declaration) {
        return Err(
            "direct syscall boundary declaration differs from its retained closed module"
                .to_owned(),
        );
    }
    non_empty_identity_text(
        &module.identities,
        declaration.identity,
        "direct syscall boundary",
    )?;

    let mut has_call = false;
    for (scalar_count, structural_arguments) in calls.arguments(boundary) {
        has_call = true;
        if scalar_count != declaration.scalar_parameters.len()
            || structural_arguments.len() != declaration.structural_parameters.len()
            || structural_arguments
                .iter()
                .zip(&declaration.structural_parameters)
                .any(|(argument, parameter)| argument.access != parameter.access)
        {
            return Err(
                "direct syscall call occurrence does not match its checked argument contract"
                    .to_owned(),
            );
        }
    }
    if !has_call {
        return Err("direct syscall boundary has no checked call occurrence".to_owned());
    }

    let mut digest = DomainDigestEncoder::new(SYSCALL_ARGUMENT_CONTRACT_DOMAIN);
    if !declaration.has_valid_parameter_order() {
        return Err("direct syscall parameter order does not cover its checked lanes".to_owned());
    }
    push_count(&mut digest, declaration.parameter_order.len())?;
    for kind in &declaration.parameter_order {
        digest.byte(match kind {
            terminal_psi::BoundaryParameterKind::Scalar => 0,
            terminal_psi::BoundaryParameterKind::Structural => 1,
        });
    }
    push_count(&mut digest, declaration.scalar_parameters.len())?;
    for scalar in &declaration.scalar_parameters {
        let scalar = closed
            .closed_types()
            .scalar(*scalar)
            .map_err(|cause| format!("syscall scalar descriptor is not retained: {cause}"))?;
        encode_scalar(&mut digest, scalar)?;
    }
    let structural_types = calls.plan().structural_types.as_slice();
    push_count(&mut digest, declaration.structural_parameters.len())?;
    for (ordinal, parameter) in declaration.structural_parameters.iter().enumerate() {
        if usize::try_from(parameter.position).ok() != Some(ordinal) {
            return Err(
                "direct syscall structural parameter positions are not canonical".to_owned(),
            );
        }
        let carrier = calls.carrier(parameter.structural_type).map_err(|carrier_count| {
            format!(
                "direct syscall structural carrier {:?} resolves to {carrier_count} checked declarations",
                parameter.structural_type,
            )
        })?;
        let carrier_identity = non_empty_identity_text(
            &module.identities,
            carrier.identity,
            "direct syscall structural carrier",
        )?;
        digest.raw(&parameter.position.to_be_bytes());
        digest.byte(multiplicity_tag(parameter.multiplicity));
        digest.byte(access_tag(parameter.access));
        digest.string(carrier_identity);

        if !strictly_increasing(parameter.qualifications.iter().copied()) {
            return Err(
                "direct syscall root structural qualifications are not strictly canonical"
                    .to_owned(),
            );
        }
        push_count(&mut digest, parameter.qualifications.len())?;
        for &domain in parameter.qualifications.iter() {
            encode_structural_domain(
                &mut digest,
                domain,
                parameter.structural_type,
                module,
                calls,
            )?;
        }

        if !strictly_increasing(parameter.projected_qualifications.iter()) {
            return Err(
                "direct syscall projected structural qualifications are not strictly canonical"
                    .to_owned(),
            );
        }
        push_count(&mut digest, parameter.projected_qualifications.len())?;
        for projected in parameter.projected_qualifications.iter() {
            if projected.path.is_empty() {
                return Err(
                    "direct syscall projected structural qualification requires a child path"
                        .to_owned(),
                );
            }
            let expected_carrier = terminal_semantics::qualification_path_carrier(
                structural_types.iter(),
                parameter.structural_type,
                &projected.path,
            )
            .ok_or_else(|| {
                "direct syscall projected qualification path has no exact carrier".to_owned()
            })?;
            encode_qualification_path(&mut digest, &projected.path, module, calls, closed)?;
            encode_structural_domain(
                &mut digest,
                projected.domain,
                expected_carrier,
                module,
                calls,
            )?;
        }

        if !strictly_increasing(parameter.additional_input_qualifications.iter()) {
            return Err(
                "direct syscall input observation qualifications are not strictly canonical"
                    .to_owned(),
            );
        }
        push_count(&mut digest, parameter.additional_input_qualifications.len())?;
        for observation in parameter.additional_input_qualifications.iter() {
            let declared = if observation.path.is_empty() {
                parameter.qualifications.contains(&observation.domain)
            } else {
                parameter.projected_qualifications.contains(observation)
            };
            if !declared {
                return Err(
                    "direct syscall input observation references an undeclared qualification"
                        .to_owned(),
                );
            }
            let expected_carrier = terminal_semantics::qualification_path_carrier(
                structural_types.iter(),
                parameter.structural_type,
                &observation.path,
            )
            .ok_or_else(|| {
                "direct syscall input observation path has no exact carrier".to_owned()
            })?;
            encode_qualification_path(&mut digest, &observation.path, module, calls, closed)?;
            encode_structural_domain(
                &mut digest,
                observation.domain,
                expected_carrier,
                module,
                calls,
            )?;
        }
    }

    if !strictly_increasing(declaration.requires.iter()) {
        return Err(
            "direct syscall structural-domain requirements are not strictly canonical".to_owned(),
        );
    }
    push_count(&mut digest, declaration.requires.len())?;
    for requirement in &declaration.requires {
        let argument_ordinal = usize::try_from(requirement.argument_index)
            .map_err(|_| "direct syscall requirement argument index overflows".to_owned())?;
        let parameter = declaration
            .structural_parameters
            .get(argument_ordinal)
            .filter(|parameter| parameter.position == requirement.argument_index)
            .ok_or_else(|| {
                "direct syscall structural-domain requirement names an unknown structural parameter"
                    .to_owned()
            })?;
        let expected_carrier = terminal_semantics::qualification_path_carrier(
            structural_types.iter(),
            parameter.structural_type,
            &requirement.path,
        )
        .ok_or_else(|| {
            "direct syscall structural-domain requirement path has no exact carrier".to_owned()
        })?;
        digest.raw(&requirement.argument_index.to_be_bytes());
        encode_qualification_path(&mut digest, &requirement.path, module, calls, closed)?;
        encode_structural_domain(
            &mut digest,
            requirement.domain,
            expected_carrier,
            module,
            calls,
        )?;
    }

    let checked_argument_contract =
        CheckedSyscallArgumentContractIdentity::from_digest(digest.finish());
    Ok(SyscallTerminalMechanismIdentity::new(target, number, checked_argument_contract).into())
}

fn strictly_increasing<Item: Ord>(mut items: impl Iterator<Item = Item>) -> bool {
    let Some(mut previous) = items.next() else {
        return true;
    };
    for current in items {
        if current <= previous {
            return false;
        }
        previous = current;
    }
    true
}

fn non_empty_identity_text<'a>(
    identities: &'a terminal_psi::TerminalIdentityTable,
    index: TerminalIdentityIndex,
    label: &str,
) -> Result<&'a str, String> {
    if index == TerminalIdentityIndex::ABSENT {
        return Err(format!("{label} has an empty identity"));
    }
    identities
        .text(index)
        .filter(|text| !text.is_empty())
        .ok_or_else(|| format!("{label} identity {index:?} is absent from the closed module"))
}

fn unique_structural_domain(
    module: &TerminalModule,
    domain: StructuralDomainId,
) -> Result<&StructuralDomainDeclaration, String> {
    let mut matches = module
        .types
        .structural_domains
        .iter()
        .filter(|candidate| candidate.id == domain);
    let selected = matches.next().ok_or_else(|| {
        format!("direct syscall structural domain {domain:?} is absent from the closed module")
    })?;
    if matches.next().is_some() {
        return Err(format!(
            "direct syscall structural domain {domain:?} resolves ambiguously in the closed module"
        ));
    }
    Ok(selected)
}

fn encode_structural_domain(
    digest: &mut DomainDigestEncoder,
    domain_id: StructuralDomainId,
    expected_carrier: StructuralTypeId,
    module: &TerminalModule,
    calls: &crate::bindings::boundary_calls::BoundaryCalls<'_>,
) -> Result<(), String> {
    let domain = unique_structural_domain(module, domain_id)?;
    if domain.carrier != expected_carrier {
        return Err(format!(
            "direct syscall structural domain {domain_id:?} carrier {:?} differs from expected carrier {expected_carrier:?}",
            domain.carrier,
        ));
    }
    let domain_identity = non_empty_identity_text(
        &module.identities,
        domain.identity,
        "direct syscall structural domain",
    )?;
    let subject_identity = if domain.subject_identity == TerminalIdentityIndex::ABSENT {
        None
    } else {
        Some(non_empty_identity_text(
            &module.identities,
            domain.subject_identity,
            "direct syscall structural domain subject",
        )?)
    };
    let carrier = calls.carrier(domain.carrier).map_err(|carrier_count| {
        format!(
            "direct syscall domain carrier {:?} resolves to {carrier_count} checked declarations",
            domain.carrier,
        )
    })?;
    let carrier_identity = non_empty_identity_text(
        &module.identities,
        carrier.identity,
        "direct syscall domain carrier",
    )?;
    digest.string(domain_identity);
    digest.optional_string(subject_identity);
    digest.raw(&domain.semantic_domain.get().to_be_bytes());
    digest.string(carrier_identity);
    Ok(())
}

fn encode_qualification_path(
    digest: &mut DomainDigestEncoder,
    path: &[StructuralPathSegment],
    module: &TerminalModule,
    calls: &crate::bindings::boundary_calls::BoundaryCalls<'_>,
    closed: &terminal_codec::ClosedTerminalModule,
) -> Result<(), String> {
    push_count(digest, path.len())?;
    for segment in path {
        match segment {
            StructuralPathSegment::Field(field_identity) => {
                let field_name = non_empty_identity_text(
                    &module.identities,
                    *field_identity,
                    "direct syscall qualification path field",
                )?;
                digest.byte(SegmentTag::Field as u8);
                digest.string(field_name);
            }
            StructuralPathSegment::FixedIndex(index) => {
                digest.byte(SegmentTag::FixedIndex as u8);
                digest.raw(&index.to_be_bytes());
            }
            StructuralPathSegment::Referent => {
                digest.byte(SegmentTag::Referent as u8);
            }
            StructuralPathSegment::FixedRange { start, end } => {
                digest.byte(SegmentTag::FixedRange as u8);
                digest.raw(&start.to_be_bytes());
                digest.raw(&end.to_be_bytes());
            }
            StructuralPathSegment::Case(case_id) => {
                digest.byte(SegmentTag::Case as u8);
                digest.raw(&case_id.get().to_be_bytes());
            }
            StructuralPathSegment::AllElements => {
                digest.byte(SegmentTag::AllElements as u8);
            }
            StructuralPathSegment::RepresentationView {
                structural_type,
                stored_scalar,
            } => {
                let view_carrier = calls.carrier(*structural_type).map_err(|carrier_count| {
                    format!(
                        "direct syscall representation-view carrier {:?} resolves to {carrier_count} checked declarations",
                        structural_type,
                    )
                })?;
                let carrier_identity = non_empty_identity_text(
                    &module.identities,
                    view_carrier.identity,
                    "direct syscall representation-view carrier",
                )?;
                digest.byte(SegmentTag::RepresentationView as u8);
                digest.string(carrier_identity);
                match stored_scalar {
                    Some(scalar) => {
                        digest.byte(1);
                        let closed_scalar = closed.closed_types().scalar(*scalar).map_err(
                            |cause| {
                                format!(
                                    "direct syscall representation-view scalar is not retained: {cause}"
                                )
                            },
                        )?;
                        encode_scalar(digest, closed_scalar)?;
                    }
                    None => digest.byte(0),
                }
            }
            StructuralPathSegment::RuntimeIndex { .. } => {
                return Err(
                    "direct syscall qualification path cannot contain a runtime index".to_owned(),
                );
            }
        }
    }
    Ok(())
}

fn push_count(digest: &mut DomainDigestEncoder, count: usize) -> Result<(), String> {
    digest.raw(
        &u32::try_from(count)
            .map_err(|_| "checked syscall argument-contract count exceeds u32".to_owned())?
            .to_be_bytes(),
    );
    Ok(())
}

fn encode_scalar(digest: &mut DomainDigestEncoder, scalar: ClosedScalarType) -> Result<(), String> {
    match scalar {
        ClosedScalarType::Callable(_) => {
            return Err(
                "direct syscall arguments cannot contain local callable descriptors".to_owned(),
            );
        }
        ClosedScalarType::UnsizedBoolean => {
            return Err("direct syscall arguments require an explicit Boolean width".to_owned());
        }
        ClosedScalarType::BooleanBits(width) => {
            digest.byte(3);
            digest.raw(&width.bits().to_be_bytes());
        }
        ClosedScalarType::Integer(integer) => {
            digest.byte(1);
            digest.byte(match integer.carrier() {
                IntegerCarrier::Fixed => 0,
                IntegerCarrier::Address => 1,
                IntegerCarrier::Unbounded => {
                    return Err("an unbounded integer has no syscall representation".to_owned());
                }
            });
            digest.byte(match integer.sign() {
                IntegerSign::Signed => 0,
                IntegerSign::Unsigned => 1,
            });
            digest.raw(&integer.bits().to_be_bytes());
        }
        ClosedScalarType::IeeeFloat(format) => {
            digest.byte(2);
            digest.byte(match format {
                IeeeFloatFormat::Binary32 => 0,
                IeeeFloatFormat::Binary64 => 1,
            });
        }
    }
    Ok(())
}

const fn multiplicity_tag(multiplicity: StructuralMultiplicity) -> u8 {
    match multiplicity {
        StructuralMultiplicity::Unrestricted => 0,
        StructuralMultiplicity::Affine => 1,
        StructuralMultiplicity::Linear => 2,
    }
}

const fn access_tag(access: StructuralAccess) -> u8 {
    match access {
        StructuralAccess::Owned => 0,
        StructuralAccess::SharedBorrow => 1,
        StructuralAccess::MutableBorrow => 2,
        StructuralAccess::WriteOnlyBorrow => 3,
    }
}

#[cfg(test)]
mod closed_width_tests {
    use super::*;
    use semantic_vocabulary::ClosedIntegerType;

    #[test]
    fn closed_scalar_commitments_keep_the_legacy_big_endian_width_bytes() {
        for (integer, bytes) in [
            (
                ClosedIntegerType::new(IntegerSign::Signed, 24).unwrap(),
                [1, 0, 0, 0, 24],
            ),
            (
                ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                [1, 0, 1, 0, 32],
            ),
            (ClosedIntegerType::address(48).unwrap(), [1, 1, 1, 0, 48]),
        ] {
            let mut actual = DomainDigestEncoder::new(b"closed-width-wire-test\0");
            encode_scalar(&mut actual, ClosedScalarType::Integer(integer)).unwrap();
            let mut legacy = DomainDigestEncoder::new(b"closed-width-wire-test\0");
            legacy.raw(&bytes);
            assert_eq!(actual.finish(), legacy.finish());
        }
    }
}

#[cfg(test)]
mod syscall_argument_contract_tests {
    use super::*;
    use crate::admission::SerialAdmission;
    use crate::bindings::boundary_calls::BoundaryCalls;
    use abstract_operations::{
        AbstractBlock, AbstractBoundaryResult, AbstractFunction, AbstractFunctionResult,
        AbstractOperation, AbstractOperationPlan, StructuralTypeCatalog,
    };
    use semantic_vocabulary::{
        BlockId, BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, DomainSemanticId,
        IntegerType, MachineId, ObligationId, OperationId, PlaceId, ScalarType, StructuralFieldId,
        ValueId,
    };
    use terminal_psi::{
        BindingRelevance, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, BoundaryParameterKind, NominalDeclarationIdentity,
        StructuralArgument, StructuralDomainRequirement, StructuralFieldDeclaration,
        StructuralFieldType, StructuralParameterDeclaration, StructuralPathQualification,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityTableBuilder,
    };

    struct SyscallFixture {
        closed: terminal_codec::ClosedTerminalModule,
        plan: AbstractOperationPlan,
        boundary: BoundaryMachineId,
        field_header: TerminalIdentityIndex,
        field_body: TerminalIdentityIndex,
        root_domain_a: StructuralDomainId,
        root_domain_b: StructuralDomainId,
        child_domain_a: StructuralDomainId,
        child_domain_b: StructuralDomainId,
        record_type: StructuralTypeId,
        child_type: StructuralTypeId,
    }

    fn build_fixture(
        root_qualifications: Vec<StructuralDomainId>,
        projected_qualifications: Vec<StructuralPathQualification>,
        requires: Vec<StructuralDomainRequirement>,
        call_access: StructuralAccess,
        mutate_domain_subject: bool,
    ) -> SyscallFixture {
        let mut identities = TerminalIdentityTableBuilder::default();
        let boundary_name = identities.intern("linux::syscall::write_buf");
        let owner_name = identities.intern("linux::syscall");
        let child_name = identities.intern("linux::Header");
        let record_name = identities.intern("linux::Packet");
        let field_header = identities.intern("header");
        let field_body = identities.intern("body");
        let root_domain_a_name = identities.intern("linux::ReadyPacket");
        let root_domain_b_name = identities.intern("linux::FlushedPacket");
        let child_domain_a_name = identities.intern("linux::ValidHeader");
        let child_domain_b_name = identities.intern("linux::SignedHeader");
        let subject_a = identities.intern("linux::Packet<'io>");
        let subject_b = identities.intern("linux::Packet<'alt>");

        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let child_type = StructuralTypeId::new(1).unwrap();
        let record_type = StructuralTypeId::new(2).unwrap();
        let root_domain_a = StructuralDomainId::new(1).unwrap();
        let root_domain_b = StructuralDomainId::new(2).unwrap();
        let child_domain_a = StructuralDomainId::new(3).unwrap();
        let child_domain_b = StructuralDomainId::new(4).unwrap();
        let boundary = BoundaryMachineId::new(1).unwrap();
        let entry = MachineId::new(1).unwrap();
        let place = PlaceId::new(1).unwrap();

        let structural_types = vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: child_type,
                identity: child_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(u64_scalar),
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: record_type,
                identity: record_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![
                        StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralFieldId::new(1).unwrap(),
                            identity: field_header,
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Structural(child_type),
                            inline_carrier: None,
                            storage: None,
                        },
                        StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralFieldId::new(2).unwrap(),
                            identity: field_body,
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Structural(child_type),
                            inline_carrier: None,
                            storage: None,
                        },
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];

        let make_domain = |id: StructuralDomainId,
                           semantic_id: u64,
                           identity: TerminalIdentityIndex,
                           subject_identity: TerminalIdentityIndex,
                           carrier: StructuralTypeId| {
            StructuralDomainDeclaration {
                required_memberships: None,
                complete_predicate_theory: false,
                predicate: None,
                id,
                semantic_domain: DomainSemanticId::new(semantic_id).unwrap(),
                identity,
                carrier,
                subject_identity,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: None,
                access_policy: None,
            }
        };

        let structural_domains = vec![
            make_domain(
                root_domain_a,
                10,
                root_domain_a_name,
                if mutate_domain_subject {
                    subject_b
                } else {
                    subject_a
                },
                record_type,
            ),
            make_domain(
                root_domain_b,
                11,
                root_domain_b_name,
                subject_a,
                record_type,
            ),
            make_domain(
                child_domain_a,
                12,
                child_domain_a_name,
                TerminalIdentityIndex::ABSENT,
                child_type,
            ),
            make_domain(
                child_domain_b,
                13,
                child_domain_b_name,
                TerminalIdentityIndex::ABSENT,
                child_type,
            ),
        ];

        let declaration = BoundaryMachineDeclaration {
            id: boundary,
            declaration: None,
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Trait,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            identity: boundary_name,
            owner: NominalDeclarationIdentity::new(owner_name),
            attachment: None,
            parameter_order: vec![
                BoundaryParameterKind::Scalar,
                BoundaryParameterKind::Structural,
            ],
            scalar_parameters: vec![u64_scalar],
            scalar_secret_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: vec![StructuralParameterDeclaration {
                place,
                position: 0,
                structural_type: record_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: root_qualifications.into(),
                projected_qualifications: projected_qualifications.into(),
                additional_input_qualifications: Vec::new().into(),
            }],
            result: BoundaryMachineResult::Unit,
            result_lifetimes: None,
            requires,
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        };

        let mut module = TerminalModule::declarations();
        module.identities = identities.build();
        module.types.structural_types = structural_types.clone();
        module.types.structural_domains = structural_domains;
        module.interfaces.boundary_machines = vec![declaration.clone()];
        let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();

        let operation = AbstractOperation::BoundaryCall {
            psi_operation: OperationId::new(1).unwrap(),
            suspension_crossing: None,
            boundary,
            result: AbstractBoundaryResult::Unit,
            arguments: vec![ValueId::new(1).unwrap()],
            structural_arguments: vec![StructuralArgument::whole(place, call_access)],
            completion_claim_sources: Vec::new(),
            completion_receipts: Vec::new(),
        };
        let block = AbstractBlock {
            block: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![operation],
        };
        let function = AbstractFunction {
            machine: entry,
            attachment: None,
            entry: BlockId::new(1).unwrap(),
            parameters: Vec::new().into(),
            structural_parameters: Vec::new().into(),
            entry_claims: Vec::new().into(),
            block_entry_claims: Vec::new().into(),
            published_service_ceiling: Vec::new().into(),
            result: AbstractFunctionResult::Unit,
            blocks: vec![block],
            place_facts: Vec::new().into(),
            inlined_origins: Default::default(),
            secret_values: Default::default(),
        };
        let plan = AbstractOperationPlan {
            psi: closed.identity(),
            entry,
            structural_types: StructuralTypeCatalog::new(structural_types, Vec::new()),
            boundary_machines: vec![declaration],
            provider_candidates: Vec::new(),
            callables: Default::default(),
            identities: closed.module().identities.clone(),
            functions: vec![function],
            proved_value_ranges: Default::default(),
        };

        SyscallFixture {
            closed,
            plan,
            boundary,
            field_header,
            field_body,
            root_domain_a,
            root_domain_b,
            child_domain_a,
            child_domain_b,
            record_type,
            child_type,
        }
    }

    fn contract_digest(fixture: &SyscallFixture) -> Result<[u8; 32], String> {
        let (calls, _) =
            BoundaryCalls::scan::<SerialAdmission>(&fixture.plan, fixture.closed.module());
        let mechanism = conservative_syscall_terminal_mechanism(
            target::TargetProfile::LinuxX64,
            1,
            &calls,
            fixture.boundary,
            &fixture.closed,
        )?;
        match mechanism {
            TerminalMechanismIdentity::Syscall(syscall) => {
                Ok(syscall.checked_argument_contract().as_bytes())
            }
            TerminalMechanismIdentity::CompilerIntrinsic(_)
            | TerminalMechanismIdentity::NormalizedForeign(_)
            | TerminalMechanismIdentity::CheckedPhysical(_)
            | TerminalMechanismIdentity::Table { .. } => {
                panic!("expected syscall mechanism identity")
            }
        }
    }

    #[test]
    fn qualified_direct_syscalls_admit_and_separate_distinct_contracts() {
        let unqualified = build_fixture(
            Vec::new(),
            Vec::new(),
            Vec::new(),
            StructuralAccess::SharedBorrow,
            false,
        );
        let root_a = build_fixture(
            vec![unqualified.root_domain_a],
            Vec::new(),
            Vec::new(),
            StructuralAccess::SharedBorrow,
            false,
        );
        let root_a_alt_subject = build_fixture(
            vec![unqualified.root_domain_a],
            Vec::new(),
            Vec::new(),
            StructuralAccess::SharedBorrow,
            true,
        );
        let root_b = build_fixture(
            vec![unqualified.root_domain_b],
            Vec::new(),
            Vec::new(),
            StructuralAccess::SharedBorrow,
            false,
        );
        let projected_header = build_fixture(
            Vec::new(),
            vec![StructuralPathQualification {
                path: [StructuralPathSegment::Field(unqualified.field_header)].into(),
                domain: unqualified.child_domain_a,
            }],
            Vec::new(),
            StructuralAccess::SharedBorrow,
            false,
        );
        let projected_body = build_fixture(
            Vec::new(),
            vec![StructuralPathQualification {
                path: [StructuralPathSegment::Field(unqualified.field_body)].into(),
                domain: unqualified.child_domain_a,
            }],
            Vec::new(),
            StructuralAccess::SharedBorrow,
            false,
        );
        let requires_root = build_fixture(
            Vec::new(),
            Vec::new(),
            vec![StructuralDomainRequirement {
                argument_index: 0,
                path: Vec::new(),
                domain: unqualified.root_domain_a,
            }],
            StructuralAccess::SharedBorrow,
            false,
        );
        let requires_projected = build_fixture(
            Vec::new(),
            Vec::new(),
            vec![StructuralDomainRequirement {
                argument_index: 0,
                path: vec![StructuralPathSegment::Field(unqualified.field_header)],
                domain: unqualified.child_domain_b,
            }],
            StructuralAccess::SharedBorrow,
            false,
        );
        let combined = build_fixture(
            vec![unqualified.root_domain_a],
            vec![StructuralPathQualification {
                path: [StructuralPathSegment::Field(unqualified.field_header)].into(),
                domain: unqualified.child_domain_a,
            }],
            vec![StructuralDomainRequirement {
                argument_index: 0,
                path: vec![StructuralPathSegment::Field(unqualified.field_body)],
                domain: unqualified.child_domain_b,
            }],
            StructuralAccess::SharedBorrow,
            false,
        );

        let digests = [
            ("unqualified", contract_digest(&unqualified).unwrap()),
            ("root_a", contract_digest(&root_a).unwrap()),
            (
                "root_a_alt_subject",
                contract_digest(&root_a_alt_subject).unwrap(),
            ),
            ("root_b", contract_digest(&root_b).unwrap()),
            (
                "projected_header",
                contract_digest(&projected_header).unwrap(),
            ),
            ("projected_body", contract_digest(&projected_body).unwrap()),
            ("requires_root", contract_digest(&requires_root).unwrap()),
            (
                "requires_projected",
                contract_digest(&requires_projected).unwrap(),
            ),
            ("combined", contract_digest(&combined).unwrap()),
        ];

        for left_index in 0..digests.len() {
            assert_ne!(
                digests[left_index].1, [0; 32],
                "{} digest must be nonzero",
                digests[left_index].0
            );
            for right_index in (left_index + 1)..digests.len() {
                assert_ne!(
                    digests[left_index].1, digests[right_index].1,
                    "distinct syscall argument contracts `{}` and `{}` must never collide",
                    digests[left_index].0, digests[right_index].0
                );
            }
        }
        // Determinism: identical contracts compute identical digests.
        let combined_clone = build_fixture(
            vec![unqualified.root_domain_a],
            vec![StructuralPathQualification {
                path: [StructuralPathSegment::Field(unqualified.field_header)].into(),
                domain: unqualified.child_domain_a,
            }],
            vec![StructuralDomainRequirement {
                argument_index: 0,
                path: vec![StructuralPathSegment::Field(unqualified.field_body)],
                domain: unqualified.child_domain_b,
            }],
            StructuralAccess::SharedBorrow,
            false,
        );
        assert_eq!(
            contract_digest(&combined).unwrap(),
            contract_digest(&combined_clone).unwrap()
        );
    }

    #[test]
    fn malformed_or_mismatched_qualified_syscall_contracts_fail_closed() {
        let base = build_fixture(
            Vec::new(),
            Vec::new(),
            Vec::new(),
            StructuralAccess::SharedBorrow,
            false,
        );

        // 1. Mismatched call access fails closed.
        let bad_access = build_fixture(
            vec![base.root_domain_a],
            Vec::new(),
            Vec::new(),
            StructuralAccess::MutableBorrow,
            false,
        );
        assert!(contract_digest(&bad_access).is_err());

        // 2. Wrong carrier on root qualification (child domain attached to parent record) fails closed.
        let wrong_root_carrier = build_fixture(
            vec![base.child_domain_a],
            Vec::new(),
            Vec::new(),
            StructuralAccess::SharedBorrow,
            false,
        );
        assert!(
            contract_digest(&wrong_root_carrier)
                .unwrap_err()
                .contains("differs from expected carrier")
        );

        // 3. Wrong carrier on projected qualification (parent domain attached to child field) fails closed.
        let wrong_projected_carrier = build_fixture(
            Vec::new(),
            vec![StructuralPathQualification {
                path: [StructuralPathSegment::Field(base.field_header)].into(),
                domain: base.root_domain_a,
            }],
            Vec::new(),
            StructuralAccess::SharedBorrow,
            false,
        );
        assert!(
            contract_digest(&wrong_projected_carrier)
                .unwrap_err()
                .contains("differs from expected carrier")
        );

        // 4. Empty path on projected qualification fails closed.
        let empty_projected = build_fixture(
            Vec::new(),
            vec![StructuralPathQualification {
                path: [].into(),
                domain: base.root_domain_a,
            }],
            Vec::new(),
            StructuralAccess::SharedBorrow,
            false,
        );
        assert!(
            contract_digest(&empty_projected)
                .unwrap_err()
                .contains("requires a child path")
        );

        // 5. Unknown domain ID in `requires` fails closed.
        let unknown_domain = build_fixture(
            Vec::new(),
            Vec::new(),
            vec![StructuralDomainRequirement {
                argument_index: 0,
                path: Vec::new(),
                domain: StructuralDomainId::new(99).unwrap(),
            }],
            StructuralAccess::SharedBorrow,
            false,
        );
        assert!(
            contract_digest(&unknown_domain)
                .unwrap_err()
                .contains("is absent from the closed module")
        );

        // 6. Out-of-range argument_index in `requires` fails closed.
        let bad_arg_index = build_fixture(
            Vec::new(),
            Vec::new(),
            vec![StructuralDomainRequirement {
                argument_index: 3,
                path: Vec::new(),
                domain: base.root_domain_a,
            }],
            StructuralAccess::SharedBorrow,
            false,
        );
        assert!(
            contract_digest(&bad_arg_index)
                .unwrap_err()
                .contains("unknown structural parameter")
        );

        // 7. RuntimeIndex in `requires` path fails closed.
        let runtime_index_path = build_fixture(
            Vec::new(),
            Vec::new(),
            vec![StructuralDomainRequirement {
                argument_index: 0,
                path: vec![StructuralPathSegment::RuntimeIndex {
                    index: ValueId::new(1).unwrap(),
                    obligation: ObligationId::new(1).unwrap(),
                }],
                domain: base.child_domain_a,
            }],
            StructuralAccess::SharedBorrow,
            false,
        );
        assert!(contract_digest(&runtime_index_path).is_err());

        // 8. Tampering with plan boundary declaration relative to closed module fails closed.
        let mut tampered = build_fixture(
            vec![base.root_domain_a],
            Vec::new(),
            Vec::new(),
            StructuralAccess::SharedBorrow,
            false,
        );
        tampered.plan.boundary_machines[0].structural_parameters[0].qualifications =
            Vec::new().into();
        assert!(
            contract_digest(&tampered)
                .unwrap_err()
                .contains("differs from its retained closed module")
        );
        let _ = (base.record_type, base.child_type);
    }
}
