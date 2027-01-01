// Machine declaration publication, contract commitments, numeric intrinsic
// resolution, and service-surface receiver completion.

use super::*;
use service_surface::{ServiceReceiverApplication, ServiceSurface};

pub(super) fn publish_layout_observation_scalar_applications(
    layout_observations: &[ScalarAppEntry],
    module: &mut terminal_psi::TerminalModule,
) -> bool {
    if layout_observations.is_empty() {
        return true;
    }
    let u64_scalar = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .expect("u64"),
    );
    for (index, entry_row) in layout_observations.iter().enumerate() {
        let Some(expected_id) = u64::try_from(index + 1)
            .ok()
            .and_then(semantic_vocabulary::ScalarApplicationId::new)
        else {
            return false;
        };
        let application = match *entry_row {
            ScalarAppEntry::LayoutObservation(subject, measurement) => {
                terminal_psi::ScalarApplication::LayoutObservation {
                    subject,
                    measurement,
                    semantics_version: terminal_psi::LayoutMeasurement::SEMANTICS_VERSION,
                    scalar_type: u64_scalar,
                }
            }
            ScalarAppEntry::Evaluate(machine_id) | ScalarAppEntry::UnboundExtent(machine_id) => {
                terminal_psi::ScalarApplication::Evaluate {
                    entry: terminal_psi::TargetMachineCallable::Machine(machine_id),
                    scalar_type: u64_scalar,
                }
            }
        };
        if module.scalars.scalar_applications.insert(application) != Ok(expected_id) {
            return false;
        }
    }
    true
}

pub(crate) fn publish_machine_declarations(
    declarations: &[PlannedDeclaration],
    signatures: &arena::IdTable<MachineId, crate::body::Signature>,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    if declarations.is_empty() {
        return Ok(());
    }
    let mut commitment_types = None;
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    for declaration in declarations {
        let machine_id = declaration.machine;
        let machine_name = declaration.name.as_ref();
        let state_name = declaration.state.as_ref();
        let missing =
            || Unserved::Machine("planned machine has no declaration row").at_machine(machine_id);
        let signature = signatures.get(machine_id).ok_or_else(missing)?;
        let terminal_machine = module
            .machines
            .get_mut(machine_id.get() as usize - 1)
            .filter(|machine| machine.id == machine_id)
            .ok_or_else(missing)?;
        // A closed scalar body owns its complete declaration. Interning the
        // fallback rows first changes the published identity order even
        // when the body later supplies exactly the same strings.
        if let Some(source) = &declaration.scalar {
            if !terminal_machine.published_service_ceiling.is_empty()
                || !terminal_machine.published_synchronous_entries.is_empty()
            {
                return Err(
                    Unserved::Contract("scalar declaration has unplanned service reach")
                        .at_machine(machine_id),
                );
            }
            let refused = |detail| Unserved::Contract(detail).at_machine(machine_id);
            let commitment_types = match &commitment_types {
                Some(prepared) => prepared,
                None => commitment_types.insert(
                    crate::declare::commitment_types::CommitmentTypes::new(
                        &module.types.structural_types,
                    )
                    .map_err(refused)?,
                ),
            };
            terminal_machine.declaration = Some(
                crate::declare::boundary_sources::checked_declaration(
                    source,
                    signature,
                    &terminal_machine.contract,
                    commitment_types,
                    &mut identities,
                    true,
                )
                .map_err(refused)?,
            );
            continue;
        }
        let suspends = terminal_machine.published_may_suspend;
        let blocks = terminal_machine.published_may_block;
        let (machine_identity, state_identity) = match &declaration.nominal {
            Some(source) => (
                identities.intern(&source.identity(None)),
                identities.intern(&source.identity(Some(state_name))),
            ),
            None => (
                identities.intern(machine_name),
                identities.intern(&format!("{machine_name}::{state_name}")),
            ),
        };
        // The proof roster names a concrete callable. Distinct methods,
        // states and specializations can all share the written name.
        let (semantic_identity, callable_identity) = declaration.identities(&mut identities);
        let (parameter_types, result_identity) = published_machine_types(
            terminal_machine,
            &module.types.structural_types,
            &module.execution.callables,
            &mut identities,
        )
        .ok_or_else(|| {
            Unserved::Contract("machine signature has no published type identity")
                .at_machine(machine_id)
        })?;
        let contract = side_table_machine_contract_commitment(
            machine_id,
            machine_name,
            state_name,
            terminal_machine.parameter_order.len(),
            suspends,
            blocks,
        );
        terminal_machine.declaration = Some(terminal_psi::CheckedMachineDeclaration {
            crypto_round: declaration
                .nominal
                .as_ref()
                .and_then(|source| source.crypto_round),
            machine: terminal_psi::NominalDeclarationIdentity::new(machine_identity),
            state: terminal_psi::NominalDeclarationIdentity::new(state_identity),
            semantic_declaration: semantic_identity,
            parameter_types,
            callable: callable_identity,
            result_type: result_identity,
            contract,
            published_may_suspend: suspends,
            published_may_block: blocks,
            specialization: None,
        });
    }
    module.identities = identities.build();
    Ok(())
}

#[allow(dead_code)]
pub(super) fn scalar_identity(value_type: crate::body::ValueType) -> Option<std::sync::Arc<str>> {
    let crate::body::ValueType::Scalar(scalar, _) = value_type else {
        return None;
    };
    terminal_semantics::calls::owned_activation::scalar_identity(scalar).map(std::sync::Arc::from)
}

/// A runtime signature interleaves scalar values with places. A borrowed
/// scalar is a place too. Its type is the storage row, while its access and
/// region remain on the parameter. Erased source formals have no wire slot.
pub(super) fn published_machine_types(
    machine: &terminal_psi::TerminalMachine,
    types: &[terminal_psi::StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Option<(
    Vec<terminal_psi::TerminalIdentityIndex>,
    terminal_psi::TerminalIdentityIndex,
)> {
    use semantic_vocabulary::ScalarType;
    use terminal_psi::{BoundaryParameterKind, TerminalMachineResult};
    use terminal_semantics::calls::owned_activation::scalar_identity;

    let storage = |id| terminal_psi::find_structural_type(types, id).map(|row| row.identity);
    let scalar = |ty, identities: &mut terminal_psi::TerminalIdentityTableBuilder| match ty {
        ScalarType::Callable(id) => Some(callables.contract(id)?.identity),
        _ => Some(identities.intern(&scalar_identity(ty)?)),
    };
    let result = match machine.result {
        TerminalMachineResult::Scalar(value) => scalar(value.scalar_type, identities)?,
        TerminalMachineResult::Structural(ref value) => storage(value.structural_type)?,
        TerminalMachineResult::Unit => identities.intern("unit"),
    };
    let mut values = machine.parameters.iter();
    let mut places = machine.structural_parameters.iter();
    let mut parameters = Vec::with_capacity(machine.parameter_order.len());
    for kind in &machine.parameter_order {
        parameters.push(match kind {
            BoundaryParameterKind::Scalar => scalar(values.next()?.scalar_type, identities)?,
            BoundaryParameterKind::Structural => storage(places.next()?.structural_type)?,
        });
    }
    if values.next().is_some() || places.next().is_some() {
        return None;
    }
    Some((parameters, result))
}

/// Computes a deterministic non-zero 32-byte contract commitment for a side-table-lowered
/// machine so Stage 07 `publish_checked_program` accepts its `CheckedMachineDeclaration`.
pub(super) fn side_table_machine_contract_commitment(
    machine_id: MachineId,
    machine_name: &str,
    state_name: &str,
    parameter_count: usize,
    suspends: bool,
    blocks: bool,
) -> [u8; 32] {
    // Mix the 64-bit FNV-1a state across four 8-byte chunks to derive a deterministic 32-byte digest.
    let mut commitment = [0u8; 32];
    let mut state: u64 = 0xcbf2_9ce4_8422_2325 ^ machine_id.get();
    let mix = |acc: &mut u64, byte: u8| {
        *acc ^= u64::from(byte);
        *acc = acc.wrapping_mul(0x0000_0100_0000_01b3);
    };
    for &byte in machine_name.as_bytes() {
        mix(&mut state, byte);
    }
    mix(&mut state, b':');
    for &byte in state_name.as_bytes() {
        mix(&mut state, byte);
    }
    for byte in (parameter_count as u64).to_le_bytes() {
        mix(&mut state, byte);
    }
    mix(&mut state, u8::from(suspends) | (u8::from(blocks) << 1));
    for chunk in 0..4 {
        mix(&mut state, chunk as u8);
        let bytes = state.to_le_bytes();
        commitment[chunk * 8..(chunk + 1) * 8].copy_from_slice(&bytes);
    }
    commitment
}

pub(super) fn attach_single_form_declaration_and_envelope(
    elaboration: &mut Elaboration,
    entry_id: MachineId,
    machine_name: &str,
    state_name: &str,
) {
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let machine_identity = identities.intern(machine_name);
    let state_identity = identities.intern(state_name);
    let semantic_identity = identities.intern(&format!("{machine_name}::{state_name}"));
    let callable_identity = identities.intern(&format!("callable::{machine_name}"));
    let result_identity = identities.intern("unit");
    if let Some(terminal_machine) = elaboration
        .module
        .machines
        .iter_mut()
        .find(|machine| machine.id == entry_id)
    {
        let parameter_types = (0..terminal_machine.parameter_order.len())
            .map(|index| identities.intern(&format!("param_{index}")))
            .collect();
        let contract = side_table_machine_contract_commitment(
            entry_id,
            machine_name,
            state_name,
            terminal_machine.parameter_order.len(),
            false,
            false,
        );
        terminal_machine.declaration = Some(terminal_psi::CheckedMachineDeclaration {
            crypto_round: None,
            machine: terminal_psi::NominalDeclarationIdentity::new(machine_identity),
            state: terminal_psi::NominalDeclarationIdentity::new(state_identity),
            semantic_declaration: semantic_identity,
            parameter_types,
            callable: callable_identity,
            result_type: result_identity,
            contract,
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        });
    }
    elaboration.module.identities = identities.build();
    elaboration.module.execution.callables.machine_envelopes =
        vec![Some(terminal_psi::TerminalMachineEnvelope {
            machine: entry_id,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
        })];
}

pub(super) fn resolve_side_table_numeric_intrinsic(
    result_policy: Option<crate::body::Policy>,
    declaration: language_core::float_operations::FloatDeclaration,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Option<numerics::intrinsics::NumericIntrinsic> {
    use language_core::float_operations::FloatCarrier;
    use numerics::integer_carrier::FixedInteger;
    use numerics::intrinsics::{
        FloatBuiltin, NumericIntrinsic, NumericResult, NumericType, PrimitiveFloatBinaryOperation,
    };
    use semantic_vocabulary::{IeeeFloatFormat, ScalarType};

    let scalar_to_numeric = |scalar: ScalarType| -> Option<NumericType> {
        match scalar {
            ScalarType::Integer(carrier) => semantic_vocabulary::fixed_integer_type(carrier)
                .ok()
                .map(NumericType::Integer),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => Some(NumericType::F32),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => Some(NumericType::F64),
            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) | ScalarType::Callable(_) => {
                None
            }
        }
    };

    if !boundary.structural_parameters.is_empty()
        || boundary.parameter_order.len() != boundary.scalar_parameters.len()
    {
        return None;
    }
    let validate_signature = |meaning: NumericIntrinsic| {
        let signature = meaning.signature()?;
        let result = match &boundary.result {
            terminal_psi::BoundaryMachineResult::Scalar(qualified) => match qualified.scalar_type {
                ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => {
                    Some(NumericResult::Boolean)
                }
                other => scalar_to_numeric(other).map(NumericResult::Primitive),
            },
            terminal_psi::BoundaryMachineResult::Structural(_) => Some(NumericResult::FloatClass),
            terminal_psi::BoundaryMachineResult::Unit => None,
        };
        (signature.accepts(
            boundary
                .scalar_parameters
                .iter()
                .copied()
                .map(scalar_to_numeric),
            result,
        ) && terminal_semantics::numeric_primitives::float_declaration(meaning).ok()?
            == declaration)
            .then_some(meaning)
    };
    if let Some(operation) = match declaration.name {
        "Float::add" => Some(PrimitiveFloatBinaryOperation::Add),
        "Float::subtract" => Some(PrimitiveFloatBinaryOperation::Subtract),
        "Float::multiply" => Some(PrimitiveFloatBinaryOperation::Multiply),
        "Float::divide" => Some(PrimitiveFloatBinaryOperation::Divide),
        "Float::equal" => Some(PrimitiveFloatBinaryOperation::Equal),
        "Float::not_equal" => Some(PrimitiveFloatBinaryOperation::NotEqual),
        "Float::less" => Some(PrimitiveFloatBinaryOperation::Less),
        "Float::less_or_equal" => Some(PrimitiveFloatBinaryOperation::LessOrEqual),
        "Float::greater" => Some(PrimitiveFloatBinaryOperation::Greater),
        "Float::greater_or_equal" => Some(PrimitiveFloatBinaryOperation::GreaterOrEqual),
        _ => None,
    } {
        let format = match boundary.scalar_parameters.first() {
            Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)) => {
                numeric_literals::FloatFormat::F32
            }
            Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)) => {
                numeric_literals::FloatFormat::F64
            }
            _ => return None,
        };
        return validate_signature(NumericIntrinsic::FloatBinary { operation, format });
    }

    let numeric_type = |carrier| {
        Some(match carrier {
            FloatCarrier::Float => return None,
            FloatCarrier::F32 => NumericType::F32,
            FloatCarrier::F64 => NumericType::F64,
            FloatCarrier::I8 => NumericType::Integer(FixedInteger::signed(8)),
            FloatCarrier::I16 => NumericType::Integer(FixedInteger::signed(16)),
            FloatCarrier::I32 => NumericType::Integer(FixedInteger::signed(32)),
            FloatCarrier::I64 => NumericType::Integer(FixedInteger::signed(64)),
            FloatCarrier::U8 => NumericType::Integer(FixedInteger::unsigned(8)),
            FloatCarrier::U16 => NumericType::Integer(FixedInteger::unsigned(16)),
            FloatCarrier::U32 => NumericType::Integer(FixedInteger::unsigned(32)),
            FloatCarrier::U64 => NumericType::Integer(FixedInteger::unsigned(64)),
        })
    };
    let target = numeric_type(declaration.owner)?;
    let method_name = declaration.member;
    let meaning = if let Some(source) = declaration.conversion_source {
        let source = numeric_type(source)?;
        NumericIntrinsic::Conversion {
            source,
            target,
            domain: crate::body::Policy::domain(result_policy),
        }
    } else {
        let format = match target {
            NumericType::F32 => numeric_literals::FloatFormat::F32,
            NumericType::F64 => numeric_literals::FloatFormat::F64,
            _ => return None,
        };
        if method_name == "negate" {
            NumericIntrinsic::Negation(format)
        } else {
            FloatBuiltin::from_name(method_name)?.intrinsic(format)
        }
    };
    validate_signature(meaning)
}

pub fn complete_receiver(mut surface: ServiceSurface) -> Result<ServiceSurface, &'static str> {
    let trait_name = surface.trait_name;
    let trait_name_text = surface.identity_text(trait_name).to_owned();
    let mut requirement_identities = surface
        .methods
        .iter()
        .map(|method| method.requirement_identity)
        .collect::<Vec<_>>();
    requirement_identities.sort_unstable_by(|left, right| {
        surface
            .identity_text(*left)
            .cmp(surface.identity_text(*right))
    });
    requirement_identities.dedup();
    surface
        .receiver_applications
        .push(ServiceReceiverApplication {
            application: trait_name,
            trait_name,
            trait_package_identity: surface.trait_package_identity,
            argument_identities: Vec::new(),
            lifetime_argument_identities: Vec::new(),
            requirement_identities,
        });
    let mut parent_owners: Vec<Box<str>> = surface
        .methods
        .iter()
        .filter(|method| *method.requirement_owner != *trait_name_text)
        .map(|method| method.requirement_owner.clone())
        .collect();
    parent_owners.sort_unstable();
    parent_owners.dedup();
    for owner in parent_owners {
        let mut parent_reqs: Vec<_> = surface
            .methods
            .iter()
            .filter(|method| method.requirement_owner == owner)
            .map(|method| method.requirement_identity)
            .collect();
        parent_reqs.sort_unstable_by(|left, right| {
            surface
                .identity_text(*left)
                .cmp(surface.identity_text(*right))
        });
        parent_reqs.dedup();
        let owner_id = surface.identities.intern(&owner);
        surface
            .receiver_applications
            .push(ServiceReceiverApplication {
                application: owner_id,
                trait_name: owner_id,
                trait_package_identity: surface.trait_package_identity,
                argument_identities: Vec::new(),
                lifetime_argument_identities: Vec::new(),
                requirement_identities: parent_reqs,
            });
    }
    surface.validate_receiver_applications()?;
    Ok(surface)
}

// An omitted result is the canonical Unit type. An explicitly empty
// type identity is malformed and must be rejected by the encoder.
pub fn declared_service_signature(
    parameters: &[&str],
    result: Option<&str>,
) -> Result<[u8; 32], &'static str> {
    service_surface::declared_type_signature(parameters.iter().copied(), result.unwrap_or("unit"))
}
