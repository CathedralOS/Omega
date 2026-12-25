// Encodes and decodes ClosedReachApplication — the closed service reach,
// operational contract dependencies, telescope bindings, and forwarded call
// graph of an applied machine.
use semantic_vocabulary::{ServiceId, StructuralFieldId};
use terminal_psi::{
    CallSite, ClosedForwardedBoundaryCall, ClosedForwardedCall, ClosedReachApplication,
    ClosedReachArgument, ClosedReachCall, ClosedReachCallApplication, ClosedReachCapture,
    ClosedReachMachineBinding, ClosedReachParameter, ClosedReachSchema, ClosedWriteFrameDependency,
    ContractDependency, PublishedWriteFrame, WriteFrameBinderMapping, WriteFrameTarget,
};

use super::CodecError;

use super::wire::{Reader, Writer};
use crate::fields::{Field, InvocationSite};
use crate::wire::{
    bounded_count, decode_counted, decode_ids, decode_optional_id, encode_optional_id,
};
use terminal_psi::TerminalIdentityIndex;

pub fn encode(
    writer: &mut Writer,
    application: Option<&ClosedReachApplication>,
) -> Result<(), CodecError> {
    let Some(application) = application else {
        writer.boolean(false);
        return Ok(());
    };
    writer.boolean(true);
    writer.u32(application.template_identity.0);
    writer.bytes(&application.template_commitment);
    encode_operational(
        writer,
        application.template_base_commitment,
        &application.suspension_dependency,
        &application.blocking_dependency,
        &application.crash_dependencies,
        &application.termination_dependency,
        &application.write_frame_dependency,
    )?;
    writer.bytes(&application.specialization_commitment);
    encode_kinds(writer, &application.parameter_kinds)?;
    encode_telescope(writer, &application.telescope)?;
    writer.boolean(application.capture.is_some());
    if let Some(capture) = &application.capture {
        writer.u32(capture.template_identity.0);
        writer.bytes(&capture.template_commitment);
        encode_operational(
            writer,
            capture.template_base_commitment,
            &capture.suspension_dependency,
            &capture.blocking_dependency,
            &capture.crash_dependencies,
            &capture.termination_dependency,
            &capture.write_frame_dependency,
        )?;
        writer.bytes(&capture.specialization_commitment);
        encode_kinds(writer, &capture.parameter_kinds)?;
        encode_telescope(writer, &capture.telescope)?;
    }
    encode_service_ceiling(writer, &application.reach_dependency.concrete)?;
    writer.len(
        "reach dependencies",
        application.reach_dependency.parameters.len(),
    )?;
    writer.reserve(
        application
            .reach_dependency
            .parameters
            .len()
            .saturating_mul(4),
    );
    for binder in &application.reach_dependency.parameters {
        writer.u32(*binder);
    }
    writer.len("reach calls", application.calls.len())?;
    for call in &application.calls {
        InvocationSite::write(writer, &call.site)?;
        writer.u32(call.binder);
        writer.boolean(call.application.is_some());
        if let Some(application) = &call.application {
            writer.id(application.callee);
            writer.bytes(&application.specialization_commitment);
            writer.len("reach call arguments", application.arguments.len())?;
            for argument in &application.arguments {
                encode_argument(writer, argument);
            }
        }
    }
    writer.len("forwarded calls", application.forwarded_calls.len())?;
    for call in &application.forwarded_calls {
        encode_call_site(writer, call.site);
        writer.id(call.callee);
        writer.len("forwarded call bindings", call.bindings.len())?;
        writer.reserve(call.bindings.len().saturating_mul(8));
        for &(callee_binder, caller_binder) in &call.bindings {
            writer.u32(callee_binder);
            writer.u32(caller_binder);
        }
    }
    writer.len(
        "forwarded boundary calls",
        application.forwarded_boundary_calls.len(),
    )?;
    for call in &application.forwarded_boundary_calls {
        encode_call_site(writer, call.site);
        writer.id(call.boundary);
        writer.len("forwarded boundary call bindings", call.bindings.len())?;
        writer.reserve(call.bindings.len().saturating_mul(8));
        for &(boundary_arg, caller_binder) in &call.bindings {
            writer.u32(boundary_arg);
            writer.u32(caller_binder);
        }
    }
    Ok(())
}

fn encode_call_site(writer: &mut Writer, site: CallSite) {
    match site {
        CallSite::Operation(operation) => {
            writer.u8(0);
            writer.id(operation);
        }
        CallSite::Edge(edge) => {
            writer.u8(1);
            writer.id(edge);
        }
    }
}

fn decode_call_site(reader: &mut Reader<'_>) -> Result<CallSite, CodecError> {
    match reader.u8()? {
        0 => Ok(CallSite::Operation(reader.id("OperationId")?)),
        1 => Ok(CallSite::Edge(reader.id("EdgeId")?)),
        tag => Err(CodecError::InvalidTag("CallSite", tag)),
    }
}

fn encode_kinds(writer: &mut Writer, kinds: &[u8]) -> Result<(), CodecError> {
    writer.reserve(4 + kinds.len());
    writer.len("reach parameter kinds", kinds.len())?;
    writer.bytes(kinds);
    Ok(())
}

fn decode_kinds(reader: &mut Reader<'_>) -> Result<Vec<u8>, CodecError> {
    let count = bounded_count(reader, 1)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let bytes = reader.take(count)?;
    // Validate kind tags (0..=5) before allocating so malformed bytes fail fast.
    if let Some(kind) = bytes.iter().copied().find(|&kind| kind > 5) {
        return Err(CodecError::InvalidTag("ReachParameterKind", kind));
    }
    Ok(bytes.to_vec())
}

fn encode_telescope(
    writer: &mut Writer,
    telescope: &[ClosedReachParameter],
) -> Result<(), CodecError> {
    writer.len("reach telescope", telescope.len())?;
    for parameter in telescope {
        match parameter {
            ClosedReachParameter::Type { argument } => {
                writer.u8(0);
                writer.string("reach type argument", argument)?;
            }
            ClosedReachParameter::Const { argument } => {
                writer.u8(1);
                writer.string("reach const argument", &argument.atom())?;
            }
            ClosedReachParameter::Proposition { argument } => {
                writer.u8(2);
                writer.string("reach proposition argument", argument)?;
            }
            ClosedReachParameter::Machine(binding) => {
                // Tag 3 signals an explicit upper_bound service ceiling follows;
                // tag 4 omits it.
                writer.u8(if binding.upper_bound.is_some() { 3 } else { 4 });
                writer.boolean(binding.nominal_requirement.is_some());
                if let Some(requirement) = &binding.nominal_requirement {
                    writer.string("reach requirement", requirement)?;
                }
                encode_kinds(writer, &binding.requirement_parameter_kinds)?;
                writer.len(
                    "reach requirement arguments",
                    binding.requirement_arguments.len(),
                )?;
                writer.reserve(binding.requirement_arguments.len().saturating_mul(4));
                for argument in &binding.requirement_arguments {
                    writer.u32(argument.0);
                }
                if let Some(upper_bound) = &binding.upper_bound {
                    encode_service_ceiling(writer, upper_bound)?;
                }
                writer.boolean(binding.upper_bound_may_suspend);
                writer.boolean(binding.upper_bound_may_block);
                writer.boolean(binding.upper_bound_crashes[0]);
                writer.boolean(binding.upper_bound_crashes[1]);
                writer.boolean(binding.upper_bound_terminates);
                writer.boolean(binding.selected_may_suspend);
                writer.boolean(binding.selected_may_block);
                writer.boolean(binding.selected_crashes[0]);
                writer.boolean(binding.selected_crashes[1]);
                writer.boolean(binding.selected_terminates);
                writer.u32(binding.selected_identity.0);
                writer.bytes(&binding.selected_contract_commitment);
                encode_service_ceiling(writer, &binding.selected_reach)?;
                encode_published_writes(writer, &binding.selected_writes)?;
                encode_optional_id(writer, binding.callee);
                writer.boolean(binding.schema.is_some());
                if let Some(schema) = &binding.schema {
                    writer.u32(schema.template_identity.0);
                    writer.bytes(&schema.template_commitment);
                }
            }
        }
    }
    Ok(())
}

pub fn decode(reader: &mut Reader<'_>) -> Result<Option<ClosedReachApplication>, CodecError> {
    if !reader.boolean()? {
        return Ok(None);
    }
    let template_identity = TerminalIdentityIndex(reader.u32()?);
    let template_commitment = reader.array()?;
    let (
        template_base_commitment,
        suspension_dependency,
        blocking_dependency,
        crash_dependencies,
        termination_dependency,
        write_frame_dependency,
    ) = decode_operational(reader)?;
    let specialization_commitment = reader.array()?;
    let parameter_kinds = decode_kinds(reader)?;
    let telescope = decode_telescope(reader)?;
    let capture = if reader.boolean()? {
        let template_identity = TerminalIdentityIndex(reader.u32()?);
        let template_commitment = reader.array()?;
        let (
            template_base_commitment,
            suspension_dependency,
            blocking_dependency,
            crash_dependencies,
            termination_dependency,
            write_frame_dependency,
        ) = decode_operational(reader)?;
        Some(ClosedReachCapture {
            template_identity,
            template_commitment,
            template_base_commitment,
            suspension_dependency,
            blocking_dependency,
            crash_dependencies,
            termination_dependency,
            write_frame_dependency,
            specialization_commitment: reader.array()?,
            parameter_kinds: decode_kinds(reader)?,
            telescope: decode_telescope(reader)?,
        })
    } else {
        None
    };
    Ok(Some(ClosedReachApplication {
        template_identity,
        template_commitment,
        template_base_commitment,
        suspension_dependency,
        blocking_dependency,
        crash_dependencies,
        termination_dependency,
        write_frame_dependency,
        specialization_commitment,
        parameter_kinds,
        telescope,
        capture,
        reach_dependency: ContractDependency {
            concrete: decode_ids(reader, "ServiceId")?,
            parameters: decode_u32_vec(reader, "reach parameters")?,
        },
        calls: decode_counted(reader, |reader| {
            Ok(ClosedReachCall {
                site: InvocationSite::read(reader)?,
                binder: reader.u32()?,
                application: if reader.boolean()? {
                    Some(ClosedReachCallApplication {
                        callee: reader.id("MachineId")?,
                        specialization_commitment: reader.array()?,
                        arguments: decode_counted(reader, decode_argument)?,
                    })
                } else {
                    None
                },
            })
        })?,
        forwarded_calls: decode_counted(reader, |reader| {
            Ok(ClosedForwardedCall {
                site: decode_call_site(reader)?,
                callee: reader.id("MachineId")?,
                bindings: decode_u32_pair_vec(reader, "forwarded call bindings")?,
            })
        })?,
        forwarded_boundary_calls: decode_counted(reader, |reader| {
            Ok(ClosedForwardedBoundaryCall {
                site: decode_call_site(reader)?,
                boundary: reader.id("BoundaryMachineId")?,
                bindings: decode_u32_pair_vec(reader, "forwarded boundary call bindings")?,
            })
        })?,
    }))
}

pub fn decode_telescope(reader: &mut Reader<'_>) -> Result<Vec<ClosedReachParameter>, CodecError> {
    decode_counted(reader, |reader| {
        Ok(match reader.u8()? {
            0 => ClosedReachParameter::Type {
                argument: reader.arc_str("reach const argument")?,
            },
            1 => ClosedReachParameter::Const {
                argument: application_identity::const_value::CanonicalConstValue::from_atom(
                    &reader.string("reach const argument")?,
                )
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "reach const argument has no canonical value",
                ))?,
            },
            2 => ClosedReachParameter::Proposition {
                argument: reader.arc_str("reach requirement")?,
            },
            tag @ (3 | 4) => {
                let nominal_requirement = if reader.boolean()? {
                    Some(reader.arc_str("reach selected identity")?)
                } else {
                    None
                };
                ClosedReachParameter::Machine(ClosedReachMachineBinding {
                    nominal_requirement,
                    requirement_parameter_kinds: decode_kinds(reader)?,
                    requirement_arguments: decode_identity_vec(
                        reader,
                        "reach requirement arguments",
                    )?,
                    upper_bound: if tag == 3 {
                        Some(decode_ids(reader, "ServiceId")?)
                    } else {
                        None
                    },
                    upper_bound_may_suspend: reader.boolean()?,
                    upper_bound_may_block: reader.boolean()?,
                    upper_bound_crashes: [reader.boolean()?, reader.boolean()?],
                    upper_bound_terminates: reader.boolean()?,
                    selected_may_suspend: reader.boolean()?,
                    selected_may_block: reader.boolean()?,
                    selected_crashes: [reader.boolean()?, reader.boolean()?],
                    selected_terminates: reader.boolean()?,
                    selected_identity: TerminalIdentityIndex(reader.u32()?),
                    selected_contract_commitment: reader.array()?,
                    selected_reach: decode_ids(reader, "ServiceId")?,
                    selected_writes: decode_published_writes(reader)?,
                    callee: decode_optional_id(reader, "MachineId")?,
                    schema: if reader.boolean()? {
                        Some(ClosedReachSchema {
                            template_identity: TerminalIdentityIndex(reader.u32()?),
                            template_commitment: reader.array()?,
                        })
                    } else {
                        None
                    },
                })
            }
            tag => return Err(CodecError::InvalidTag("ClosedReachParameter", tag)),
        })
    })
}

type Dependency = terminal_psi::ContractDependency<bool, Vec<u32>>;

fn encode_term(writer: &mut Writer, term: &Dependency) -> Result<(), CodecError> {
    writer.boolean(term.concrete);
    writer.len("callback dependency", term.parameters.len())?;
    writer.reserve(term.parameters.len().saturating_mul(4));
    for parameter in &term.parameters {
        writer.u32(*parameter);
    }
    Ok(())
}

fn decode_identity_vec(
    reader: &mut Reader<'_>,
    label: &'static str,
) -> Result<Vec<TerminalIdentityIndex>, CodecError> {
    let count = bounded_count(reader, 4)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let raw_bytes = reader.take(count * 4)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong(label))?;
    for chunk in raw_bytes.as_chunks::<4>().0 {
        values.push(TerminalIdentityIndex(u32::from_le_bytes(*chunk)));
    }
    Ok(values)
}

fn decode_u32_vec(reader: &mut Reader<'_>, label: &'static str) -> Result<Vec<u32>, CodecError> {
    let count = bounded_count(reader, 4)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let raw_bytes = reader.take(count * 4)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong(label))?;
    for chunk in raw_bytes.as_chunks::<4>().0 {
        values.push(u32::from_le_bytes(*chunk));
    }
    Ok(values)
}

fn decode_u32_pair_vec(
    reader: &mut Reader<'_>,
    label: &'static str,
) -> Result<Vec<(u32, u32)>, CodecError> {
    let count = bounded_count(reader, 8)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let raw_bytes = reader.take(count * 8)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong(label))?;
    for chunk in raw_bytes.as_chunks::<8>().0 {
        let first = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        let second = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        values.push((first, second));
    }
    Ok(values)
}

fn decode_term(reader: &mut Reader<'_>) -> Result<Dependency, CodecError> {
    Ok(Dependency {
        concrete: reader.boolean()?,
        parameters: decode_u32_vec(reader, "dependency parameters")?,
    })
}

type OperationalTerms = (
    [u8; 32],
    Dependency,
    Dependency,
    [Dependency; 2],
    Dependency,
    ClosedWriteFrameDependency,
);

fn encode_write_frame_paths(
    writer: &mut Writer,
    paths: &[(u32, Vec<StructuralFieldId>)],
) -> Result<(), CodecError> {
    writer.len("write frame paths", paths.len())?;
    for (formal, fields) in paths {
        writer.u32(*formal);
        writer.ids("write frame fields", fields)?;
    }
    Ok(())
}

fn decode_write_frame_paths(
    reader: &mut Reader<'_>,
) -> Result<Vec<(u32, Vec<StructuralFieldId>)>, CodecError> {
    decode_counted(reader, |reader| {
        Ok((reader.u32()?, decode_ids(reader, "StructuralFieldId")?))
    })
}

fn encode_published_writes(
    writer: &mut Writer,
    writes: &PublishedWriteFrame,
) -> Result<(), CodecError> {
    match writes {
        None => {
            writer.boolean(false);
            Ok(())
        }
        Some(paths) => {
            writer.boolean(true);
            encode_write_frame_paths(writer, paths)
        }
    }
}

fn decode_published_writes(reader: &mut Reader<'_>) -> Result<PublishedWriteFrame, CodecError> {
    if !reader.boolean()? {
        return Ok(None);
    }
    Ok(Some(decode_write_frame_paths(reader)?))
}

fn encode_write_frame_dependency(
    writer: &mut Writer,
    dependency: &ClosedWriteFrameDependency,
) -> Result<(), CodecError> {
    let Some(term) = dependency else {
        writer.boolean(false);
        return Ok(());
    };
    writer.boolean(true);
    encode_write_frame_paths(writer, &term.concrete)?;
    writer.len("write frame projections", term.parameters.len())?;
    for projection in &term.parameters {
        match projection {
            WriteFrameBinderMapping::Invoked { binder } => {
                writer.u8(0);
                writer.u32(*binder);
            }
            WriteFrameBinderMapping::Formal {
                binder,
                callee_formal,
                target,
            } => {
                writer.u8(1);
                writer.u32(*binder);
                writer.u32(*callee_formal);
                match target {
                    WriteFrameTarget::Opaque => writer.u8(0),
                    WriteFrameTarget::Exact { formal, fields } => {
                        writer.u8(1);
                        writer.u32(*formal);
                        writer.ids("write frame target fields", fields)?;
                    }
                    WriteFrameTarget::Whole { formal, fields } => {
                        writer.u8(2);
                        writer.u32(*formal);
                        writer.ids("write frame target fields", fields)?;
                    }
                }
            }
        }
    }
    Ok(())
}

fn decode_write_frame_dependency(
    reader: &mut Reader<'_>,
) -> Result<ClosedWriteFrameDependency, CodecError> {
    if !reader.boolean()? {
        return Ok(None);
    }
    let concrete = decode_write_frame_paths(reader)?;
    let parameters = decode_counted(reader, |reader| match reader.u8()? {
        0 => Ok(WriteFrameBinderMapping::Invoked {
            binder: reader.u32()?,
        }),
        1 => {
            let binder = reader.u32()?;
            let callee_formal = reader.u32()?;
            let target = match reader.u8()? {
                0 => WriteFrameTarget::Opaque,
                1 => WriteFrameTarget::Exact {
                    formal: reader.u32()?,
                    fields: decode_ids(reader, "StructuralFieldId")?,
                },
                2 => WriteFrameTarget::Whole {
                    formal: reader.u32()?,
                    fields: decode_ids(reader, "StructuralFieldId")?,
                },
                tag => return Err(CodecError::InvalidTag("WriteFrameTarget", tag)),
            };
            Ok(WriteFrameBinderMapping::Formal {
                binder,
                callee_formal,
                target,
            })
        }
        tag => Err(CodecError::InvalidTag("WriteFrameBinderMapping", tag)),
    })?;
    Ok(Some(ContractDependency {
        concrete,
        parameters,
    }))
}

// Crashes are always encoded as a fixed two-element [trap, abort] pair right
// before termination and write_frame_dependency.
fn encode_operational(
    writer: &mut Writer,
    base: [u8; 32],
    suspension: &Dependency,
    blocking: &Dependency,
    crashes: &[Dependency; 2],
    termination: &Dependency,
    write_frame: &ClosedWriteFrameDependency,
) -> Result<(), CodecError> {
    writer.bytes(&base);
    encode_term(writer, suspension)?;
    encode_term(writer, blocking)?;
    encode_term(writer, &crashes[0])?;
    encode_term(writer, &crashes[1])?;
    encode_term(writer, termination)?;
    encode_write_frame_dependency(writer, write_frame)
}

fn decode_operational(reader: &mut Reader<'_>) -> Result<OperationalTerms, CodecError> {
    Ok((
        reader.array()?,
        decode_term(reader)?,
        decode_term(reader)?,
        [decode_term(reader)?, decode_term(reader)?],
        decode_term(reader)?,
        decode_write_frame_dependency(reader)?,
    ))
}

pub fn encode_boundary_operational_dependencies(
    writer: &mut Writer,
    dependencies: Option<&[Dependency; 5]>,
) -> Result<(), CodecError> {
    let Some(dependencies) = dependencies else {
        writer.boolean(false);
        return Ok(());
    };
    writer.boolean(true);
    for dependency in dependencies {
        encode_term(writer, dependency)?;
    }
    Ok(())
}

pub fn decode_boundary_operational_dependencies(
    reader: &mut Reader<'_>,
) -> Result<Option<Box<[Dependency; 5]>>, CodecError> {
    if !reader.boolean()? {
        return Ok(None);
    }
    Ok(Some(Box::new([
        decode_term(reader)?,
        decode_term(reader)?,
        decode_term(reader)?,
        decode_term(reader)?,
        decode_term(reader)?,
    ])))
}

pub fn encode_argument(writer: &mut Writer, argument: &ClosedReachArgument) {
    match argument {
        ClosedReachArgument::Type(identity) => {
            writer.u8(0);
            writer.u32(identity.0);
        }
        ClosedReachArgument::Const(identity) => {
            writer.u8(1);
            writer.u32(identity.0);
        }
        ClosedReachArgument::Proposition(identity) => {
            writer.u8(2);
            writer.u32(identity.0);
        }
        ClosedReachArgument::Machine {
            identity,
            contract_commitment,
        } => {
            writer.u8(3);
            writer.u32(identity.0);
            writer.bytes(contract_commitment);
        }
        ClosedReachArgument::Conformance { identity, value } => {
            writer.u8(4);
            writer.u32(identity.0);
            writer.u32(value.0);
        }
    }
}
pub fn decode_argument(reader: &mut Reader<'_>) -> Result<ClosedReachArgument, CodecError> {
    Ok(match reader.u8()? {
        0 => ClosedReachArgument::Type(TerminalIdentityIndex(reader.u32()?)),
        1 => ClosedReachArgument::Const(TerminalIdentityIndex(reader.u32()?)),
        2 => ClosedReachArgument::Proposition(TerminalIdentityIndex(reader.u32()?)),
        3 => ClosedReachArgument::Machine {
            identity: TerminalIdentityIndex(reader.u32()?),
            contract_commitment: reader.array()?,
        },
        4 => ClosedReachArgument::Conformance {
            identity: TerminalIdentityIndex(reader.u32()?),
            value: TerminalIdentityIndex(reader.u32()?),
        },
        tag => return Err(CodecError::InvalidTag("ClosedReachArgument", tag)),
    })
}

pub fn encode_service_ceiling(
    writer: &mut Writer,
    services: &[ServiceId],
) -> Result<(), CodecError> {
    writer.ids("published service ceiling", services)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_generic_contract_ends_after_its_write_frame_dependency() {
        let mut writer = Writer::default();
        let suspend = Dependency::parameter(3, true);
        let block: Dependency = true.into();
        let crashes = [Dependency::parameter(1, true), false.into()];
        let termination = Dependency::parameter(2, true);
        let write_frame: ClosedWriteFrameDependency = Some(ContractDependency {
            concrete: Vec::new(),
            parameters: vec![
                WriteFrameBinderMapping::Invoked { binder: 0 },
                WriteFrameBinderMapping::Formal {
                    binder: 0,
                    callee_formal: 0,
                    target: WriteFrameTarget::Exact {
                        formal: 0,
                        fields: Vec::new(),
                    },
                },
            ],
        });
        encode_operational(
            &mut writer,
            [7; 32],
            &suspend,
            &block,
            &crashes,
            &termination,
            &write_frame,
        )
        .unwrap();
        let mut expected = vec![7; 32];
        expected.extend_from_slice(&[
            0, 1, 0, 0, 0, 3, 0, 0, 0, // suspend: false, [3]
            1, 0, 0, 0, 0, // block: true, []
            0, 1, 0, 0, 0, 1, 0, 0, 0, // trap: false, [1]
            0, 0, 0, 0, 0, // abort: false, []
            0, 1, 0, 0, 0, 2, 0, 0, 0, // termination: false, [2]
            1, // write_frame: Some
            0, 0, 0, 0, // concrete: []
            2, 0, 0, 0, // parameters: 2 entries
            0, 0, 0, 0, 0, // Invoked { binder: 0 }
            1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
            0, // Formal(0, 0 -> Exact(0, []))
        ]);
        assert_eq!(writer.finish(), expected);
        let mut reader = Reader::new(&expected);
        assert_eq!(
            decode_operational(&mut reader).unwrap(),
            ([7; 32], suspend, block, crashes, termination, write_frame)
        );
        assert_eq!(reader.remaining(), 0);
    }
}
