//! Each group orders its sites by program coordinates. Repeated coordinates within a
//! group reject, including two routes of the same cause on one boundary call.
use super::super::schema;
use super::{Event, Site, Sites, Trap};
use psi_declaration_encoding::{crash_routes::Bucket, fields::Field, wire::Writer};
use semantic_vocabulary::{CrashCause, IntegerSign, IntegerType, ScalarType};
use terminal_psi::{
    BoundaryMachineResult, StructuralAccess, TerminalIdentityIndex, TerminalModule,
    TrappingIntegerPrimitive,
};

impl Sites<'_> {
    pub(super) fn encode(
        mut self,
        module: &TerminalModule,
        emit: &mut impl FnMut(&[u8]) -> Result<(), String>,
    ) -> Result<(), String> {
        group(
            emit,
            2,
            &mut self.crashes,
            |_| 0,
            |out, cause| {
                out.u8(cause_tag(*cause));
                Ok(())
            },
        )?;
        group(
            emit,
            4,
            &mut self.boundary_crashes,
            |(_, route)| cause_tag(route.cause),
            |out, (boundary, route)| {
                identity(module, out, boundary.id.get(), boundary.identity)?;
                Bucket::write(out, route).map_err(|error| error.to_string())
            },
        )?;
        group(
            emit,
            5,
            &mut self.traps,
            |_| 0,
            |out, trap| {
                out.u8(cause_tag(CrashCause::Trap));
                match trap {
                    Trap::Integer {
                        primitive,
                        result,
                        operand,
                    } => {
                        out.u8(match primitive {
                            TrappingIntegerPrimitive::Add => 1,
                            TrappingIntegerPrimitive::Subtract => 2,
                            TrappingIntegerPrimitive::Multiply => 3,
                            TrappingIntegerPrimitive::Divide => 4,
                            TrappingIntegerPrimitive::Remainder => 5,
                            TrappingIntegerPrimitive::ShiftLeft => 6,
                            TrappingIntegerPrimitive::ShiftRight => 7,
                            TrappingIntegerPrimitive::Convert => 8,
                        });
                        schema::integer(out, *result)?;
                        schema::integer(out, *operand)
                    }
                    Trap::NonFinite(format) => {
                        out.u8(9);
                        psi_declaration_encoding::structural_fields::encode_ieee_float_format(
                            out, *format,
                        );
                        Ok(())
                    }
                }
            },
        )?;
        group(
            emit,
            3,
            &mut self.events,
            |_| 0,
            |out, event| {
                match event {
                    Event::Boundary(boundary) => {
                        out.u8(1);
                        identity(module, out, boundary.id.get(), boundary.identity)?;
                        schema::arguments(
                            out,
                            &boundary.parameter_order,
                            boundary.scalar_parameters.iter().copied(),
                            &boundary.structural_parameters,
                        )?;
                        match &boundary.result {
                            BoundaryMachineResult::Unit => out.u8(1),
                            BoundaryMachineResult::Scalar(result) => {
                                out.u8(2);
                                schema::scalar(out, result.scalar_type)?;
                            }
                            BoundaryMachineResult::Structural(result) => {
                                out.u8(3);
                                schema::structural(
                                    out,
                                    result.structural_type,
                                    result.multiplicity,
                                    StructuralAccess::Owned,
                                    &result.qualifications,
                                    &result.projected_qualifications,
                                )?;
                            }
                        }
                    }
                    Event::PortWrite(service) => {
                        out.u8(2);
                        identity(module, out, service.id.get(), service.identity)?;
                        schema::arguments(
                            out,
                            &[terminal_psi::BoundaryParameterKind::Scalar; 2],
                            [16, 8].into_iter().map(|width| {
                                ScalarType::Integer(
                                    IntegerType::new(IntegerSign::Unsigned, width).unwrap(),
                                )
                            }),
                            &[],
                        )?;
                        out.u8(1);
                    }
                }
                Ok(())
            },
        )?;
        group(
            emit,
            6,
            &mut self.exits,
            |_| 0,
            |out, boundary| {
                identity(module, out, boundary.id.get(), boundary.identity)?;
                out.u8(1); // ProcessExit
                schema::arguments(
                    out,
                    &boundary.parameter_order,
                    boundary.scalar_parameters.iter().copied(),
                    &boundary.structural_parameters,
                )
            },
        )
    }
}

fn group<T>(
    emit: &mut impl FnMut(&[u8]) -> Result<(), String>,
    tag: u8,
    sites: &mut [Site<T>],
    suffix: impl Fn(&T) -> u8,
    mut payload: impl FnMut(&mut Writer, &T) -> Result<(), String>,
) -> Result<(), String> {
    let key = |s: &Site<T>| (s.machine, s.block, s.position, suffix(&s.value));
    sites.sort_unstable_by_key(key);
    let row_count = u32::try_from(sites.len()).map_err(|_| "observation group exceeds u32")?;
    emit(&row_count.to_le_bytes())?;
    let mut previous = None;
    for site in sites {
        let coord = key(site);
        if Some(coord) == previous {
            return Err(format!("duplicate observation in group {tag} at {coord:?}"));
        }
        previous = Some(coord);
        let mut row = Writer::default();
        row.u8(tag);
        row.id(site.machine);
        row.id(site.block);
        row.u64(site.position);
        payload(&mut row, &site.value)?;
        emit(&row.finish())?;
    }
    Ok(())
}

fn identity(
    module: &TerminalModule,
    out: &mut Writer,
    id: u64,
    index: TerminalIdentityIndex,
) -> Result<(), String> {
    let text = module
        .identities
        .text(index)
        .filter(|text| !text.is_empty())
        .ok_or("missing public observation identity")?;
    out.u64(id);
    out.string("public observation identity", text)
        .map_err(|err| err.to_string())
}

fn cause_tag(cause: CrashCause) -> u8 {
    match cause {
        CrashCause::Trap => 1,
        CrashCause::Abort => 2,
    }
}
