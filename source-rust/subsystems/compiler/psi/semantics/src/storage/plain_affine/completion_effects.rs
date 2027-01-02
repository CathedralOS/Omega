// Derive the same observable writes for linear consumption and installation.
// A constant location suffices to exclude an alias. Matching a command also
// requires an exact value. Never infer a value from its declaration alone.
use super::BodyView;
use semantic_vocabulary::{IntegerValue, Proposition, ScalarTerm, ValueId};
use terminal_psi::{OperationKind, RegisterAccessEvent as Event, TerminalMachine};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Location {
    Port(u16),
    Msr(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Write(pub Location, pub u64);

fn literal<T: TryFrom<u128>>(term: &ScalarTerm) -> Result<T, &'static str> {
    if let ScalarTerm::Integer {
        value: IntegerValue::Unsigned(value),
        ..
    } = term
    {
        return T::try_from(*value).map_err(|_| "completion operand exceeds its width");
    }
    Err("unresolved operand in completion policy")
}

pub fn required(body: &TerminalMachine) -> Result<Vec<Write>, &'static str> {
    let mut result = Vec::new();
    for clause in &body.ensures {
        if let Proposition::PortWritten { port, byte } = &clause.proposition {
            result.push(Write(
                Location::Port(literal(port)?),
                literal::<u8>(byte)?.into(),
            ));
        } else if let Proposition::ModelSpecificWritten { index, value } = &clause.proposition {
            result.push(Write(Location::Msr(literal(index)?), literal(value)?));
        }
    }
    Ok(result)
}

fn constant<T: TryFrom<u128>>(body: BodyView<'_>, operand: ValueId) -> Result<T, &'static str> {
    for block in 0..body.block_count() {
        for index in 0..body.block_op_count(block) {
            if !body
                .op_scalar_result_at(block, index)
                .is_some_and(|result| result.id == operand)
            {
                continue;
            }
            let op = body
                .op_ref_at(block, index)
                .map_err(|_| "invalid completion operand")?;
            if let OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(value),
            } = &op.kind
            {
                return T::try_from(*value).map_err(|_| "completion operand exceeds its width");
            }
            return Err("nonconstant register operand on completion path");
        }
    }
    Err("unresolved register operand on completion path")
}

// None observes every write in the consuming assembly body. At an installed
// entry, ignore only operations proved disjoint from the protected locations.
pub fn observed(
    body: &TerminalMachine,
    kind: &OperationKind,
    locations: Option<&[Location]>,
) -> Result<Option<Write>, &'static str> {
    observed_in(BodyView::Blocks(&body.blocks), kind, locations)
}

pub(super) fn observed_in(
    body: BodyView<'_>,
    kind: &OperationKind,
    locations: Option<&[Location]>,
) -> Result<Option<Write>, &'static str> {
    // A consuming body must account for every command. The installed
    // entry supplies the exact locations that its controller protects.
    let relevant = |location| {
        locations.is_none() || locations.is_some_and(|protected| protected.contains(&location))
    };
    if let OperationKind::PortWrite { port, value, .. } = kind {
        let address = Location::Port(*port);
        return Ok(relevant(address).then_some(Write(address, (*value).into())));
    }
    let OperationKind::RegisterAccess { event, .. } = kind else {
        return Ok(None);
    };
    let (ports, msrs) = match locations {
        Some(protected) => (
            protected
                .iter()
                .any(|location| matches!(location, Location::Port(_))),
            protected
                .iter()
                .any(|location| matches!(location, Location::Msr(_))),
        ),
        None => (true, true),
    };
    match event {
        Event::PortWrite { port, value } if ports => {
            let address = Location::Port(constant(body, *port)?);
            if relevant(address) {
                return Ok(Some(Write(address, constant::<u8>(body, *value)?.into())));
            }
        }
        Event::PortWrite16 { port, .. } | Event::PortWrite32 { port, .. } if ports => {
            let address: u16 = constant(body, *port)?;
            let width = if matches!(event, Event::PortWrite16 { .. }) {
                2
            } else {
                4
            };
            for offset in 0..width {
                if relevant(Location::Port(
                    address.checked_add(offset).ok_or("port write overflow")?,
                )) {
                    return Err("overlapping wide port write during completion");
                }
            }
        }
        Event::ModelSpecificWrite { index, value } if msrs => {
            let address = Location::Msr(constant(body, *index)?);
            if relevant(address) {
                return Ok(Some(Write(address, constant(body, *value)?)));
            }
        }
        Event::ModelSpecificEntryWrite { index, .. } if msrs => {
            if relevant(Location::Msr(constant(body, *index)?)) {
                return Err("symbolic write aliases a completion register");
            }
        }
        // The guards above exclude writes to an unrelated address space.
        Event::PortWrite { .. }
        | Event::PortWrite16 { .. }
        | Event::PortWrite32 { .. }
        | Event::ModelSpecificWrite { .. }
        | Event::ModelSpecificEntryWrite { .. } => {}
        Event::CpuPause
        | Event::CpuNop
        | Event::Aarch64ReadDit
        | Event::Aarch64EnableDit
        | Event::Aarch64RestoreDit { .. }
        | Event::Aarch64SpeculationBarrier
        | Event::PrefetchRead { .. }
        | Event::ProcessorHalt
        | Event::SwapGsBase
        | Event::SoftwareInterrupt { .. }
        | Event::MemoryFence { .. }
        | Event::InterruptControl { .. }
        | Event::Read { .. }
        | Event::Write { .. }
        | Event::PortRead { .. }
        | Event::PortRead16 { .. }
        | Event::PortRead32 { .. }
        | Event::ModelSpecificRead { .. }
        | Event::CpuFeatureProbe(_)
        | Event::TimeStampCounterRead => {}
    }
    Ok(None)
}
