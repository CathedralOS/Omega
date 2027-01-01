// Work and nested fatal handlers may run throughout an installed scope.
// Neither owns an arrival's completion. A software INT also cannot enter a
// command-bearing gate without a checked discriminator for its origin.
use bound_installations::BoundAcknowledgementInterruptEntry;
use semantic_vocabulary::{IntegerValue, Proposition, ScalarTerm, ValueId};
use terminal_psi::{OperationKind, RegisterAccessEvent as Event, TerminalModule};
use terminal_semantics::plain_affine::completion_effects::{Location, observed, required};
use terminal_semantics::synchronous_calls::SynchronousCallClosure;

pub(super) struct Protected {
    locations: Vec<Location>,
    command_gates: Vec<u32>,
}

impl Protected {
    pub(super) fn from_entries(
        module: &TerminalModule,
        entries: &[BoundAcknowledgementInterruptEntry],
    ) -> Result<Self, String> {
        let mut locations = Vec::new();
        let mut command_gates = Vec::new();
        for entry in entries {
            let body = module
                .machine(entry.machine())
                .ok_or("missing installed gate body")?;
            let commands = required(body)?;
            if !commands.is_empty() {
                command_gates.push(entry.gate_byte_offset());
                locations.extend(commands.into_iter().map(|command| command.0));
            }
        }
        locations.sort_unstable();
        locations.dedup();
        Ok(Self {
            locations,
            command_gates,
        })
    }

    pub(super) fn exclude_interference(
        &self,
        closure: &SynchronousCallClosure<'_>,
    ) -> Result<(), String> {
        if self.locations.is_empty() {
            return Ok(());
        }
        for body in &closure.machines {
            for operation in body.operations() {
                if let OperationKind::RegisterAccess { event, .. } = &operation.kind {
                    if let Event::SoftwareInterrupt { vector } = event
                        && self.command_gates.contains(&(u32::from(*vector) * 16))
                    {
                        return Err(format!(
                            "software INT {vector} cannot supply a device arrival"
                        ));
                    }
                    if disjoint_by_contract(body, event, &self.locations) {
                        continue;
                    }
                }
                match observed(body, &operation.kind, Some(&self.locations)) {
                    Ok(None) => {}
                    Ok(Some(write)) => {
                        return Err(format!(
                            "unowned completion write {write:?} in {:?}",
                            body.id
                        ));
                    }
                    Err(reason) => {
                        return Err(format!(
                            "cannot exclude controller interference in {:?} at {:?}: {reason}",
                            body.id, operation.id
                        ));
                    }
                }
            }
        }
        Ok(())
    }
}

// Only unconditional inequalities over this exact input are usable. The
// ordinary call checker proves these at each call of the assembly routine.
fn port_bounds(clauses: &[Proposition], port: ValueId) -> (u32, u32) {
    let mut low = 0;
    let mut high = u32::from(u16::MAX);
    let mut pending = vec![clauses];
    while let Some(group) = pending.pop() {
        for clause in group {
            if let Proposition::Conjunction(parts) = clause {
                pending.push(parts);
                continue;
            }
            let (Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right)) =
                clause
            else {
                continue;
            };
            let strict = u32::from(matches!(clause, Proposition::LessThan(..)));
            let bound = |term: &ScalarTerm, value: &ScalarTerm| {
                if let ScalarTerm::Value { id, .. } = value
                    && *id == port
                    && let ScalarTerm::Integer {
                        value: IntegerValue::Unsigned(n),
                        ..
                    } = term
                {
                    u16::try_from(*n).ok().map(u32::from)
                } else {
                    None
                }
            };
            if let Some(lower) = bound(left, right) {
                low = low.max(lower + strict);
            }
            if let Some(upper) = bound(right, left) {
                high = high.min(upper.saturating_sub(strict));
            }
        }
    }
    (low, high)
}

fn disjoint_by_contract(
    body: &terminal_psi::MachineContract,
    event: &Event,
    locations: &[Location],
) -> bool {
    let (port, width) = match event {
        Event::PortWrite { port, .. } => (*port, 1),
        Event::PortWrite16 { port, .. } => (*port, 2),
        Event::PortWrite32 { port, .. } => (*port, 4),
        _ => return false,
    };
    if !body.parameters.iter().any(|formal| formal.id == port) {
        return false;
    }
    let (low, high) = port_bounds(&body.requires, port);
    let last = high + width - 1;
    low <= high
        && last <= u32::from(u16::MAX)
        && locations.iter().all(|address| match address {
            Location::Msr(_) => true,
            Location::Port(n) => !(low..=last).contains(&u32::from(*n)),
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::ContractId;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    use terminal_psi::{MachineContract, ValueDeclaration};

    #[test]
    fn port_exclusion_needs_the_exact_operand_and_the_whole_write_width() {
        let port = ValueId::new(1).unwrap();
        let other = ValueId::new(2).unwrap();
        let ty = IntegerType::new(IntegerSign::Unsigned, 16u8.into()).unwrap();
        let formal = |id| ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(ty),
        };
        let literal = |n| ScalarTerm::Integer {
            scalar_type: ty,
            value: IntegerValue::Unsigned(n),
        };
        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.parameters.push(ValueDeclaration {
            secrecy: Default::default(),
            id: port,
            qualifications: semantic_vocabulary::ScalarQualificationSetId::new(0),
            scalar_type: ScalarType::Integer(ty),
        });
        contract.requires = vec![Proposition::Conjunction(vec![
            Proposition::LessThan(literal(10), formal(port)),
            Proposition::LessOrEqual(formal(port), literal(37)),
        ])];
        let sites = [Location::Port(10), Location::Port(40)];
        assert!(disjoint_by_contract(
            &contract,
            &Event::PortWrite16 { port, value: other },
            &sites
        ));
        assert!(!disjoint_by_contract(
            &contract,
            &Event::PortWrite32 { port, value: other },
            &sites
        ));
        assert_eq!(port_bounds(&contract.requires, other), (0, 65535));
        contract.requires.clear();
        assert!(!disjoint_by_contract(
            &contract,
            &Event::PortWrite { port, value: other },
            &sites
        ));
    }
}
