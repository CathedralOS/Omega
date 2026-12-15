//! Bind the two selected incoming copies to the exact Psi parameter.
use super::{Input, IntegerValue, OperationKind, TerminalMachine, ValueId, definition};

pub(super) struct Join {
    constant: ValueId,
    fallback: u32,
    byte: ValueId,
    widened: ValueId,
}

impl Input {
    pub(super) fn index_join(&self, parameter: usize) -> Join {
        assert!(
            !self.edge_copies.is_empty(),
            "signed index join requires edges1 evidence"
        );
        let target = &self.registers[parameter];
        // One declaration and exactly two incoming assignments.
        assert_eq!(target.definitions, 1 + target.edge_writes);
        assert_eq!(target.edge_writes, 2);
        let mut constant = None;
        let mut byte = None;
        for &(mut argument, destination) in self.edge_copies.iter().flatten().flatten() {
            if destination != parameter {
                continue;
            }
            let mut previous = self.rows.len();
            let mut widened = None;
            loop {
                let register = &self.registers[argument];
                assert_eq!(register.definitions, 1);
                let position = register.producer.unwrap();
                assert!(position < previous);
                previous = position;
                let row = &self.rows[position];
                assert_eq!(row.writes, [argument]);
                let mut values = row
                    .operations
                    .split_terminator(',')
                    .filter_map(|part| part.strip_prefix('v'))
                    .map(|number| ValueId::new(number.parse().unwrap()).unwrap());
                let result = values.next_back().unwrap();
                assert_eq!(*widened.get_or_insert(result), result);
                if row.kind == "CopyI64" {
                    assert_eq!(row.reads.len(), 1);
                    argument = row.reads[0];
                    if let Some(source) = values.next_back() {
                        assert!(values.next().is_none());
                        let read_position = self.registers[argument].producer.unwrap();
                        assert!(read_position < position);
                        let input = &self.rows[read_position];
                        assert_eq!(input.kind, "Load8Indexed");
                        assert_eq!(input.reads.len(), 2);
                        assert_eq!(input.writes, [argument]);
                        assert_eq!(self.registers[argument].definitions, 1);
                        assert!(
                            input
                                .operations
                                .split_terminator(',')
                                .any(|tag| tag == format!("v{}", source.get()))
                        );
                        assert!(byte.replace((source, result)).is_none());
                        break;
                    }
                } else {
                    assert_eq!(
                        self.rows[position - 1].kind,
                        "ConditionalBranchU64GreaterOrEqual"
                    );
                    let immediate = row
                        .kind
                        .strip_prefix("MaterializeI64{value:Signed(")
                        .unwrap()
                        .strip_suffix(")}")
                        .unwrap()
                        .parse()
                        .unwrap();
                    assert!(row.reads.is_empty() && values.next().is_none());
                    assert!(constant.replace((result, immediate)).is_none());
                    break;
                }
            }
        }
        let (constant, fallback) = constant.expect("missing index fallback");
        let (byte, widened) = byte.expect("missing incoming byte");
        Join {
            constant,
            fallback,
            byte,
            widened,
        }
    }
}

impl Join {
    pub(super) fn check(&self, machine: &TerminalMachine, parameter: ValueId) -> u32 {
        let (block, slot) = machine
            .blocks
            .iter()
            .find_map(|block| {
                Some((
                    block,
                    block
                        .parameters
                        .iter()
                        .position(|row| row.id == parameter)?,
                ))
            })
            .unwrap();
        assert_ne!(block.id, machine.entry);
        let mut incoming = machine
            .blocks
            .iter()
            .flat_map(|prior| prior.terminator.scalar_arguments_to(block.id))
            .map(|edge| edge[slot]);
        let pair = [incoming.next().unwrap(), incoming.next().unwrap()];
        assert!(
            incoming.next().is_none()
                && pair.contains(&self.constant)
                && pair.contains(&self.widened)
        );
        let Some(OperationKind::IntegerConstant {
            value: IntegerValue::Signed(value),
        }) = definition(machine, self.constant)
        else {
            panic!("invalid parameter fallback")
        };
        assert_eq!(i128::from(self.fallback), *value);
        let Some(OperationKind::IntegerWiden { operand }) = definition(machine, self.widened)
        else {
            panic!(
                "expected widened byte {:?}",
                definition(machine, self.widened)
            )
        };
        assert_eq!(*operand, self.byte);
        assert!(
            matches!(
                definition(machine, self.byte),
                Some(OperationKind::ByteSequenceRead { .. })
            ),
            "expected incoming byte {:?}",
            definition(machine, self.byte)
        );
        self.fallback
    }
}
