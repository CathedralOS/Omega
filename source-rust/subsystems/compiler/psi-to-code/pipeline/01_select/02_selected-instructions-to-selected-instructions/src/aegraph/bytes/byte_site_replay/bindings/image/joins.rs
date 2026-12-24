// Support for `bindings::image`: binds the two selected incoming copies of a
// joined index parameter (fallback constant vs. widened byte) to its Psi block.
use super::{Input, IntegerValue, OperationKind, TerminalMachine, ValueId, definition};

pub(super) struct Join {
    comparison: [ValueId; 3], // `[width, base, condition]` guarding the byte arm
    constant: ValueId,        // Fallback signed constant ValueId in Psi
    fallback: u32,            // Expected fallback literal value
    byte: ValueId,            // Pre-widened byte-read ValueId
    widened: ValueId,         // Widened byte ValueId arriving on the other edge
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
                if row.kind.as_ref() == "CopyI64" {
                    assert_eq!(row.reads.len(), 1);
                    argument = row.reads[0];
                    if let Some(source) = values.next_back() {
                        assert!(values.next().is_none());
                        let read_position = self.registers[argument].producer.unwrap();
                        assert!(read_position < position);
                        let input = &self.rows[read_position];
                        assert_eq!(input.kind.as_ref(), "Load8Indexed");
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
                        self.rows[position - 1].kind.as_ref(),
                        "ConditionalBranchU64GreaterOrEqual"
                    );
                    let compare = &self.rows[position - 2];
                    assert_eq!(
                        compare.kind.as_ref(),
                        "CompareI64",
                        "joined index requires explicit CompareI64 evidence"
                    );
                    let values_of = |position: usize| {
                        self.rows[position]
                            .operations
                            .split_terminator(',')
                            .filter_map(|tag| tag.strip_prefix('v'))
                            .map(|value| ValueId::new(value.parse().unwrap()).unwrap())
                            .collect::<Vec<_>>()
                    };
                    let comparison: [ValueId; 3] = values_of(position - 2)
                        .try_into()
                        .expect("expected two operands and condition");
                    assert_eq!(values_of(position - 1), [comparison[2]]);
                    assert_eq!(compare.reads.len(), 2);
                    for (&register, value) in
                        compare.reads.iter().zip([comparison[1], comparison[0]])
                    {
                        let input = &self.registers[register];
                        assert_eq!(input.definitions, 1);
                        let copy = &self.rows[input.producer.unwrap()];
                        assert_eq!(copy.kind.as_ref(), "CopyI64");
                        assert_eq!(values_of(input.producer.unwrap()), [value]);
                    }
                    let immediate = row
                        .kind
                        .strip_prefix("MaterializeI64{value:Signed(")
                        .unwrap()
                        .strip_suffix(")}")
                        .unwrap()
                        .parse()
                        .unwrap();
                    assert!(row.reads.is_empty() && values.next().is_none());
                    assert!(constant.replace((result, immediate, comparison)).is_none());
                    break;
                }
            }
        }
        let (constant, fallback, comparison) = constant.expect("missing index fallback");
        let (byte, widened) = byte.expect("missing incoming byte");
        Join {
            comparison,
            constant,
            fallback,
            byte,
            widened,
        }
    }
}

impl Join {
    pub(super) fn check(
        &self,
        machine: &TerminalMachine,
        parameter: ValueId,
        left: ValueId,
    ) -> (u32, u8) {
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
        let [width, _, base] = machine.parameters.as_slice() else {
            panic!("expected three scalar inputs")
        };
        for formal in &machine.parameters {
            let semantic_vocabulary::ScalarType::Integer(kind) = formal.scalar_type else {
                panic!("noninteger address")
            };
            assert_eq!(kind.sign(), semantic_vocabulary::IntegerSign::Unsigned);
            assert_eq!(kind.bits(), Some(64));
        }
        let [expected_width, expected_base, condition] = self.comparison;
        assert_eq!([expected_width, expected_base], [width.id, base.id]);
        assert!(
            matches!(definition(machine,condition),Some(OperationKind::IntegerLessOrEqual{left,right}) if *left==width.id && *right==base.id)
        );
        let Some(OperationKind::IntegerWiden { operand }) = definition(machine, left) else {
            panic!("expected widened left byte")
        };
        let read = |value| {
            let Some(OperationKind::ByteSequenceRead {
                source,
                index,
                length,
                ..
            }) = definition(machine, value)
            else {
                panic!("expected descriptor read")
            };
            assert_eq!(source.place, machine.structural_parameters[0].place);
            assert!(source.path.is_empty());
            assert!(
                matches!(definition(machine,*length),Some(OperationKind::ByteSequenceLength{source:descriptor}) if descriptor==source)
            );
            *index
        };
        let row = read(*operand);
        let lane = row_lane(machine, row);
        let index = read(self.byte);
        let difference = |value| matches!(definition(machine,value),Some(OperationKind::ExactIntegerSubtract{left,right,..}) if *left==row && *right==width.id);
        if lane == 0 {
            assert!(difference(index));
        } else {
            let (target, position) = machine
                .blocks
                .iter()
                .find_map(|block| {
                    Some((
                        block.id,
                        block
                            .parameters
                            .iter()
                            .position(|value| value.id == index)?,
                    ))
                })
                .unwrap();
            let incoming: Vec<_> = machine
                .blocks
                .iter()
                .flat_map(|block| block.terminator.scalar_arguments_to(target))
                .map(|edge| edge[position])
                .collect();
            assert_eq!(incoming.len(), 2);
            assert!(incoming.iter().any(|&value| difference(value)));
            assert!(incoming.iter().any(|&value| matches!(
                definition(machine, value),
                Some(OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(0)
                })
            )));
        }
        (self.fallback, lane)
    }
}

pub(super) fn row_lane(machine: &TerminalMachine, row: ValueId) -> u8 {
    let [_, stride, base] = machine.parameters.as_slice() else {
        panic!("expected row inputs")
    };
    let mut current = row;
    let mut lane = 0;
    while current != base.id {
        let Some(OperationKind::ExactIntegerAdd { left, right, .. }) = definition(machine, current)
        else {
            panic!("unexpected row index")
        };
        assert_eq!(*right, stride.id);
        current = *left;
        lane += 1;
        assert!(lane <= 2);
    }
    lane
}
