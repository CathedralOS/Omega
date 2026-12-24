// Support for `bindings`: extracts quoted byte-sequence and fixed-width
// unsigned scalar array literals from selected `ImageAddress` sites and Psi.
use super::super::image::{Calculation, Consumer, Inputs, Literal};
use super::super::retained::{definition, equivalent, whole_place};
use super::Input;
use semantic_vocabulary::{IntegerSign, IntegerValue, MachineId, OperationId, ScalarType, ValueId};
use terminal_psi::{OperationKind, StructuralTypeShape, TerminalMachine, TerminalModule};

pub(in crate::aegraph::byte_site_replay) struct Quote {
    index: Option<Index>, // Present for 4-byte biased and 8-byte masked indexed loads
    consumer: Consumer,
    follows: bool, // True when this `ImageAddress` immediately follows another
    machine: MachineId,
    operation: OperationId,
    place: u64,
}
#[path = "image/joins.rs"]
mod joins;
#[path = "image/masked.rs"]
mod masked;
struct Index {
    difference: Option<([ValueId; 2], Option<joins::Join>)>, // `[left, right]` operands and optional join
    values: [ValueId; 3],                                    // `[source, constant, result]` in Psi
    mask: Option<masked::Mask>, // Present for 8-byte masked word-array indices
}

impl Input {
    fn index(&self, declarations: &str, register: usize, width: usize) -> Index {
        let producer = |number: usize| {
            let value = &self.registers[number];
            assert_eq!(value.definitions, 1);
            let row = &self.rows[value.producer.unwrap()];
            assert_eq!(row.writes, [number]);
            assert_eq!(row.reads.len(), 1);
            row
        };
        let row = producer(register);
        let (arithmetic, mask) = if width == 4 {
            assert_eq!(row.kind.as_ref(), "SignExtendI32");
            (producer(row.reads[0]), None)
        } else {
            assert_eq!(width, 8);
            let bits = row
                .kind
                .strip_prefix("BitwiseAndI64Mask{width:")
                .unwrap()
                .strip_suffix('}')
                .unwrap()
                .parse::<u8>()
                .unwrap();
            assert!((1..=7).contains(&bits));
            let source = &self.registers[row.reads[0]];
            assert_eq!(source.definitions, 1);
            let load = &self.rows[source.producer.unwrap()];
            assert_eq!(load.reads.len(), 2);
            assert_eq!(load.writes, row.reads);
            let offset = load
                .kind
                .strip_prefix("LoadIndexed{byte_offset:")
                .unwrap()
                .strip_suffix(",byte_size:8,scale:8,signed:false}")
                .unwrap()
                .parse()
                .unwrap();
            (
                row,
                Some(self.mask_operands(
                    declarations,
                    source.producer.unwrap(),
                    register,
                    bits,
                    offset,
                )),
            )
        };
        let mut references = arithmetic
            .operations
            .split_terminator(',')
            .skip_while(|field| field.bytes().all(|byte| byte.is_ascii_digit()));
        let values: [ValueId; 3] = std::array::from_fn(|_| {
            ValueId::new(
                references
                    .next()
                    .unwrap()
                    .strip_prefix('v')
                    .unwrap()
                    .parse()
                    .unwrap(),
            )
            .unwrap()
        });
        assert!(references.next().is_none());
        let input = &self.registers[arithmetic.reads[0]];
        assert_eq!(input.definitions, 1);
        let source = &self.rows[input.producer.unwrap()];
        let tag = format!("v{}", values[0].get());
        assert!(
            source
                .operations
                .split_terminator(',')
                .any(|field| field == tag),
            "unbound array index input"
        );
        let difference = if mask.is_none() {
            assert_eq!(source.reads.len(), 2);
            assert_ne!(source.reads[0], source.reads[1]);
            let left = &self.registers[source.reads[0]];
            assert_eq!(left.definitions, 1);
            let read = &self.rows[left.producer.unwrap()];
            assert_eq!(read.kind.as_ref(), "Load8Indexed");
            assert_eq!(read.reads.len(), 2);
            let mut operands = source
                .operations
                .split_terminator(',')
                .filter_map(|part| part.strip_prefix('v'));
            let ids = std::array::from_fn(|_| {
                ValueId::new(operands.next().unwrap().parse().unwrap()).unwrap()
            });
            assert_eq!(
                operands.next().unwrap().parse::<u64>().unwrap(),
                values[0].get()
            );
            assert!(operands.next().is_none());
            let right = &self.registers[source.reads[1]];
            let parameter = right
                .producer
                .is_none()
                .then(|| self.index_join(source.reads[1]));
            if let Some(position) = right.producer {
                assert_eq!(right.definitions, 1);
                assert_eq!(self.rows[position].kind.as_ref(), "Load8Indexed");
                assert_eq!(self.rows[position].reads.len(), 2);
            }
            Some((ids, parameter))
        } else {
            None
        };
        Index {
            values,
            mask,
            difference,
        }
    }
}

// Establish the three rows, limit and current cursor at the Psi header.
// Back edges may forward these through intermediate block parameters.
fn loop_inputs(machine: &TerminalMachine) -> [ValueId; 5] {
    let entry = machine.block(&machine.entry).unwrap();
    let mut targets = entry.terminator.successor_target_iter();
    let header = machine.block(&targets.next().unwrap()).unwrap();
    assert!(targets.next().is_none() && header.id != entry.id);
    let initial = entry
        .terminator
        .scalar_arguments_to(header.id)
        .next()
        .unwrap();
    let inputs: [ValueId; 5] = std::array::from_fn(|slot| {
        assert_eq!(initial[slot], machine.parameters[slot].id);
        assert_eq!(
            header.parameters[slot].scalar_type,
            machine.parameters[slot].scalar_type
        );
        header.parameters[slot].id
    });
    let kind = format!("{:?}", machine.parameters[4].scalar_type).replace(' ', "");
    let next: Vec<_> = header
        .operations
        .iter()
        .filter_map(|operation| {
            let value = operation.result.as_scalar()?;
            let OperationKind::ExactIntegerAdd { left, right, .. } = &operation.kind else {
                return None;
            };
            (*left == inputs[4]
                && matches!(
                    definition(machine, *right),
                    Some(OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(1)
                    })
                ))
            .then_some(value.id)
        })
        .collect();
    let terminal_psi::Terminator::Conditional { condition, .. } = &header.terminator else {
        panic!("missing loop condition")
    };
    let guard = definition(machine, *condition);
    assert!(
        matches!(guard, Some(OperationKind::IntegerLessOrEqual { left, right }) if *left == inputs[3] && next.contains(right))
            || matches!(guard, Some(OperationKind::IntegerLessThan { left, right }) if *right == inputs[3] && next.contains(left)),
        "wrong Psi loop comparison {guard:?}"
    );
    let mut returns = 0;
    for edge in machine
        .blocks
        .iter()
        .filter(|block| block.id != entry.id)
        .flat_map(|block| block.terminator.scalar_arguments_to(header.id))
    {
        for slot in 0..4 {
            assert!(
                equivalent(machine, edge[slot], inputs[slot], &kind),
                "changed loop input {slot}"
            );
        }
        assert!(
            next.iter()
                .any(|&increment| equivalent(machine, edge[4], increment, &kind)),
            "wrong loop advance"
        );
        returns += 1;
    }
    assert!(returns > 0);
    inputs
}

fn loop_terms(
    machine: &TerminalMachine,
    inputs: &[ValueId; 5],
    value: ValueId,
    depth: u8,
) -> (u8, u8) {
    assert!(depth < 16, "cyclic loop expression");
    if let Some(slot) = inputs.iter().position(|input| *input == value) {
        return (1 << slot, 0);
    }
    if let Some(OperationKind::ExactIntegerAdd { left, right, .. }) = definition(machine, value) {
        let (first, offset) = loop_terms(machine, inputs, *left, depth + 1);
        let (second, increment) = loop_terms(machine, inputs, *right, depth + 1);
        assert_eq!(first & second, 0);
        return (first | second, offset.checked_add(increment).unwrap());
    }
    if matches!(
        definition(machine, value),
        Some(OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(1)
        })
    ) {
        return (0, 1);
    }
    let (block, slot) = machine
        .blocks
        .iter()
        .find_map(|block| {
            Some((
                block.id,
                block
                    .parameters
                    .iter()
                    .position(|parameter| parameter.id == value)?,
            ))
        })
        .expect("unsupported direct index");
    let mut incoming = machine
        .blocks
        .iter()
        .flat_map(|parent| parent.terminator.scalar_arguments_to(block))
        .map(|edge| edge[slot]);
    let source = incoming.next().unwrap();
    assert!(
        incoming.all(|value| value == source),
        "ambiguous loop expression"
    );
    loop_terms(machine, inputs, source, depth + 1)
}

fn direct_inputs(
    module: &TerminalModule,
    machine: &TerminalMachine,
    left: ValueId,
    right: ValueId,
) -> Inputs {
    let read = |value| {
        let Some(OperationKind::IntegerWiden { operand }) = definition(machine, value) else {
            panic!("expected widened input")
        };
        let Some(OperationKind::ByteSequenceRead {
            source,
            index,
            length,
            ..
        }) = definition(machine, *operand)
        else {
            panic!("expected byte input")
        };
        assert!(source.path.is_empty());
        assert_eq!(
            whole_place(module, machine, source.place),
            machine.structural_parameters[0].place
        );
        assert!(
            matches!(definition(machine, *length), Some(OperationKind::ByteSequenceLength { source: descriptor }) if descriptor == source)
        );
        *index
    };
    let first = read(left);
    let second = read(right);
    let scalars = machine.parameters.len();
    assert!(matches!(scalars, 3 | 5 | 8));
    for parameter in machine.parameters.iter().take(5) {
        let ScalarType::Integer(kind) = parameter.scalar_type else {
            panic!("expected scalar index")
        };
        assert_eq!(kind.sign(), IntegerSign::Unsigned);
        assert_eq!(kind.bits(), Some(64));
    }
    if scalars == 3 {
        let Some(OperationKind::ExactIntegerAdd { left, right, .. }) = definition(machine, first)
        else {
            panic!("expected adjacent row")
        };
        assert_eq!((*left, *right), (second, machine.parameters[0].id));
        Inputs::Row {
            lane: joins::row_lane(machine, second),
        }
    } else {
        let inputs = loop_inputs(machine);
        let (terms, offset) = loop_terms(machine, &inputs, second, 0);
        assert_eq!(offset, 0);
        assert_eq!(terms & (1 << 4), 1 << 4, "missing loop cursor");
        assert_eq!(loop_terms(machine, &inputs, first, 0), (terms, 1));
        Inputs::Loop {
            scalars: scalars as u8,
            terms,
        }
    }
}

impl Index {
    fn calculation(&self, module: &TerminalModule, machine: &TerminalMachine) -> Calculation {
        let [source, constant, result] = self.values;
        let operation = definition(machine, result).unwrap();
        let (left, right) = if self.mask.is_some() {
            let OperationKind::IntegerBitwiseAnd { left, right } = *operation else {
                panic!("expected index mask")
            };
            (left, right)
        } else {
            let (OperationKind::ExactIntegerAdd { left, right, .. }
            | OperationKind::WrappingIntegerAdd { left, right }) = *operation
            else {
                panic!("expected index bias")
            };
            (left, right)
        };
        assert_eq!(right, constant);
        let ty = machine
            .scalar_values()
            .find(|value| value.id == result)
            .unwrap()
            .scalar_type;
        assert!(
            equivalent(machine, left, source, &format!("{ty:?}").replace(' ', "")),
            "unrelated array index {left:?} {source:?} {result:?}"
        );
        let Some(OperationKind::IntegerConstant { value }) = definition(machine, constant) else {
            panic!("nonconstant index operand")
        };
        let immediate = match *value {
            IntegerValue::Signed(number) => i64::try_from(number).unwrap(),
            IntegerValue::Unsigned(number) => i64::try_from(number).unwrap(),
        };
        if let Some(mask) = &self.mask {
            let bits = mask.bits;
            assert_eq!(immediate, (1i64 << bits) - 1);
            let Some(OperationKind::PrimitiveScalarRead {
                source: place,
                path,
            }) = definition(machine, source)
            else {
                panic!("expected scalar read")
            };
            let [
                terminal_psi::StructuralPathSegment::Field(field),
                terminal_psi::StructuralPathSegment::RuntimeIndex { index, .. },
            ] = path.as_slice()
            else {
                panic!("unexpected path")
            };
            assert_eq!(
                whole_place(module, machine, *place),
                machine.structural_parameters[0].place
            );
            assert!(equivalent(
                machine,
                *index,
                machine.parameters[0].id,
                &format!("{ty:?}").replace(' ', "")
            ));
            let end = mask.check(module, machine, *field);
            Calculation::Mask {
                bits,
                offset: mask.offset,
                end,
                scalars: mask.scalars,
                update: mask.store.check(machine, source, result),
            }
        } else {
            let Some(
                OperationKind::ExactIntegerSubtract { left, right, .. }
                | OperationKind::WrappingIntegerSubtract { left, right },
            ) = definition(machine, source)
            else {
                panic!("missing index difference {:?}", definition(machine, source))
            };
            let (operands, parameter) = self.difference.as_ref().unwrap();
            assert_eq!(*operands, [*left, *right]);
            assert_eq!(
                machine
                    .blocks
                    .iter()
                    .any(|block| block.parameters.iter().any(|value| value.id == *right)),
                parameter.is_some()
            );
            let parameter = if let Some(join) = parameter {
                let (fallback, lane) = join.check(machine, *right, *left);
                Inputs::Joined { fallback, lane }
            } else {
                direct_inputs(module, machine, *left, *right)
            };
            Calculation::Bias {
                immediate,
                parameter,
            }
        }
    }
}

impl Input {
    fn grouped_consumer(&self, mut pointer: usize) -> Consumer {
        let mut previous = self.registers[pointer].producer.unwrap();
        loop {
            let register = &self.registers[pointer];
            assert_eq!(register.definitions, 1);
            let users: Vec<_> = self
                .rows
                .iter()
                .enumerate()
                .filter(|(_, site)| site.reads.contains(&pointer))
                .collect();
            assert_eq!(users.len(), register.uses);
            let (position, first) = users[0];
            assert!(position > previous && first.writes.len() == 1);
            match first.kind.as_ref() {
                "CopyI64" => {
                    assert_eq!(users.len(), 1);
                    assert_eq!(first.reads, [pointer]);
                    pointer = first.writes[0];
                    previous = position;
                }
                "Load8Indexed" => {
                    assert_eq!(users.len(), 2);
                    let (other, second) = users[1];
                    assert_eq!(other, position + 1);
                    assert_eq!(first.reads.len(), 2);
                    assert_eq!(first.reads[0], pointer);
                    assert_eq!(second.kind.as_ref(), "Load8Indexed");
                    assert_eq!(second.reads, first.reads);
                    assert!(second.writes.len() == 1 && second.writes != first.writes);
                    let bound = &self.rows[position - 2];
                    assert_eq!(bound.reads, [first.reads[1]]);
                    assert_eq!(
                        self.rows[position - 1].kind.as_ref(),
                        "ConditionalBranchU64GreaterOrEqual"
                    );
                    let length = bound
                        .kind
                        .strip_prefix("CompareI64Immediate{immediate:Unsigned(")
                        .unwrap()
                        .strip_suffix(")}")
                        .unwrap()
                        .parse()
                        .unwrap();
                    return Consumer::Loop { length, position };
                }
                "" => {
                    let mut length = None;
                    for &(store, site) in &users {
                        assert!(
                            site.kind.is_empty()
                                && site.reads == [pointer]
                                && site.writes.len() == 1
                        );
                        let count = &self.rows[store - 1];
                        let size = &self.rows[store + 1];
                        assert!(count.reads.is_empty() && count.writes.len() == 1);
                        assert!(
                            size.kind.is_empty()
                                && size.reads == count.writes
                                && size.writes.len() == 1
                        );
                        let value = count
                            .kind
                            .strip_prefix("MaterializeI64{value:Unsigned(")
                            .unwrap()
                            .strip_suffix(")}")
                            .unwrap()
                            .parse()
                            .unwrap();
                        assert_eq!(*length.get_or_insert(value), value);
                    }
                    return Consumer::Views {
                        length: length.unwrap(),
                        uses: users.len(),
                    };
                }
                other => panic!("unsupported grouped use {other}"),
            }
        }
    }

    pub(in crate::aegraph::byte_site_replay) fn quotes(
        &self,
        machine: u64,
        operands: &str,
        quotes: &mut Vec<Quote>,
    ) {
        let mut follows = false;
        for (position, row) in self.rows.iter().enumerate() {
            if !row.kind.starts_with("ImageAddress") {
                follows = false;
                continue;
            }
            let (operation, place) = row
                .kind
                .strip_prefix("ImageAddress{reference:ByteLiteral{operation:OperationId(")
                .and_then(|text| text.strip_suffix(")}}"))
                .and_then(|text| text.split_once("),place:PlaceId("))
                .expect("unsupported image reference");
            assert!(
                row.reads.is_empty()
                    && row.writes.len() == 1
                    && row
                        .operations
                        .split_terminator(',')
                        .any(|id| id == operation),
                "unbound literal address"
            );
            let pointer = row.writes[0];
            let register = &self.registers[pointer];
            assert_eq!(register.definitions, 1);
            let mut users = self
                .rows
                .iter()
                .enumerate()
                .filter(|(_, site)| site.reads.contains(&pointer));
            let (use_position, user) = users.next().expect("unused selected literal");
            let grouped = follows
                || self
                    .rows
                    .get(position + 1)
                    .is_some_and(|site| site.kind.starts_with("ImageAddress"));
            let consumer = if grouped {
                self.grouped_consumer(pointer)
            } else {
                assert_eq!(register.uses, 1);
                assert!(users.next().is_none() && user.writes.len() == 1);
                if user.kind.is_empty() {
                    assert_eq!(use_position, position + 1);
                    assert_eq!(user.reads, [pointer]);
                    let count = &self.rows[position + 2];
                    let length = count
                        .kind
                        .strip_prefix("MaterializeI64{value:Unsigned(")
                        .unwrap()
                        .strip_suffix(")}")
                        .unwrap()
                        .parse()
                        .unwrap();
                    assert!(count.reads.is_empty() && count.writes.len() == 1);
                    let size = &self.rows[position + 3];
                    assert!(
                        size.kind.is_empty()
                            && size.reads == count.writes
                            && size.writes.len() == 1
                    );
                    assert_eq!(
                        self.rows[position + 4].kind.as_ref(),
                        format!(
                            "FrameAddress{{slot:Local(Structural{{operation:OperationId({operation}),place:PlaceId({place})}}),byte_offset:0}}#16:8"
                        )
                    );
                    Consumer::Descriptor(length)
                } else {
                    assert!(
                        user.reads.len() == 2
                            && user.reads[0] == pointer
                            && user.reads[1] != pointer
                    );
                    Consumer::Indexed(match user.kind.as_ref() {
                        "Load8Indexed" => 1,
                        "Load32Indexed" => 4,
                        "Load64Indexed" => 8,
                        _ => panic!("unsupported literal consumer {}", user.kind),
                    })
                }
            };
            let index = if let Consumer::Indexed(width @ (4 | 8)) = consumer {
                Some(self.index(operands.split_once('!').unwrap().0, user.reads[1], width))
            } else {
                None
            };
            quotes.push(Quote {
                index,
                consumer,
                follows,
                machine: MachineId::new(machine).unwrap(),
                operation: OperationId::new(operation.parse().unwrap()).unwrap(),
                place: place.parse().unwrap(),
            });
            follows = true;
        }
    }
}
impl Quote {
    pub(in crate::aegraph::byte_site_replay) fn literal(&self, module: &TerminalModule) -> Literal {
        let machine = module.machine(self.machine).unwrap();
        let (block, position) = machine
            .blocks
            .iter()
            .find_map(|block| {
                Some((
                    block,
                    block
                        .operations
                        .iter()
                        .position(|row| row.id == self.operation)?,
                ))
            })
            .expect("missing literal owner");
        let operation = &block.operations[position];
        if let OperationKind::EstablishByteSequenceLiteral {
            destination, bytes, ..
        } = &operation.kind
        {
            assert_eq!(destination.get(), self.place, "wrong byte sequence place");
            let semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                structural_type,
                ..
            } = machine.structural_place(*destination).unwrap().kind
            else {
                panic!("expected byte sequence storage")
            };
            assert!(
                !bytes.is_empty()
                    && matches!(
                        module.structural_type(structural_type).unwrap().shape,
                        StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        )
                    )
            );
            assert_eq!(self.consumer, Consumer::Descriptor(bytes.len()));
            return Literal {
                calculation: None,
                consumer: self.consumer,
                follows: self.follows,
                bytes: bytes.clone(),
                alignment: 1,
            };
        }
        let result = operation.result.as_structural().unwrap_or_else(|| {
            panic!(
                "missing literal result {:?} {:?}",
                self.machine, self.operation
            )
        });
        assert_eq!(result.place.get(), self.place, "wrong literal place");
        let OperationKind::EstablishScalarArray { elements } = &operation.kind else {
            panic!(
                "unsupported literal producer {:?} {:?}",
                self.machine, self.operation
            );
        };
        let StructuralTypeShape::FixedArray { element, length } = &module
            .structural_type(result.structural_type)
            .unwrap()
            .shape
        else {
            panic!("expected fixed array");
        };
        assert_eq!(length.literal(), Some(elements.len() as u64));
        let StructuralTypeShape::PrimitiveScalar(kind @ ScalarType::Integer(integer)) =
            module.structural_type(*element).unwrap().shape
        else {
            panic!("expected integer literal");
        };
        let bits = integer.bits().unwrap();
        assert!(
            matches!(bits, 8 | 16 | 32 | 64)
                && integer.sign() == IntegerSign::Unsigned
                && !elements.is_empty()
        );
        let width = usize::from(bits) / 8;
        let mut bytes = Vec::with_capacity(width * elements.len());
        for &value in elements {
            let row = block.operations[..position]
                .iter()
                .rev()
                .find(|row| {
                    row.result
                        .as_scalar()
                        .is_some_and(|scalar| scalar.id == value && scalar.scalar_type == kind)
                })
                .expect("nonlocal array element");
            let OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(number),
            } = row.kind
            else {
                panic!("nonconstant array element");
            };
            assert!(number < (1u128 << bits));
            bytes.extend_from_slice(&number.to_le_bytes()[..width]);
        }
        if let Consumer::Loop { length, .. } | Consumer::Views { length, .. } = self.consumer {
            assert_eq!(length, bytes.len());
            assert_eq!(width, 1);
        } else {
            assert_eq!(self.consumer, Consumer::Indexed(width));
        }
        Literal {
            calculation: self
                .index
                .as_ref()
                .map(|index| index.calculation(module, machine)),
            consumer: self.consumer,
            follows: self.follows,
            bytes,
            alignment: width,
        }
    }
}
