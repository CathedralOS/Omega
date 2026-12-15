//! Recover quoted bytes from the actual typed array elements in Psi.
//! Accept byte sequences and fixed-width unsigned scalar arrays.
use super::super::image::{Calculation, Consumer, Literal};
use super::super::retained::{definition, equivalent};
use super::Input;
use semantic_vocabulary::{IntegerSign, IntegerValue, MachineId, OperationId, ScalarType, ValueId};
use terminal_psi::{OperationKind, StructuralTypeShape, TerminalMachine, TerminalModule};

pub(in crate::aegraph::byte_site_replay) struct Quote {
    index: Option<Index>,
    consumer: Consumer,
    follows: bool,
    machine: MachineId,
    operation: OperationId,
    place: u64,
}
mod joins;
struct Index {
    difference: Option<([ValueId; 2], Option<joins::Join>)>,
    values: [ValueId; 3],
    mask: Option<(u8, u64)>,
}

impl Input {
    fn index(&self, register: usize, width: usize) -> Index {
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
            assert_eq!(row.kind, "SignExtendI32");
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
            (row, Some((bits, offset)))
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
            assert_eq!(read.kind, "Load8Indexed");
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
                assert_eq!(self.rows[position].kind, "Load8Indexed");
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

impl Index {
    fn calculation(&self, machine: &TerminalMachine) -> Calculation {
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
        if let Some((bits, offset)) = self.mask {
            assert_eq!(immediate, (1i64 << bits) - 1);
            Calculation::Mask { bits, offset }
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
            let parameter = parameter
                .as_ref()
                .map(|join| join.check(machine, *right, *left));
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
            match first.kind.as_str() {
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
                    assert_eq!(second.kind, "Load8Indexed");
                    assert_eq!(second.reads, first.reads);
                    assert!(second.writes.len() == 1 && second.writes != first.writes);
                    let bound = &self.rows[position - 2];
                    assert_eq!(bound.reads, [first.reads[1]]);
                    assert_eq!(
                        self.rows[position - 1].kind,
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
                        self.rows[position + 4].kind,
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
                    Consumer::Indexed(match user.kind.as_str() {
                        "Load8Indexed" => 1,
                        "Load32Indexed" => 4,
                        "Load64Indexed" => 8,
                        _ => panic!("unsupported literal consumer {}", user.kind),
                    })
                }
            };
            let index = if let Consumer::Indexed(width @ (4 | 8)) = consumer {
                Some(self.index(user.reads[1], width))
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
            calculation: self.index.as_ref().map(|index| index.calculation(machine)),
            consumer: self.consumer,
            follows: self.follows,
            bytes,
            alignment: width,
        }
    }
}
