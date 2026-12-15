//! Recover quoted bytes from the actual typed array elements in Psi.
//! Accept byte sequences and fixed-width unsigned scalar arrays.
use super::super::image::{Consumer, Literal};
use super::Input;
use semantic_vocabulary::{IntegerSign, IntegerValue, MachineId, OperationId, ScalarType};
use terminal_psi::{OperationKind, StructuralTypeShape, TerminalModule};

pub(in crate::aegraph::byte_site_replay) struct Quote {
    consumer: Consumer,
    follows: bool,
    machine: MachineId,
    operation: OperationId,
    place: u64,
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
            quotes.push(Quote {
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
            consumer: self.consumer,
            follows: self.follows,
            bytes,
            alignment: width,
        }
    }
}
