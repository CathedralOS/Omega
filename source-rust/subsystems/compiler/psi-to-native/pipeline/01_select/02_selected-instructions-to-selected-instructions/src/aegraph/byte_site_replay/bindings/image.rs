//! Recover quoted bytes from the actual typed array elements in Psi.
//! Accept byte sequences and fixed-width unsigned scalar arrays.
use super::super::image::Literal;
use super::Input;
use semantic_vocabulary::{IntegerSign, IntegerValue, MachineId, OperationId, ScalarType};
use terminal_psi::{OperationKind, StructuralTypeShape, TerminalModule};

pub(in crate::aegraph::byte_site_replay) struct Quote {
    follows: bool,
    machine: MachineId,
    operation: OperationId,
    place: u64,
}
impl Input {
    pub(in crate::aegraph::byte_site_replay) fn quotes(
        &self,
        machine: u64,
        quotes: &mut Vec<Quote>,
    ) {
        let mut follows = false;
        for row in &self.rows {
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
            quotes.push(Quote {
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
            return Literal {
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
        Literal {
            follows: self.follows,
            bytes,
            alignment: width,
        }
    }
}
