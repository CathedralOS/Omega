//! Verify selected word-array operands and reconstruct the addressed
//! field independently for fixed scalar, array and record layouts.
use super::super::super::visits::X86_ARGUMENTS;
use super::{
    Input, IntegerSign, ScalarType, StructuralTypeShape, TerminalMachine, TerminalModule, ValueId,
};
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralFieldType, StructuralRecordStorage, TerminalIdentityIndex};

pub(super) struct Mask {
    pub(super) bits: u8,
    pub(super) offset: u64,
    pub(super) scalars: u8,
    place: u64,
    index: ValueId,
}

impl Input {
    pub(super) fn mask_operands(
        &self,
        declarations: &str,
        load: usize,
        bits: u8,
        offset: u64,
    ) -> Mask {
        let declaration = |register: usize| {
            declarations
                .split_terminator(';')
                .nth(register)
                .unwrap()
                .split('~')
                .collect::<Vec<_>>()
        };
        let [base, index]: [usize; 2] = self.rows[load].reads.as_slice().try_into().unwrap();
        let writer = |register: usize| {
            let entry = &self.registers[register];
            assert!(entry.unsigned_word && entry.definitions == 1);
            let position = entry.producer.unwrap();
            assert!(position < load);
            let row = &self.rows[position];
            assert_eq!(row.writes, [register]);
            row
        };
        let copy = writer(index);
        assert_eq!(copy.kind, "CopyI64");
        let [argument] = copy.reads.as_slice() else {
            panic!("expected scalar argument")
        };
        let scalar = declaration(*argument);
        assert_eq!(self.registers[*argument].definitions, 1);
        assert_eq!(
            scalar[5],
            format!("Some(RegisterViewId({}))", X86_ARGUMENTS[0].1)
        );
        let number = scalar[3]
            .strip_prefix("EntryParameter{source_value:ValueId(")
            .unwrap()
            .strip_suffix("),parameter_index:0}")
            .unwrap()
            .parse()
            .unwrap();
        let index = ValueId::new(number).unwrap();
        assert!(
            copy.operations
                .split_terminator(',')
                .any(|part| part == format!("v{number}"))
        );
        let pointer = writer(base);
        let transport = declaration(base);
        let prefix = format!(
            "AbiTransport{{instruction:SelectedInstructionId({}),place:PlaceId(",
            pointer.id
        );
        let place = transport[3]
            .strip_prefix(&prefix)
            .unwrap()
            .strip_suffix("),byte_offset:0}")
            .unwrap()
            .parse()
            .unwrap();
        let scalars = if pointer.kind == "CopyI64" {
            let [source] = pointer.reads.as_slice() else {
                panic!("expected pointer argument")
            };
            let formal = declaration(*source);
            assert_eq!(self.registers[*source].definitions, 1);
            assert_eq!(
                formal[3],
                format!("StructuralParameter{{place:PlaceId({place}),parameter_index:0}}")
            );
            let slot = X86_ARGUMENTS
                .iter()
                .position(|&(_, view)| formal[5] == format!("Some(RegisterViewId({view}))"))
                .expect("unknown pointer register");
            assert!(slot > 0);
            u8::try_from(slot).unwrap()
        } else {
            assert!(pointer.reads.is_empty());
            let (slot, offset) = pointer
                .kind
                .strip_prefix("Load64Frame{slot:Incoming{parameter_index:")
                .unwrap()
                .strip_suffix("},byte_offset:0}")
                .unwrap()
                .split_once(",abi_stack_byte_offset:")
                .unwrap();
            let slot = usize::from(slot.parse::<u8>().unwrap());
            assert_eq!(
                offset.parse::<usize>().unwrap(),
                slot.checked_sub(X86_ARGUMENTS.len()).unwrap() * 8
            );
            u8::try_from(slot).unwrap()
        };
        Mask {
            bits,
            offset,
            scalars,
            place,
            index,
        }
    }
}

fn scalar_layout(ty: ScalarType) -> (u64, u64) {
    let size = if let ScalarType::Integer(integer) = ty {
        let bits = integer.bits().unwrap();
        assert!(matches!(bits, 8 | 16 | 32 | 64));
        u64::from(bits / 8)
    } else {
        assert_eq!(ty, ScalarType::Boolean);
        1
    };
    (size, size)
}

// With a field selector, return its offset and alignment. Without
// one, return the full size and alignment including trailing padding.
fn layout(
    module: &TerminalModule,
    id: StructuralTypeId,
    depth: u8,
    field: Option<TerminalIdentityIndex>,
) -> (u64, u64) {
    assert!(depth < 32, "excessive masked layout depth");
    let ty = &module.structural_type(id).unwrap().shape;
    if let StructuralTypeShape::Record {
        fields,
        storage: StructuralRecordStorage::Packed,
    } = ty
    {
        let mut offset = 0u64;
        let mut alignment = 1;
        for member in fields {
            assert!(member.storage.is_none() && !member.relevance.is_erased());
            let (size, align) = if let StructuralFieldType::Structural(nested) = member.field_type {
                layout(module, nested, depth + 1, None)
            } else if let StructuralFieldType::Scalar(scalar) = member.field_type {
                scalar_layout(scalar)
            } else {
                panic!("unsupported field in masked input")
            };
            offset = offset.checked_next_multiple_of(align).unwrap();
            if Some(member.identity) == field {
                let StructuralFieldType::Structural(array) = member.field_type else {
                    panic!("expected array field")
                };
                let StructuralTypeShape::FixedArray { element, .. } =
                    module.structural_type(array).unwrap().shape
                else {
                    panic!("expected fixed array")
                };
                let StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(word)) =
                    module.structural_type(element).unwrap().shape
                else {
                    panic!("expected word element")
                };
                assert_eq!(word.sign(), IntegerSign::Unsigned);
                assert_eq!(word.bits(), Some(64));
                return (offset, align);
            }
            alignment = alignment.max(align);
            offset = offset.checked_add(size).unwrap();
        }
        assert!(field.is_none(), "missing masked field");
        return (
            offset.checked_next_multiple_of(alignment).unwrap(),
            alignment,
        );
    }
    assert!(field.is_none());
    if let StructuralTypeShape::FixedArray { element, length } = ty {
        let (size, alignment) = layout(module, *element, depth + 1, None);
        return (
            size.checked_mul(length.literal().unwrap()).unwrap(),
            alignment,
        );
    }
    let StructuralTypeShape::PrimitiveScalar(scalar) = ty else {
        panic!("unsupported masked layout")
    };
    scalar_layout(*scalar)
}

impl Mask {
    pub(super) fn check(
        &self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        field: TerminalIdentityIndex,
    ) {
        let base = &machine.structural_parameters[0];
        assert_eq!(base.place.get(), self.place);
        assert_eq!(machine.parameters.len(), usize::from(self.scalars));
        assert_eq!(machine.parameters[0].id, self.index);
        assert_eq!(base.position, 0);
        for parameter in &machine.parameters {
            let ScalarType::Integer(integer) = parameter.scalar_type else {
                panic!("unsupported ABI parameter")
            };
            assert!(matches!(integer.bits(), Some(8 | 16 | 32 | 64)));
        }
        let ScalarType::Integer(index) = machine.parameters[0].scalar_type else {
            unreachable!()
        };
        assert_eq!(index.bits(), Some(64));
        assert_eq!(index.sign(), IntegerSign::Unsigned);
        assert_eq!(
            layout(module, base.structural_type, 0, Some(field)).0,
            self.offset,
            "wrong masked field offset"
        );
    }
}
