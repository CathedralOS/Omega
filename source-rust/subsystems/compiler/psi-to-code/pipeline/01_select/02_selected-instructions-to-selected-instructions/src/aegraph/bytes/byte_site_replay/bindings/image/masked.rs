// Support for `bindings::image`: verifies selected masked word-array operands,
// reconstructs packed record/array field offsets, and checks the guarded store.
use super::super::super::image::Update;
use super::super::super::visits::X86_ARGUMENTS;
use super::{
    Input, IntegerSign, ScalarType, StructuralTypeShape, TerminalMachine, TerminalModule, ValueId,
};
use super::{IntegerValue, definition};
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralFieldType, StructuralRecordStorage, TerminalIdentityIndex};

pub(super) struct Mask {
    pub(super) bits: u8,     // Bit-width of the `BitwiseAndI64Mask` (`1..=7`)
    pub(super) offset: u64,  // Byte offset of the addressed array field in the record
    pub(super) scalars: u8,  // Scalar parameter count preceding the structural base
    pub(super) store: Store, // Matching guarded increment/decrement store
    place: u64,              // Structural parameter `PlaceId` of the record base
    index: ValueId,          // Entry scalar parameter `ValueId` used as array index
}

impl Input {
    pub(super) fn mask_operands(
        &self,
        declarations: &str,
        load: usize,
        masked: usize,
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
        assert_eq!(copy.kind.as_ref(), "CopyI64");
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
        let scalars = if pointer.kind.as_ref() == "CopyI64" {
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
            store: self.masked_store(load, masked, bits, index),
            bits,
            offset,
            scalars,
            place,
            index,
        }
    }
}

fn scalar_layout(value_type: ScalarType) -> (u64, u64) {
    let size = if let ScalarType::Integer(integer) = value_type {
        let bits = integer.bits().unwrap();
        assert!(matches!(bits, 8 | 16 | 32 | 64));
        u64::from(bits / 8)
    } else {
        assert_eq!(
            value_type,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
        );
        1
    };
    (size, size)
}

// With a field selector, return its offset and byte length. Without
// one, return the full size and alignment including trailing padding.
fn layout(
    module: &TerminalModule,
    id: StructuralTypeId,
    depth: u8,
    field: Option<TerminalIdentityIndex>,
) -> (u64, u64) {
    assert!(depth < 32, "excessive masked layout depth");
    let value_type = &module.structural_type(id).unwrap().shape;
    if let StructuralTypeShape::Record {
        fields,
        storage: StructuralRecordStorage::Packed,
    } = value_type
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
                assert!(size > 0, "empty masked input");
                return (offset, size);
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
    if let StructuralTypeShape::FixedArray { element, length } = value_type {
        let (size, alignment) = layout(module, *element, depth + 1, None);
        return (
            size.checked_mul(length.literal().unwrap()).unwrap(),
            alignment,
        );
    }
    let StructuralTypeShape::PrimitiveScalar(scalar) = value_type else {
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
    ) -> u64 {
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
        let (offset, size) = layout(module, base.structural_type, 0, Some(field));
        assert_eq!(offset, self.offset, "wrong masked field offset");
        offset.checked_add(size).unwrap()
    }
}
pub(super) struct Store {
    update: Update,
    comparison: [ValueId; 3], // `[left, right, condition]` guarding the update
    arithmetic: [ValueId; 3], // `[masked_input, one, updated_result]`
}

fn values(tags: &str) -> Vec<ValueId> {
    tags.split_terminator(',')
        .filter_map(|part| part.strip_prefix('v'))
        .map(|value| ValueId::new(value.parse().unwrap()).unwrap())
        .collect()
}

impl Input {
    fn masked_store(&self, load: usize, masked: usize, bits: u8, index: ValueId) -> Store {
        let address = &self.rows[load].reads;
        let mut stores = self.rows.iter().enumerate().filter(|(_, row)| {
            row.reads.len() == 3 && row.reads.starts_with(address) && row.writes.is_empty()
        });
        let (position, store) = stores.next().expect("missing indexed store");
        assert!(stores.next().is_none(), "ambiguous indexed store");
        let register = store.reads[2];
        let result = &self.registers[register];
        assert!(result.unsigned_word && result.definitions == 1);
        let producer = result.producer.unwrap();
        assert!(load < producer && producer < position);
        let step = &self.rows[producer];
        assert_eq!(step.reads, [masked]);
        assert_eq!(step.writes, [register]);
        let operands = values(&step.operations);
        let arithmetic: [ValueId; 3] = operands[..3].try_into().unwrap();
        assert!(operands[3..].is_empty() || operands[3..] == [index]);
        assert_eq!(values(&store.operations), [index, arithmetic[2]]);
        let mut guards = self.rows[load..producer].windows(2).filter(|pair| {
            pair[0].reads == [masked]
                && pair[0].kind.starts_with("CompareI64Immediate{")
                && pair[1].kind.as_ref() == "ConditionalBranchU64GreaterOrEqual"
        });
        let pair = guards.next().expect("missing guard");
        assert!(guards.next().is_none());
        let comparison: [ValueId; 3] = values(&pair[0].operations).try_into().unwrap();
        assert_eq!(values(&pair[1].operations)[0], comparison[2]);
        let update = if comparison[0] == arithmetic[0] {
            Update::Increment
        } else {
            assert_eq!(comparison[1], arithmetic[0]);
            Update::Decrement
        };
        assert_eq!(
            pair[0].kind.as_ref(),
            format!(
                "CompareI64Immediate{{immediate:Unsigned({})}}",
                update.threshold(bits)
            )
        );
        Store {
            update,
            comparison,
            arithmetic,
        }
    }
}

impl Store {
    pub(super) fn check(
        &self,
        machine: &TerminalMachine,
        source: ValueId,
        masked: ValueId,
    ) -> Update {
        use terminal_psi::{OperationKind::*, StructuralPathSegment::RuntimeIndex, Terminator};
        let [left, right, condition] = self.comparison;
        let [input, one, result] = self.arithmetic;
        assert_eq!(masked, input);
        assert!(
            matches!(definition(machine,condition),Some(IntegerLessThan{left:first,right:second}) if (*first,*second)==(left,right))
        );
        let constant = |id| {
            let Some(IntegerConstant {
                value: IntegerValue::Unsigned(number),
            }) = definition(machine, id)
            else {
                panic!("expected unsigned constant")
            };
            *number
        };
        assert_eq!(constant(one), 1);
        let Some(IntegerBitwiseAnd { right: mask, .. }) = definition(machine, masked) else {
            unreachable!()
        };
        let operation = definition(machine, result).unwrap();
        let (operand, step) = match (self.update, operation) {
            (
                Update::Decrement,
                ExactIntegerSubtract {
                    left: operand,
                    right: step,
                    ..
                },
            ) => {
                assert_eq!(constant(left), 0);
                (operand, step)
            }
            (
                Update::Increment,
                WrappingIntegerAdd {
                    left: operand,
                    right: step,
                },
            ) => {
                assert_eq!(constant(right), constant(*mask));
                (operand, step)
            }
            _ => panic!("unexpected guarded arithmetic"),
        };
        assert_eq!((*operand, *step), (masked, one));
        let Some(PrimitiveScalarRead {
            source: place,
            path,
        }) = definition(machine, source)
        else {
            unreachable!()
        };
        let [field, RuntimeIndex { index, .. }] = path.as_slice() else {
            unreachable!()
        };
        let mut stores = machine.blocks.iter().flat_map(|block| {
            block
                .operations
                .iter()
                .enumerate()
                .filter_map(move |(position, operation)| {
                    let WriteOnlyPrimitiveStore {
                        destination,
                        path,
                        value,
                        ..
                    } = &operation.kind
                    else {
                        return None;
                    };
                    if destination != place || path.first() != Some(field) {
                        return None;
                    }
                    let [_, RuntimeIndex { index: written, .. }] = path.as_slice() else {
                        panic!("unexpected store path")
                    };
                    assert_eq!(written, index);
                    assert_eq!(*value, result);
                    Some((block, position))
                })
        });
        let (block, position) = stores.next().expect("missing Psi store");
        assert!(stores.next().is_none(), "ambiguous Psi store");
        assert!(block.operations[..position].iter().any(|operation| {
            operation
                .result
                .as_scalar()
                .is_some_and(|value| value.id == result)
        }));
        let mut incoming = machine.blocks.iter().filter(|parent| {
            parent
                .terminator
                .successor_target_iter()
                .any(|target| target == block.id)
        });
        let parent = incoming.next().unwrap();
        assert!(incoming.next().is_none());
        let Terminator::Conditional {
            condition: guard,
            when_true,
            when_false,
            ..
        } = &parent.terminator
        else {
            panic!("unguarded store")
        };
        assert_eq!(*guard, condition);
        assert_eq!(when_true.target, block.id);
        assert_ne!(when_false.target, block.id);
        self.update
    }
}
