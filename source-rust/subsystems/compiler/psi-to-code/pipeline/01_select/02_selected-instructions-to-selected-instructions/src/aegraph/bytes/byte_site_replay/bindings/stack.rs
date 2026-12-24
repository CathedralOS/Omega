// Support for `bindings`: matches outgoing call-argument stack stores and
// foreign-borrow pointer transports against each call's ABI parameter order.
use super::super::visits::{field, list};
use super::Input;
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::aegraph::byte_site_replay) struct Pointer {
    pub(in crate::aegraph::byte_site_replay) place: u64, // Transported `PlaceId`
    writer: Writer,                                      // Origin kind of the pointer value
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Writer {
    Local(Arc<str>),    // `FrameAddress{slot:Local(Structural{..})}`
    Register(Arc<str>), // Entry `StructuralParameter` declaration tail
    Incoming(Arc<str>), // Entry `Load64Frame{slot:Incoming{..}}` opcode
}

impl Pointer {
    pub(in crate::aegraph::byte_site_replay) fn check_parameter_register(
        &self,
        ordinal: usize,
        view: u32,
    ) {
        let place = self.place;
        assert_eq!(
            self.writer,
            Writer::Register(Arc::from(format!(
                "0~Integer(IntegerType{{kind:Fixed(Bits(64)),sign:Unsigned}})~StructuralParameter{{place:PlaceId({place}),parameter_index:{ordinal}}}~None~Some(RegisterViewId({view}))~"
            ))),
            "wrong pointer register"
        );
    }
    // The admitted x86 convention assigns one word per parameter, scalars first.
    // Derive the transport from the sealed caller, independently of the writer.
    pub(in crate::aegraph::byte_site_replay) fn check_origin(
        &self,
        scalar_count: usize,
        parameter: Option<usize>,
        origin: &str,
    ) {
        let Some(ordinal) = parameter else {
            assert!(
                matches!(self.writer, Writer::Local(_)),
                "expected local stack pointer"
            );
            return;
        };
        let index = scalar_count + ordinal;
        let views = super::super::visits::X86_ARGUMENTS;
        let storage = if let Some((name, view)) = views.get(index) {
            self.check_parameter_register(ordinal, *view);
            format!("Register({name})")
        } else {
            let offset = (index - views.len()) * 8;
            assert_eq!(
                self.writer,
                Writer::Incoming(Arc::from(format!(
                    "Load64Frame{{slot:Incoming{{parameter_index:{index},abi_stack_byte_offset:{offset}}},byte_offset:0}}"
                ))),
                "wrong stack pointer load"
            );
            format!("Stack {{ stack_byte_offset: {offset}, alignment: 8 }}")
        };
        if let Some(placement) = origin.strip_prefix("Placement(") {
            let locations = field(placement.strip_suffix(')').unwrap(), "locations: ");
            let mut locations = list(locations);
            assert_eq!(field(locations.next().unwrap(), "pointer: "), storage);
            assert!(locations.next().is_none());
        }
    }
}

impl Input {
    fn pointer_writer(
        &self,
        declarations: &[&str],
        source: usize,
        position: usize,
        target: &str,
    ) -> Pointer {
        let row = &self.rows[position];
        assert_eq!(row.writes, [source], "wrong stack pointer result");
        let place = transport_place(declarations[source], source, row.id);
        let writer = if row.kind.starts_with("FrameAddress{") {
            assert!(row.reads.is_empty());
            let operation = field(field(target, "source: "), "psi_operation: ");
            let shape = field(field(target, "destination: "), "shape: ");
            let size = field(shape, "byte_size: ");
            let alignment = field(shape, "alignment: ");
            assert_eq!(
                row.kind.as_ref(),
                format!(
                    "FrameAddress{{slot:Local(Structural{{operation:{operation},place:PlaceId({place})}}),byte_offset:0}}#{size}:{alignment}"
                ),
                "wrong local stack pointer"
            );
            Writer::Local(row.kind.clone())
        } else {
            assert!(!row.kind.is_empty(), "missing stack pointer writer");
            let entry = self.flow.entry_block();
            assert!(
                position >= self.blocks[entry] && position + 1 < self.blocks[entry + 1],
                "pointer outside entry"
            );
            assert!(row.operations.is_empty());
            match (row.kind.as_ref(), row.reads.as_slice()) {
                ("CopyI64", [raw]) => {
                    assert_eq!(
                        self.registers[*raw].definitions, 1,
                        "redefined pointer parameter"
                    );
                    Writer::Register(declarations[*raw].split_once('~').unwrap().1.into())
                }
                (kind, []) if kind.starts_with("Load64Frame{slot:Incoming{") => {
                    Writer::Incoming(kind.into())
                }
                _ => panic!("unsupported stack pointer writer"),
            }
        };
        Pointer { place, writer }
    }
}

impl Input {
    pub(in crate::aegraph::byte_site_replay) fn check_stack(
        &self,
        stream: &str,
        position: usize,
        site: &str,
        arguments: &str,
        pointers: &mut Vec<Pointer>,
    ) -> usize {
        let declarations = stream
            .split_once('!')
            .unwrap()
            .0
            .split_terminator(';')
            .collect::<Vec<_>>();
        let block = self.blocks.partition_point(|&start| start <= position) - 1;
        let mut cursor = position;
        let mut checked = 0;
        let operation = site
            .strip_prefix("Operation(OperationId(")
            .and_then(|number| number.strip_suffix("))"))
            .expect("stack argument without operation");
        assert!(
            self.rows[position]
                .operations
                .split_terminator(',')
                .any(|id| id == operation),
            "wrong stack call operation"
        );
        let arguments = list(arguments).enumerate().collect::<Vec<_>>();
        for (index, argument) in arguments.into_iter().rev() {
            let scalar = argument.starts_with("Scalar { ");
            let placement = if scalar {
                field(argument, "placement: ")
            } else {
                field(field(argument, "target: "), "destination: ")
            };
            let locations = list(field(placement, "locations: ")).collect::<Vec<_>>();
            assert_eq!(locations.len(), 1, "split stack call argument");
            let location = locations[0];
            let storage = if location.starts_with("Indirect { ") {
                field(location, "pointer: ")
            } else {
                location
            };
            if !storage.starts_with("Stack { ") {
                continue;
            }
            let offset = field(storage, "stack_byte_offset: ");
            let alignment = field(storage, "alignment: ");
            let bytes = if scalar {
                field(storage, "byte_size: ")
            } else {
                assert!(
                    location.starts_with("Indirect { "),
                    "unsupported structural stack store"
                );
                "8"
            };
            let opcode = match bytes {
                "1" => "Store8Frame",
                "2" => "Store16Frame",
                "4" => "Store32Frame",
                "8" => "Store64",
                _ => panic!("unsupported outgoing width"),
            };
            let slot = format!(
                "{{slot:Outgoing(OutgoingArgumentSlotId{{invocation_site:{site},argument_index:{index},role:Argument}}),byte_offset:0}}#{offset}:{bytes}:{alignment}"
            );
            assert!(
                cursor > self.blocks[block],
                "stack store outside call block"
            );
            cursor -= 1;
            let store = &self.rows[cursor];
            assert_eq!(
                store.kind.as_ref(),
                format!("{opcode}{slot}"),
                "wrong outgoing store"
            );
            let [source] = store.reads.as_slice() else {
                panic!("wrong outgoing store reads")
            };
            assert_eq!(store.writes.len(), 1, "missing store scratch register");
            let scratch = store.writes[0];
            assert_eq!(
                self.registers[scratch].definitions, 1,
                "reused stack scratch"
            );
            assert_eq!(
                declarations[scratch].split('~').nth(3).unwrap(),
                format!(
                    "InstructionScratch{{instruction:SelectedInstructionId({}),operand:1}}",
                    store.id
                )
            );
            if !scalar {
                assert_eq!(alignment, "8");
                assert_eq!(
                    store.operations.as_ref(),
                    format!("{operation},"),
                    "wrong pointer store operation"
                );
                let writer = self.stack_writer(*source, block, cursor);
                pointers.push(self.pointer_writer(
                    &declarations,
                    *source,
                    writer,
                    field(argument, "target: "),
                ));
                continue;
            }
            let expected = field(argument, "source: ");
            assert!(expected.starts_with("AbstractResult { "));
            let value = field(expected, "value: ")
                .strip_prefix("ValueId(")
                .unwrap()
                .strip_suffix(')')
                .unwrap();
            let kind = field(expected, "scalar_type: ").replace(' ', "");
            let shape = field(placement, "shape: ");
            assert_eq!(field(shape, "class: "), "Integer");
            let width = bytes.parse::<u32>().unwrap() * 8;
            assert!(
                kind.starts_with(&format!(
                    "Integer(IntegerType{{kind:Fixed(Bits({width})),sign:"
                )),
                "stack scalar width does not match type"
            );
            assert_eq!(field(shape, "byte_size: "), bytes);
            assert_eq!(field(shape, "alignment: "), alignment);
            let references = format!("{operation},v{value},");
            assert_eq!(
                store.operations.as_ref(),
                references,
                "wrong stack value provenance"
            );
            self.check_stack_source(&declarations, *source, block, cursor, &kind, value);
            if cursor > self.blocks[block]
                && self.rows[cursor - 1].kind.starts_with("FrameAddress{")
            {
                cursor -= 1;
                let address = &self.rows[cursor];
                assert_eq!(
                    address.kind.as_ref(),
                    format!("FrameAddress{slot}"),
                    "wrong outgoing address"
                );
                assert_eq!(address.operations.as_ref(), references);
                assert!(address.reads.is_empty() && address.writes.len() == 1);
                let destination = address.writes[0];
                assert_eq!(
                    declarations[destination].split('~').nth(3).unwrap(),
                    format!(
                        "ScalarAbiAddress{{instruction:SelectedInstructionId({}),source_value:ValueId({value})}}",
                        address.id
                    )
                );
            }
            checked += 1;
        }
        checked
    }
    fn check_stack_source(
        &self,
        declarations: &[&str],
        source: usize,
        block: usize,
        position: usize,
        kind: &str,
        value: &str,
    ) {
        let writer = self.stack_writer(source, block, position);
        let mut declaration = declarations[source].split('~').skip(2);
        assert_eq!(declaration.next().unwrap(), kind, "wrong stack input type");
        assert_eq!(
            declaration.next().unwrap(),
            format!(
                "InstructionResult{{instruction:SelectedInstructionId({}),source_value:ValueId({value})}}",
                self.rows[writer].id
            ),
            "wrong stack input identity"
        );
    }

    fn stack_writer(&self, source: usize, block: usize, position: usize) -> usize {
        let register = &self.registers[source];
        assert!(
            register.integer && register.class == 0 && register.definitions == 1,
            "ambiguous stack input"
        );
        let writer = register.producer.expect("missing stack writer");
        let defining = self.blocks.partition_point(|&start| start <= writer) - 1;
        assert!(
            if defining == block {
                writer < position
            } else {
                writer + 1 < self.blocks[defining + 1] && self.flow.dominates(defining, block)
            },
            "stack input does not dominate store"
        );
        writer
    }
}

pub(super) fn transport_place(declaration: &str, register: usize, instruction: u32) -> u64 {
    let prefix = format!(
        "{register}~0~Integer(IntegerType{{kind:Fixed(Bits(64)),sign:Unsigned}})~AbiTransport{{instruction:SelectedInstructionId({instruction}),place:PlaceId("
    );
    let (place, _) = declaration
        .strip_prefix(&prefix)
        .and_then(|rest| rest.split_once("),byte_offset:0}~None~None~"))
        .expect("invalid pointer transport");
    let identity = place.parse::<u64>().unwrap();
    assert!(
        identity > 0 && identity.to_string() == place,
        "invalid transport place"
    );
    identity
}

#[test]
fn scalar_stack_writes_bind_each_slot_to_its_source() {
    let word = "Integer(IntegerType{kind:Fixed(Bits(32)),sign:Unsigned})";
    let contract = format!(
        "[Scalar {{ source: AbstractResult {{ value: ValueId(8), scalar_type: {word} }}, placement: ValuePlacement {{ shape: ValueShape {{ class: Integer, byte_size: 4, alignment: 4 }}, locations: [Stack {{ stack_byte_offset: 0, value_byte_offset: 0, byte_size: 4, alignment: 4 }}] }} }}]"
    );
    let site = "Operation(OperationId(9))";
    let stream = format!(
        "0~0~{word}~InstructionResult{{instruction:SelectedInstructionId(1),source_value:ValueId(8)}}~None~None~;1~0~{word}~InstructionScratch{{instruction:SelectedInstructionId(2),operand:1}}~None~None~;2~0~{word}~InstructionResult{{instruction:SelectedInstructionId(0),source_value:ValueId(7)}}~None~None~;!MaterializeI64{{value:Unsigned(3)}}~~2,~v7,;MaterializeI64{{value:Unsigned(3)}}~~0,~v8,;Store32Frame{{slot:Outgoing(OutgoingArgumentSlotId{{invocation_site:{site},argument_index:0,role:Argument}}),byte_offset:0}}#0:4:4~0,~1,~v8,;CallUnit~~~v8,;~~~;!"
    );
    let check = |record: &str| {
        let input = Input::new(1, 0, "p0,p1,b2.9,b3.9,t4,", record);
        input.check_stack(record, 3, site, &contract, &mut Vec::new())
    };
    assert_eq!(check(&stream), 1);
    for mutation in [
        stream.replace("Store32Frame", "Store64"),
        stream.replace("OperationId(9)", "OperationId(10)"),
        stream.replace("argument_index:0", "argument_index:1"),
        stream.replace("role:Argument", "role:ValueCopy"),
        stream.replace("byte_offset:0", "byte_offset:1"),
        stream.replace("#0:4:4", "#8:4:4"),
        stream.replace("#0:4:4", "#0:8:4"),
        stream.replace("~0,~1,", "~2,~1,"),
        stream.replace("~1,~v8,", "~1,~v7,"),
        stream.replace("SelectedInstructionId(1)", "SelectedInstructionId(0)"),
        stream.replace("operand:1", "operand:0"),
    ] {
        assert_ne!(mutation, stream);
        assert!(std::panic::catch_unwind(|| check(&mutation)).is_err());
    }
}

#[test]
fn pointer_writer_follows_the_callers_scalar_prefix_and_structural_order() {
    let register = Pointer {place: 2, writer: Writer::Register("0~Integer(IntegerType{kind:Fixed(Bits(64)),sign:Unsigned})~StructuralParameter{place:PlaceId(2),parameter_index:1}~None~Some(RegisterViewId(40))~".into())};
    let stack = Pointer {
        place: 2,
        writer: Writer::Incoming(
            "Load64Frame{slot:Incoming{parameter_index:7,abi_stack_byte_offset:8},byte_offset:0}"
                .into(),
        ),
    };
    for (pointer, scalars, storage) in [
        (register, 4, "Register(X86R9)"),
        (stack, 6, "Stack { stack_byte_offset: 8, alignment: 8 }"),
    ] {
        let origin = format!(
            "Placement(ValuePlacement {{ locations: [Indirect {{ pointer: {storage} }}] }})"
        );
        pointer.check_origin(scalars, Some(1), &origin);
        for (count, ordinal) in [(scalars - 1, Some(1)), (scalars, Some(0)), (scalars, None)] {
            assert!(
                std::panic::catch_unwind(|| pointer.check_origin(count, ordinal, &origin)).is_err()
            );
        }
        assert!(
            std::panic::catch_unwind(|| pointer.check_origin(
                scalars,
                Some(1),
                &origin.replace(storage, "Register(X86Rdi)")
            ))
            .is_err()
        );
    }
}
impl Input {
    // The foreign ABI receives the address word of a borrowed scalar,
    // while the caller receives an indirect reference descriptor.
    pub(in crate::aegraph::byte_site_replay) fn foreign_pointer(
        &self,
        declarations: &[&str],
        mut register: usize,
        call: usize,
    ) -> Pointer {
        let entry = self.flow.entry_block();
        let start = self.blocks[entry];
        assert!(
            (start..self.blocks[entry + 1]).contains(&call),
            "non-entry foreign borrow"
        );
        let mut place = None;
        let mut before = call;
        for expected in ["CopyI64", "Load64{byte_offset:0}", "CopyI64"] {
            let value = &self.registers[register];
            assert_eq!(value.definitions, 1, "ambiguous foreign register");
            let position = value.producer.expect("missing foreign pointer writer");
            assert!(
                (start..before).contains(&position),
                "late foreign pointer writer"
            );
            let row = &self.rows[position];
            assert_eq!(
                row.kind.as_ref(),
                expected,
                "wrong foreign pointer computation"
            );
            assert_eq!(row.writes, [register]);
            let current = transport_place(declarations[register], register, row.id);
            assert_eq!(
                *place.get_or_insert(current),
                current,
                "changed foreign place"
            );
            let [source] = row.reads.as_slice() else {
                panic!("expected unary transport")
            };
            register = *source;
            before = position;
        }
        // Only copies and the address load may precede the export.
        assert!(
            self.rows[start..call]
                .iter()
                .all(|row| matches!(row.kind.as_ref(), "CopyI64" | "Load64{byte_offset:0}")),
            "unverified operation before foreign export"
        );
        assert_eq!(
            self.registers[register].definitions, 1,
            "redefined foreign parameter"
        );
        Pointer {
            place: place.unwrap(),
            writer: Writer::Register(declarations[register].split_once('~').unwrap().1.into()),
        }
    }
}
#[test]
fn byte_foreign_pointer_requires_the_address_word_from_the_entry_descriptor() {
    let word = "Integer(IntegerType{kind:Fixed(Bits(64)),sign:Unsigned})";
    let mut stream = format!(
        "0~0~{word}~StructuralParameter{{place:PlaceId(1),parameter_index:0}}~None~Some(RegisterViewId(15))~;"
    );
    for instruction in 0..3 {
        stream.push_str(&format!("{}~0~{word}~AbiTransport{{instruction:SelectedInstructionId({instruction}),place:PlaceId(1),byte_offset:0}}~None~None~;",instruction+1));
    }
    stream.push_str("!CopyI64~0,~1,~;Load64{byte_offset:0}~1,~2,~;CopyI64~2,~3,~;NormalizedForeignCall{boundary:BoundaryMachineId(1),ordinal:0}~3,~~;~~~;!!flow2~0;4~stop~~3~[]~[]~[]~[]~[]~[];");
    let check = |record: &str| {
        let input = Input::new(1, 0, "p0,b1.1,b2.1,b3.1,t4,", record);
        let declarations = record
            .split_once('!')
            .unwrap()
            .0
            .split_terminator(';')
            .collect::<Vec<_>>();
        let pointer = input.foreign_pointer(&declarations, input.rows[3].reads[0], 3);
        assert_eq!(pointer.place, 1);
        pointer.check_parameter_register(0, 15);
    };
    check(&stream);
    for changed in [
        stream.replace("~3,~~", "~1,~~"),
        stream.replace("Load64{byte_offset:0}", "Load64{byte_offset:8}"),
        stream.replace("CopyI64~2,", "CopyI64~1,"),
        stream.replace(
            "InstructionId(2),place:PlaceId(1)",
            "InstructionId(2),place:PlaceId(2)",
        ),
        stream.replace("RegisterViewId(15)", "RegisterViewId(20)"),
        stream.replace("parameter_index:0", "parameter_index:1"),
        stream.replace("Load64{byte_offset:0}~1,", "Load64{byte_offset:0}~0,"),
    ] {
        assert!(std::panic::catch_unwind(|| check(&changed)).is_err());
    }
}
