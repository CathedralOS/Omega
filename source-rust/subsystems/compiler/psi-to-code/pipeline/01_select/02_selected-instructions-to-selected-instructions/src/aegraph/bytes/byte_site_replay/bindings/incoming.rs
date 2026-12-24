// Support for `bindings`: reconciles x86-64 incoming stack formals (scalars
// and indirect pointers) with call contracts across visit and published streams.
use super::super::visits::{field, list};
use super::Input;
#[path = "incoming/forwarded.rs"]
mod forwarded;
#[path = "incoming/inlined.rs"]
mod inlined;
pub(in crate::aegraph::byte_site_replay) use forwarded::Route;
pub(in crate::aegraph::byte_site_replay) use inlined::Call;
use std::sync::Arc;

#[derive(Debug, PartialEq)]
struct Formal {
    index: usize,           // ABI parameter slot index across scalars and pointers
    placement: Arc<str>,    // Exact `ValuePlacement` string from `DAGABI1`
    scalar: Option<Scalar>, // `None` for indirect stack-passed structural pointers
}
#[derive(Debug, PartialEq)]
struct Scalar {
    kind: Arc<str>,
    value: u64, // Psi `ValueId` of the formal scalar parameter
}

fn present(column: &str) -> &str {
    column
        .strip_prefix("Some(")
        .unwrap()
        .strip_suffix(')')
        .unwrap()
}

fn formals(tail: &str) -> Vec<Formal> {
    let mut columns = tail.split('\t').skip(1);
    let parameters = columns.next().unwrap();
    let placements = columns.next().unwrap();
    assert!(columns.next().is_none());
    if parameters == "None" && placements == "None" {
        return Vec::new();
    }
    let mut result = Vec::new();
    for parameter in list(present(parameters)) {
        let placement = field(parameter, "placement: ");
        if !field(placement, "locations: ").contains("Stack { ") {
            continue;
        }
        let mut indices = list(present(placements))
            .enumerate()
            .filter(|(_, item)| *item == placement);
        let (index, _) = indices.next().expect("missing incoming placement");
        assert!(indices.next().is_none(), "ambiguous incoming placement");
        let value = field(parameter, "value: ")
            .strip_prefix("ValueId(")
            .unwrap()
            .strip_suffix(')')
            .unwrap()
            .parse()
            .unwrap();
        assert!(
            value > 0
                && result.iter().all(|prior: &Formal| prior.index != index
                    && prior.scalar.as_ref().unwrap().value != value),
            "repeated stack formal"
        );
        result.push(Formal {
            index,
            placement: placement.into(),
            scalar: Some(Scalar {
                kind: field(parameter, "scalar_type: ").into(),
                value,
            }),
        });
    }
    let direct = list(present(placements))
        .filter(|placement| placement.contains("locations: [Stack { "))
        .count();
    assert_eq!(direct, result.len(), "unaccounted direct stack placement");
    for (index, placement) in list(present(placements)).enumerate() {
        if placement.contains("pointer: Stack { ") {
            result.push(Formal {
                index,
                placement: placement.into(),
                scalar: None,
            });
        }
    }
    result
}

struct Function {
    owner: usize, // Input stage serial
    machine: u64,
    parameters: Vec<Formal>,
    places: Option<Vec<u64>>, // Verified transport `PlaceId`s for pointer formals, set at visit
    published: bool,          // True once the final published stream matched `parameters`
    inlined: bool,            // True when all formals were proved via inlined/forwarded paths
}

#[derive(Default)]
pub(in crate::aegraph::byte_site_replay) struct Incoming {
    functions: Vec<Function>,
    matched: usize,
    matched_pointers: usize,
    copies: Vec<inlined::Transfer>,
    chains: Vec<forwarded::Chain>,
}

impl Incoming {
    pub(in crate::aegraph::byte_site_replay) fn pointer_place(
        &self,
        owner: usize,
        machine: u64,
        placement: &str,
    ) -> u64 {
        let function = self
            .functions
            .iter()
            .find(|function| (function.owner, function.machine) == (owner, machine))
            .expect("missing pointer callee");
        let mut matches = function
            .parameters
            .iter()
            .filter(|parameter| parameter.scalar.is_none())
            .zip(function.places.as_ref().expect("missing pointer loads"))
            .filter(|(parameter, _)| parameter.placement.as_ref() == placement);
        let (_, place) = matches.next().expect("missing pointer placement");
        assert!(matches.next().is_none(), "ambiguous pointer placement");
        *place
    }

    pub(in crate::aegraph::byte_site_replay) fn required(
        &self,
        owner: usize,
        machine: u64,
    ) -> bool {
        self.functions
            .iter()
            .any(|function| (function.owner, function.machine) == (owner, machine))
    }

    fn function(&mut self, owner: usize, machine: u64) -> Option<&mut Function> {
        self.functions
            .iter_mut()
            .find(|function| (function.owner, function.machine) == (owner, machine))
    }

    pub(in crate::aegraph::byte_site_replay) fn declare(
        &mut self,
        owner: usize,
        machine: u64,
        tail: &str,
    ) {
        let parameters = formals(tail);
        if !parameters.is_empty() {
            assert!(
                self.function(owner, machine).is_none(),
                "duplicate stack declaration"
            );
            self.functions.push(Function {
                owner,
                machine,
                parameters,
                places: None,
                published: false,
                inlined: false,
            });
        }
    }

    pub(in crate::aegraph::byte_site_replay) fn call(
        &mut self,
        owner: usize,
        target: &str,
        arguments: &str,
        expected: usize,
        pointers: usize,
    ) {
        let machine = target
            .strip_prefix("Machine(MachineId(")
            .unwrap()
            .strip_suffix("))")
            .unwrap()
            .parse()
            .unwrap();
        let function = self.function(owner, machine).expect("missing stack callee");
        assert_eq!(
            function.parameters.len(),
            expected + pointers,
            "different stack argument count"
        );
        let arguments = list(arguments).collect::<Vec<_>>();
        for parameter in &function.parameters {
            let argument = arguments[parameter.index];
            let Some(scalar) = &parameter.scalar else {
                assert!(argument.starts_with("Structural { "));
                assert_eq!(
                    field(field(argument, "target: "), "destination: "),
                    parameter.placement.as_ref(),
                    "stack pointer placement mismatch"
                );
                continue;
            };
            assert!(argument.starts_with("Scalar { "));
            assert_eq!(
                field(argument, "placement: "),
                parameter.placement.as_ref(),
                "stack placement mismatch"
            );
            assert_eq!(
                field(field(argument, "source: "), "scalar_type: "),
                scalar.kind.as_ref(),
                "stack type mismatch"
            );
        }
        assert_eq!(
            function
                .parameters
                .iter()
                .filter(|formal| formal.scalar.is_some())
                .count(),
            expected,
            "different stack scalar count"
        );
        self.matched += expected;
        self.matched_pointers += pointers;
    }

    pub(in crate::aegraph::byte_site_replay) fn check(
        &mut self,
        owner: usize,
        machine: u64,
        input: &Input,
        stream: &str,
        output: Option<&str>,
    ) {
        if stream.contains("Local(Inlined{") {
            inlined::observe(
                &mut self.copies,
                owner,
                machine,
                input,
                stream,
                output.is_some(),
            );
        }
        if self.required(owner, machine) {
            forwarded::observe(&mut self.chains, machine, input, stream);
        }
        let parameters = output.map(formals);
        let Some(function) = self.function(owner, machine) else {
            assert!(
                parameters.is_none_or(|items| items.is_empty()),
                "added stack formal"
            );
            return;
        };
        if let Some(parameters) = parameters {
            assert_eq!(function.parameters, parameters, "changed stack formals");
            assert!(!function.published);
            function.published = true;
        }
        let declarations = stream
            .split_once('!')
            .unwrap()
            .0
            .split_terminator(';')
            .collect::<Vec<_>>();
        let places = function
            .parameters
            .iter()
            .filter_map(|parameter| parameter.check(input, &declarations))
            .collect::<Vec<_>>();
        if let Some(prior) = &function.places {
            assert_eq!(prior, &places, "changed incoming pointer places");
        } else {
            assert!(output.is_none(), "missing stack visit");
            function.places = Some(places);
        }
    }

    pub(in crate::aegraph::byte_site_replay) fn finish(self) {
        let mut loads = 0;
        let mut pointers = 0;
        for function in self.functions {
            if function.inlined {
                continue;
            }
            assert!(
                function.places.is_some() && function.published,
                "missing incoming stack evidence for owner {} machine {}",
                function.owner,
                function.machine
            );
            let count = function.places.unwrap().len();
            pointers += count;
            loads += function.parameters.len() - count;
        }
        if loads + pointers > 0 {
            eprintln!(
                "DAG x86 incoming stack formals={loads} matched_call_arguments={} pointer_formals={pointers} matched_pointers={}",
                self.matched, self.matched_pointers
            );
        }
    }
}

impl Formal {
    fn shape(&self) -> (usize, usize, String, bool) {
        let mut locations = list(field(&self.placement, "locations: "));
        let location = locations.next().unwrap();
        assert!(locations.next().is_none());
        let shape = field(&self.placement, "shape: ");
        let (offset, width, kind, signed) = if let Some(scalar) = &self.scalar {
            assert!(location.starts_with("Stack { "));
            assert_eq!(field(location, "value_byte_offset: "), "0");
            let offset = field(location, "stack_byte_offset: ")
                .parse::<usize>()
                .unwrap();
            let bytes = field(location, "byte_size: ").parse::<usize>().unwrap();
            assert!(matches!(bytes, 1 | 2 | 4 | 8));

            assert_eq!(field(shape, "class: "), "Integer");
            for key in ["byte_size: ", "alignment: "] {
                assert_eq!(field(shape, key), bytes.to_string());
                assert_eq!(field(location, key), bytes.to_string());
            }
            assert_eq!(offset % 8, 0);
            let width = bytes * 8;
            let kind = scalar.kind.replace(' ', "");
            let signed =
                kind == format!("Integer(IntegerType{{kind:Fixed(Bits({width})),sign:Signed}})");
            assert!(
                signed
                    || kind
                        == format!(
                            "Integer(IntegerType{{kind:Fixed(Bits({width})),sign:Unsigned}})"
                        ),
                "invalid incoming integer"
            );
            (offset, width, kind, signed)
        } else {
            assert!(location.starts_with("Indirect { "));
            assert_eq!(field(shape, "class: "), "BorrowedReference");
            assert_eq!(field(location, "copy_stack_byte_offset: "), "None");
            for key in ["byte_size: ", "alignment: "] {
                assert_eq!(field(location, key), field(shape, key));
            }
            let pointer = field(location, "pointer: ");
            assert!(pointer.starts_with("Stack { "));
            assert_eq!(field(pointer, "alignment: "), "8");
            let offset = field(pointer, "stack_byte_offset: ")
                .parse::<usize>()
                .unwrap();
            assert_eq!(offset % 8, 0);
            (offset, 64, String::new(), false)
        };
        (offset, width, kind, signed)
    }
    fn check(&self, input: &Input, declarations: &[&str]) -> Option<u64> {
        let (offset, width, kind, signed) = self.shape();
        let index = self.index;
        let slot = format!("Incoming{{parameter_index:{index},");
        let mut candidates = input
            .rows
            .iter()
            .enumerate()
            .filter(|(_, site)| site.kind.contains(&slot));
        let first = candidates.next().expect("missing incoming load");
        // Selection can emit an unused address before the direct frame load.
        // Only this exact, adjacent pair may name the same incoming slot.
        let address = first.1.kind.starts_with("FrameAddress{").then_some(first);
        let (position, load) = if let Some((prior, row)) = address {
            assert!(self.scalar.is_none() && row.reads.is_empty());
            assert_eq!(
                row.kind.as_ref(),
                format!(
                    "FrameAddress{{slot:Incoming{{parameter_index:{index},abi_stack_byte_offset:{offset}}},byte_offset:0}}"
                )
            );
            let next = candidates.next().expect("missing load after address");
            assert_eq!(next.0, prior + 1, "separated address and load");
            next
        } else {
            first
        };
        assert!(candidates.next().is_none(), "duplicate incoming load");
        assert_eq!(
            load.kind.as_ref(),
            format!(
                "Load{width}Frame{{slot:Incoming{{parameter_index:{index},abi_stack_byte_offset:{offset}}},byte_offset:0}}"
            ),
            "wrong incoming load"
        );
        assert!(load.reads.is_empty());
        let entry = input.flow.entry_block();
        let writer = |position: usize| {
            assert!(
                position >= input.blocks[entry] && position + 1 < input.blocks[entry + 1],
                "incoming writer outside entry"
            );
            let site = &input.rows[position];

            let [destination] = site.writes.as_slice() else {
                panic!("wrong incoming result count")
            };
            let register = &input.registers[*destination];
            assert_eq!(register.definitions, 1, "ambiguous incoming register");
            assert!(
                input.rows[input.blocks[entry]..position]
                    .iter()
                    .all(|row| !row.reads.contains(destination)),
                "incoming use before definition"
            );
            let Some(scalar) = &self.scalar else {
                assert!(
                    site.operations.is_empty(),
                    "unexpected incoming pointer provenance"
                );
                return (
                    *destination,
                    Some(super::stack::transport_place(
                        declarations[*destination],
                        *destination,
                        site.id,
                    )),
                );
            };
            assert_eq!(
                site.operations.as_ref(),
                format!("v{},", scalar.value),
                "incoming provenance"
            );
            let expected = format!(
                "{destination}~0~{kind}~InstructionResult{{instruction:SelectedInstructionId({}),source_value:ValueId({})}}~Some(FunctionParameter({index}))~None~",
                site.id, scalar.value
            );
            assert!(
                declarations[*destination].starts_with(&expected),
                "wrong incoming declaration"
            );
            (*destination, None)
        };
        let (raw, place) = writer(position);
        if let Some((prior, _)) = address {
            let (temporary, home) = writer(prior);
            assert_eq!(home, place, "wrong incoming address place");
            assert_eq!(
                input.registers[temporary].uses, 0,
                "incoming address escaped"
            );
        }
        if signed && width < 64 {
            let extension = &input.rows[position + 1];
            assert_eq!(
                extension.kind.as_ref(),
                format!("SignExtendI{width}"),
                "missing incoming sign extension"
            );
            assert_eq!(extension.reads, [raw]);
            assert_eq!(
                input.registers[raw].uses, 1,
                "unextended stack input escaped"
            );
            writer(position + 1);
        }
        place
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const KIND: &str = "Integer(IntegerType { kind: Fixed(Bits(32)), sign: Signed })";
    const PLACE: &str = "ValuePlacement { shape: ValueShape { class: Integer, byte_size: 4, alignment: 4 }, locations: [Stack { stack_byte_offset: 0, value_byte_offset: 0, byte_size: 4, alignment: 4 }] }";

    #[test]
    fn require_private_stack_transfer_in_each_stream() {
        let abi = format!(
            "0 0\tSome([ScalarAbiValue {{ value: ValueId(7), scalar_type: {KIND}, placement: {PLACE} }}])\tSome([{PLACE}])"
        );
        let arguments = format!(
            "[Scalar {{ source: AbstractResult {{ value: ValueId(12), scalar_type: {KIND} }}, placement: {PLACE} }}]"
        );
        let kind = KIND.replace(' ', "");
        let slot = "Local(Inlined{call_site:3,slot_index:0})";
        let stream = format!(
            concat!(
                "0~0~{kind}~InstructionResult{{instruction:SelectedInstructionId(0),source_value:ValueId(11)}}~Some(Node{{block:BlockId(1),node:0}})~None~;",
                "1~0~{kind}~InstructionResult{{instruction:SelectedInstructionId(1),source_value:ValueId(12)}}~Some(BlockParameter{{block:BlockId(2),position:0}})~None~;",
                "2~0~Integer(IntegerType{{kind:Fixed(Bits(64)),sign:Unsigned}})~InstructionScratch{{instruction:SelectedInstructionId(2),operand:1}}~None~None~;",
                "3~0~{kind}~InstructionResult{{instruction:SelectedInstructionId(3),source_value:ValueId(7)}}~Some(FunctionParameter(0))~None~;",
                "4~0~{kind}~InstructionResult{{instruction:SelectedInstructionId(4),source_value:ValueId(7)}}~Some(FunctionParameter(0))~None~;!",
                "MaterializeI64{{value:Signed(0)}}~~0,~;CopyI64~0,~1,~;Store32Frame{{slot:{slot},byte_offset:0}}#4:4~1,~2,~;",
                "Load32Frame{{slot:{slot},byte_offset:0}}#4:4~~3,~;SignExtendI32~3,~4,~;~4,~~;!!flow2~0;5~stop~~4~[]~[]~[]~[]~[]~[];"
            ),
            kind = kind,
            slot = slot
        );
        let check = |visit: &str, output: &str, arguments: &str| {
            let mut incoming = Incoming::default();
            incoming.declare(0, 3, &abi);
            for (text, published) in [(visit, None), (output, Some("0 0\tNone\tNone"))] {
                let input = Input::new(1, 0, "i0.8,i1.8,i2.8,i3.8,i4.8,t5,", text);
                incoming.check(0, 1, &input, text, published);
            }
            incoming.inlined(
                0,
                &[2, 3],
                &[
                    Call {
                        caller: 1,
                        target: 2,
                        site: "Operation(OperationId(8))",
                        arguments: None,
                    },
                    Call {
                        caller: 2,
                        target: 3,
                        site: "Operation(OperationId(9))",
                        arguments: Some(arguments),
                    },
                ],
            );
            incoming.finish();
        };
        check(&stream, &stream, &arguments);
        for (from, to) in [
            ("Store32Frame", "Store16Frame"),
            ("#4:4", "#4:8"),
            ("slot_index:0", "slot_index:1"),
            ("~1,~2,", "~0,~2,"),
            ("~0,~1,", "~0,~"),
            ("SignExtendI32", "ZeroExtendU32"),
            ("FunctionParameter(0)", "FunctionParameter(1)"),
            ("Signed(0)", "Signed(1)"),
            ("~4,~~", "~3,~~"),
        ] {
            let changed = stream.replacen(from, to, 1);
            assert!(
                std::panic::catch_unwind(|| check(&stream, &changed, &arguments)).is_err(),
                "{from}"
            );
            assert!(
                std::panic::catch_unwind(|| check(&changed, &stream, &arguments)).is_err(),
                "{from}"
            );
        }
        assert!(
            std::panic::catch_unwind(|| check(
                &stream,
                &stream,
                &arguments.replace("ValueId(12)", "ValueId(13)")
            ))
            .is_err()
        );
    }
    const STREAM: &str = concat!(
        "0~0~Integer(IntegerType{kind:Fixed(Bits(32)),sign:Signed})~InstructionResult{instruction:SelectedInstructionId(10),source_value:ValueId(7)}~Some(FunctionParameter(6))~None~;",
        "1~0~Integer(IntegerType{kind:Fixed(Bits(32)),sign:Signed})~InstructionResult{instruction:SelectedInstructionId(11),source_value:ValueId(7)}~Some(FunctionParameter(6))~None~;!",
        "Load32Frame{slot:Incoming{parameter_index:6,abi_stack_byte_offset:0},byte_offset:0}~~0,~v7,;SignExtendI32~0,~1,~v7,;~1,~~;!!flow2~0;12~stop~~11~[]~[]~[]~[]~[]~[];"
    );

    #[test]
    fn require_typed_stack_transport_at_both_observations() {
        let abi = format!(
            "0 0\tSome([ScalarAbiValue {{ value: ValueId(7), scalar_type: {KIND}, placement: {PLACE} }}])\tSome([r0, r1, r2, r3, r4, r5, {PLACE}])"
        );
        let arguments = format!(
            "[r0, r1, r2, r3, r4, r5, Scalar {{ source: AbstractResult {{ value: ValueId(12), scalar_type: {KIND} }}, placement: {PLACE} }}]"
        );
        let check = |visit: &str, output: &str, arguments: &str, final_abi: &str| {
            let mut incoming = Incoming::default();
            incoming.declare(1, 2, &abi);
            incoming.call(1, "Machine(MachineId(2))", arguments, 1, 0);
            for (stream, publication) in [(visit, None), (output, Some(final_abi))] {
                let input = Input::new(2, 0, "i10,i11,t12,", stream);
                incoming.check(1, 2, &input, stream, publication);
            }
            incoming.finish();
        };
        check(STREAM, STREAM, &arguments, &abi);
        for (original, replacement) in [
            ("Load32Frame", "Load64Frame"),
            ("parameter_index:6", "parameter_index:7"),
            ("stack_byte_offset:0", "stack_byte_offset:8"),
            ("byte_offset:0}", "byte_offset:4}"),
            ("SignExtendI32", "ZeroExtendU32"),
            ("SignExtendI32", ""),
            ("~1,~~;", "~0,~~;"),
            ("ValueId(7)", "ValueId(8)"),
            ("v7,", "v8,"),
            ("FunctionParameter(6)", "FunctionParameter(7)"),
            ("SelectedInstructionId(11)", "SelectedInstructionId(12)"),
        ] {
            let mutation = STREAM.replacen(original, replacement, 1);
            for (visit, output) in [(mutation.as_str(), STREAM), (STREAM, mutation.as_str())] {
                assert!(
                    std::panic::catch_unwind(|| check(visit, output, &arguments, &abi)).is_err(),
                    "{original}"
                );
            }
        }
        for mutation in [
            arguments.replace("Signed", "Unsigned"),
            arguments.replace("stack_byte_offset: 0", "stack_byte_offset: 8"),
        ] {
            assert!(std::panic::catch_unwind(|| check(STREAM, STREAM, &mutation, &abi)).is_err());
        }
        assert!(
            std::panic::catch_unwind(|| check(
                STREAM,
                STREAM,
                &arguments,
                &abi.replace("ValueId(7)", "ValueId(8)")
            ))
            .is_err()
        );
    }

    #[test]
    fn match_pointer_slots_even_without_a_scalar_store() {
        let shape = "ValueShape { class: BorrowedReference, byte_size: 24, alignment: 8 }";
        let placement = format!(
            "ValuePlacement {{ shape: {shape}, locations: [Indirect {{ pointer: Stack {{ stack_byte_offset: 0, alignment: 8 }}, copy_stack_byte_offset: None, byte_size: 24, alignment: 8 }}] }}"
        );
        let abi = format!("0 0\tSome([])\tSome([{placement}])");
        let arguments = format!(
            "[Structural {{ target: TargetStructuralArgument {{ source: StructuralHome {{ psi_operation: OperationId(3) }}, destination: {placement} }} }}]"
        );
        let site = "Operation(OperationId(9))";
        let word = "Integer(IntegerType{kind:Fixed(Bits(64)),sign:Unsigned})";
        let pointer = format!(
            "0~0~{word}~AbiTransport{{instruction:SelectedInstructionId(1),place:PlaceId(5),byte_offset:0}}~None~None~;"
        );
        let caller = format!(
            "{pointer}1~0~{word}~InstructionScratch{{instruction:SelectedInstructionId(2),operand:1}}~None~None~;!FrameAddress{{slot:Local(Structural{{operation:OperationId(3),place:PlaceId(5)}}),byte_offset:0}}#24:8~~0,~;Store64{{slot:Outgoing(OutgoingArgumentSlotId{{invocation_site:{site},argument_index:0,role:Argument}}),byte_offset:0}}#0:8:8~0,~1,~;CallUnit~~~;~~~;!"
        );
        let callee = format!(
            "{pointer}!Load64Frame{{slot:Incoming{{parameter_index:0,abi_stack_byte_offset:0}},byte_offset:0}}~~0,~;~0,~~;!!flow2~0;2~stop~~1~[]~[]~[]~[]~[]~[];"
        );
        let check = |outgoing: &str, incoming: &str, contract: &str| {
            let input = Input::new(1, 0, "i1,i2.9,i3.9,t4,", outgoing);
            let mut places = Vec::new();
            assert_eq!(
                input.check_stack(outgoing, 2, site, contract, &mut places),
                0
            );
            assert_eq!(places.len(), 1);
            assert_eq!(places[0].place, 5);
            places[0].check_origin(0, None, "");
            let mut audit = Incoming::default();
            audit.declare(1, 2, &abi);
            audit.call(1, "Machine(MachineId(2))", contract, 0, 1);
            for (stream, publication) in [(callee.as_str(), None), (incoming, Some(abi.as_str()))] {
                let input = Input::new(2, 0, "i1,t2,", stream);
                audit.check(1, 2, &input, stream, publication);
            }
            audit.finish();
        };
        check(&caller, &callee, &arguments);
        let temporary = pointer
            .replace("0~0~", "1~0~")
            .replace("InstructionId(1)", "InstructionId(0)");
        let paired = callee.replace(";!Load", &format!(
            ";{temporary}!FrameAddress{{slot:Incoming{{parameter_index:0,abi_stack_byte_offset:0}},byte_offset:0}}~~1,~;Load"
        ));
        let paired_check = |stream: &str| {
            let input = Input::new(2, 0, "i0,i1,t2,", stream);
            let mut audit = Incoming::default();
            audit.declare(1, 2, &abi);
            audit.check(1, 2, &input, stream, None);
        };
        paired_check(&paired);
        for mutation in [
            paired.replace("FrameAddress", "Load64Frame"),
            paired.replacen("abi_stack_byte_offset:0", "abi_stack_byte_offset:8", 1),
            paired.replacen("PlaceId(5)", "PlaceId(6)", 1),
            paired.replace(";~0,~~;", ";~1,~~;"),
        ] {
            assert!(std::panic::catch_unwind(|| paired_check(&mutation)).is_err());
        }
        for mutation in [
            caller.replace("OperationId(3)", "OperationId(4)"),
            caller.replace("#24:8", "#16:8"),
            caller.replace("#24:8", "#24:4"),
            caller.replace("FrameAddress", "Load64Frame"),
            caller.replace("place:PlaceId(5)})", "place:PlaceId(6)})"),
            caller.replace("#0:8:8", "#8:8:8"),
            caller.replace("~0,~1,", "~1,~1,"),
            caller.replace("Store64", "Store32Frame"),
            caller.replace("SelectedInstructionId(1)", "SelectedInstructionId(0)"),
        ] {
            assert!(std::panic::catch_unwind(|| check(&mutation, &callee, &arguments)).is_err());
        }
        for mutation in [
            callee.replace("PlaceId(5)", "PlaceId(6)"),
            callee.replace("Load64Frame", "Load32Frame"),
            callee.replace("parameter_index:0", "parameter_index:1"),
        ] {
            assert!(std::panic::catch_unwind(|| check(&caller, &mutation, &arguments)).is_err());
        }
        assert!(
            std::panic::catch_unwind(|| check(&caller, &callee, &arguments.replace("24", "32")))
                .is_err()
        );
    }
}
