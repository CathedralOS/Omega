// Support for `bindings::incoming`: verifies stack-passed structural pointers
// that were eliminated by inlining between two register transfers, walking
// selected `CopyI64` chains back to their incoming `Load64Frame`.
use super::super::super::{retained, sealed};
use super::{Call, Incoming, Input, field, list};
use semantic_vocabulary::{
    CallableInvocationSite, InvocationSite, MachineId, OperationId, PlaceId,
};
use terminal_psi::{TerminalModule, execution::callable_reach::ReachableCallableInvocations};

type Key = (usize, u64, u32); // `(serial, machine, call_instruction_id)`
pub(in crate::aegraph::byte_site_replay) struct Route<'a> {
    pub(in crate::aegraph::byte_site_replay) visit: Key,
    pub(in crate::aegraph::byte_site_replay) publication: Key,
    pub(in crate::aegraph::byte_site_replay) site: &'a str,
    pub(in crate::aegraph::byte_site_replay) path: &'a [(u64, u64)], // `(callee_machine, operation)` hops
}
#[derive(Debug, PartialEq)]
pub(super) struct Chain {
    key: Key,
    index: usize,     // Call operand index receiving the forwarded pointer
    operation: u64,   // Outer call `OperationId` shared by the copy chain
    root: usize,      // Incoming stack `parameter_index` at the chain's start
    places: Vec<u64>, // `PlaceId`s from root load to call argument in forward order
}

fn chain(
    input: &Input,
    declarations: &[&str],
    machine: u64,
    position: usize,
    index: usize,
) -> Option<Chain> {
    let call = &input.rows[position];
    let mut source = call.reads[index];
    let mut consumer = position;
    let mut places = Vec::new();
    let block = |position| input.blocks.partition_point(|&start| start <= position) - 1;
    loop {
        let register = &input.registers[source];
        let writer = register.producer?;
        if register.definitions != 1
            || writer + 1 >= input.blocks[block(writer) + 1]
            || !(if block(writer) == block(consumer) {
                writer < consumer
            } else {
                input.flow.dominates(block(writer), block(consumer))
            })
        {
            return None;
        }
        let row = &input.rows[writer];
        if !declarations[source].contains("~AbiTransport{")
            || !declarations[source].ends_with(",byte_offset:0}~None~None~")
        {
            return None;
        }
        let place = super::super::stack::transport_place(declarations[source], source, row.id);
        places.push(place);
        if let Some(slot) = row
            .kind
            .strip_prefix("Load64Frame{slot:Incoming{parameter_index:")
        {
            // The incoming formal audit checks the complete opcode, geometry,
            // register declaration and entry block of this same load.
            let root = slot.split_once(',')?.0.parse::<usize>().ok()?;
            let offset = root
                .checked_sub(super::super::super::visits::X86_ARGUMENTS.len())?
                .checked_mul(8)?;
            if row.kind.as_ref()
                != format!(
                    "Load64Frame{{slot:Incoming{{parameter_index:{root},abi_stack_byte_offset:{offset}}},byte_offset:0}}"
                )
            {
                return None;
            }
            places.reverse();
            return Some(Chain {
                key: (input.serial, machine, call.id),
                index,
                operation: call.operations.strip_suffix(',')?.parse().ok()?,
                root,
                places,
            });
        }
        let [prior] = row.reads.as_slice() else {
            return None;
        };
        if row.kind.as_ref() != "CopyI64"
            || row.operations != call.operations
            || register.uses != 1
            || places.len() > input.rows.len()
        {
            return None;
        }
        consumer = writer;
        source = *prior;
    }
}

pub(super) fn observe(chains: &mut Vec<Chain>, machine: u64, input: &Input, stream: &str) {
    let declarations = stream
        .split_once('!')
        .unwrap()
        .0
        .split_terminator(';')
        .collect::<Vec<_>>();
    for (position, call) in input.rows.iter().enumerate() {
        if call.kind.starts_with("CallUnit{target:Machine(") {
            for index in 0..call.reads.len() {
                if let Some(chain) = chain(input, &declarations, machine, position, index) {
                    chains.push(chain);
                }
            }
        }
    }
}

struct Graph<'a> {
    module: &'a TerminalModule,
    main: &'a ReachableCallableInvocations,
    calls: &'a [Call<'a>],
    removed: &'a [u64],
}

struct Parameter {
    index: usize,
    place: PlaceId,
    placement: std::sync::Arc<str>,
}

impl Graph<'_> {
    // Follow a formal back across one typed invocation. Both placement
    // labels must name the same whole borrow as the sealed module.
    fn parent(&self, edge: &Call<'_>, child: &Parameter) -> Parameter {
        let caller = self
            .module
            .machine(MachineId::new(edge.caller).unwrap())
            .unwrap();
        let callee = self
            .module
            .machine(MachineId::new(edge.target).unwrap())
            .unwrap();
        let operation = OperationId::new(edge.operation()).unwrap();
        let site = InvocationSite::Operation(operation);
        let mut matches = self.main.invocations.iter().filter(|row| {
            row.caller == caller.id
                && row.invocation.site == CallableInvocationSite::Invocation(site)
        });
        let reached = matches.next().expect("missing sealed inline invocation");
        assert!(matches.next().is_none() && reached.targets_are_resolved());
        retained::check_site(caller, &reached.invocation, site);
        let call = caller
            .operation(operation)
            .unwrap()
            .module_invocation()
            .unwrap();
        assert_eq!(reached.selected_machines, [call.callee]);
        assert_eq!(call.callee, callee.id);
        let ordinal = child.index.checked_sub(callee.parameters.len()).unwrap();
        let formal = &callee.structural_parameters[ordinal];
        assert_eq!(child.place, formal.place);
        let actual = &call.structural_arguments[ordinal];
        let home = retained::whole_place(self.module, caller, actual.place);
        let parameter = caller
            .structural_parameters
            .iter()
            .position(|formal| formal.place == home)
            .expect("non-parameter pointer origin");
        let parent = &caller.structural_parameters[parameter];
        assert_eq!(parent.access, actual.access);
        assert_eq!(formal.access, actual.access);
        assert_eq!(parent.structural_type, formal.structural_type);
        let arguments =
            list(edge.arguments.expect("missing inline structural arguments")).collect::<Vec<_>>();
        assert_eq!(
            arguments.len(),
            callee.parameters.len() + callee.structural_parameters.len()
        );
        let argument = arguments[child.index];
        assert!(argument.starts_with("Structural { "));
        let semantic = field(argument, "semantic: ");
        let target = field(argument, "target: ");
        for label in [semantic, target] {
            assert_eq!(
                field(label, "place: "),
                format!("{home:?}"),
                "wrong inline pointer place"
            );
            assert_eq!(field(label, "access: "), format!("{:?}", actual.access));
            assert_eq!(field(label, "path: "), "[]");
        }
        assert!(actual.path.is_empty());
        for key in ["structural_type: ", "root_structural_type: "] {
            assert_eq!(field(target, key), format!("{:?}", formal.structural_type));
        }
        assert_eq!(field(argument, "indices: "), "[]");
        for (key, value) in [
            ("indices: ", "[]"),
            ("opened_referent: ", "None"),
            ("source_byte_offset: ", "0"),
            ("fixed_array_length: ", "None"),
            ("element_stride: ", "None"),
        ] {
            assert_eq!(field(target, key), value);
        }
        assert_eq!(
            field(target, "destination: "),
            child.placement.as_ref(),
            "wrong inline pointer destination"
        );
        let placement = field(target, "source: ")
            .strip_prefix("Placement(")
            .unwrap()
            .strip_suffix(')')
            .unwrap();
        for item in [placement, &child.placement] {
            let shape = field(item, "shape: ");
            assert_eq!(field(target, "shape: "), shape);
            assert_eq!(field(shape, "class: "), "BorrowedReference");
            let mut locations = list(field(item, "locations: "));
            let location = locations.next().unwrap();
            assert!(locations.next().is_none() && location.starts_with("Indirect { "));
            assert_eq!(field(location, "copy_stack_byte_offset: "), "None");
            for key in ["byte_size: ", "alignment: "] {
                assert_eq!(field(location, key), field(shape, key));
            }
        }
        Parameter {
            index: caller.parameters.len() + parameter,
            place: home,
            placement: placement.into(),
        }
    }
}

impl Parameter {
    fn register(&self) {
        let location = list(field(&self.placement, "locations: ")).next().unwrap();
        let name = super::super::super::visits::X86_ARGUMENTS[self.index].0;
        assert_eq!(
            field(location, "pointer: "),
            format!("Register({name})"),
            "wrong forwarded register"
        );
    }
}

impl<'a> Graph<'a> {
    // Each omitted caller must have exactly one forwarding site for this
    // parameter. Derive it from Psi even if no selected call survived.
    fn next(&self, machine: u64, parameter: &Parameter) -> (&'a Call<'a>, Parameter) {
        let caller = self
            .module
            .machine(MachineId::new(machine).unwrap())
            .unwrap();
        let mut found = None;
        for operation in caller.operations() {
            let Some(call) = operation.module_invocation() else {
                continue;
            };
            for (ordinal, argument) in call.structural_arguments.iter().enumerate() {
                if retained::whole_place(self.module, caller, argument.place) == parameter.place {
                    assert!(
                        found
                            .replace((operation.id, ordinal, call.callee))
                            .is_none(),
                        "ambiguous pointer forwarding"
                    );
                }
            }
        }
        let (operation, ordinal, target) = found.expect("missing pointer forwarding");
        let edge = self
            .calls
            .iter()
            .find(|edge| edge.caller == machine && edge.site == format!("Operation({operation:?})"))
            .expect("missing original forwarding call");
        let callee = self.module.machine(target).unwrap();
        let index = callee.parameters.len() + ordinal;
        let argument = list(edge.arguments.unwrap()).nth(index).unwrap();
        let placement = field(field(argument, "target: "), "destination: ");
        let child = Parameter {
            index,
            place: callee.structural_parameters[ordinal].place,
            placement: placement.into(),
        };
        child.register();
        let parent = self.parent(edge, &child);
        assert_eq!(
            (parent.place, parent.index, &parent.placement),
            (parameter.place, parameter.index, &parameter.placement),
            "broken inline pointer link"
        );
        (edge, child)
    }

    fn suffix(
        &self,
        mut machine: u64,
        mut parameter: Parameter,
    ) -> (Vec<(u64, u64)>, Vec<u64>, usize) {
        let mut path = Vec::new();
        let mut places = Vec::new();
        loop {
            let (edge, child) = self.next(machine, &parameter);
            path.push((machine, edge.operation()));
            places.push(parameter.place.get());
            if self.removed.binary_search(&edge.target).is_err() {
                return (path, places, child.index);
            }
            machine = edge.target;
            parameter = child;
        }
    }
}

impl Incoming {
    pub(in crate::aegraph::byte_site_replay) fn forwarded(
        &mut self,
        owner: usize,
        removed: &[u64],
        calls: &[Call<'_>],
        routes: &[Route<'_>],
        psi: &retained::Source,
        sealed: &sealed::Audit,
    ) {
        let mut formals = 0;
        let mut copies = 0;
        let mut links = 0;
        let mut verified = Vec::new();
        let mut consumed = vec![false; self.chains.len()];
        for (position, function) in self.functions.iter().enumerate().filter(|(_, row)| {
            row.owner == owner && removed.binary_search(&row.machine).is_ok() && !row.inlined
        }) {
            assert!(!function.published && function.places.is_none());
            let prior = formals;
            let (module, fingerprint) = psi.decode();
            let graph = Graph {
                module,
                main: sealed.main(owner, *fingerprint),
                calls,
                removed,
            };
            let callee = module
                .machine(MachineId::new(function.machine).unwrap())
                .unwrap();
            for formal in function
                .parameters
                .iter()
                .filter(|parameter| parameter.scalar.is_none())
            {
                let (offset, _, _, _) = formal.shape();
                assert_eq!(
                    formal.index,
                    super::super::super::visits::X86_ARGUMENTS.len() + offset / 8
                );
                let place = callee.structural_parameters
                    [formal.index.checked_sub(callee.parameters.len()).unwrap()]
                .place;
                let child = || Parameter {
                    index: formal.index,
                    place,
                    placement: formal.placement.clone(),
                };
                let (suffix, tail, index) = graph.suffix(function.machine, child());
                let mut pending = vec![(function.machine, child(), Vec::new(), Vec::new())];
                let before = copies;
                while let Some((machine, parameter, path, places)) = pending.pop() {
                    let mut parents = 0;
                    for edge in calls.iter().filter(|edge| edge.target == machine) {
                        parents += 1;
                        let parent = graph.parent(edge, &parameter);
                        let operation = edge.operation();
                        if removed.binary_search(&edge.caller).is_ok() {
                            parent.register();
                            let mut prefix = path.clone();
                            prefix.push((edge.caller, operation));
                            let mut expected = places.clone();
                            expected.push(parent.place.get());
                            pending.push((edge.caller, parent, prefix, expected));
                            assert!(pending.len() <= routes.len(), "missing pointer routes");
                            continue;
                        }
                        let mut expected_path = path.iter().rev().copied().collect::<Vec<_>>();
                        expected_path.extend_from_slice(&suffix);
                        let mut matching = routes.iter().filter(|route| {
                            route.visit.1 == edge.caller
                                && route.site == edge.site
                                && route.path == expected_path
                        });
                        let route = matching.next().expect("missing forwarded call path");
                        assert!(matching.next().is_none(), "duplicate forwarded path");
                        assert_eq!(
                            self.pointer_place(owner, edge.caller, &parent.placement),
                            parent.place.get(),
                            "wrong root pointer"
                        );
                        let mut expected = vec![parent.place.get()];
                        expected.extend(places.iter().rev().copied());
                        expected.extend_from_slice(&tail);
                        for key in [route.visit, route.publication] {
                            let mut matches = self
                                .chains
                                .iter()
                                .enumerate()
                                .filter(|(_, chain)| chain.key == key && chain.index == index);
                            let (identity, chain) =
                                matches.next().expect("missing forwarded pointer chain");
                            assert!(!consumed[identity], "reused forwarded pointer chain");
                            consumed[identity] = true;
                            assert!(matches.next().is_none());
                            assert_eq!(
                                (chain.operation, chain.root, &chain.places),
                                (operation, parent.index, &expected),
                                "wrong forwarded pointer chain"
                            );
                        }
                        copies += 1;
                        links += expected.len() - 1;
                    }
                    assert!(parents > 0, "missing pointer caller");
                }
                assert!(copies > before, "missing pointer expansions");
                formals += 1;
            }
            assert!(formals > prior, "missing inline pointer formal");
            verified.push(position);
        }
        for position in verified {
            self.functions[position].inlined = true;
        }
        if formals > 0 {
            eprintln!("DAG inline stack pointers={formals} copies={copies} links={links}");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn stream() -> String {
        let mut stream = String::new();
        for (register, place) in [2, 3, 3, 1].into_iter().enumerate() {
            stream.push_str(&format!("{register}~0~Integer(IntegerType{{kind:Fixed(Bits(64)),sign:Unsigned}})~AbiTransport{{instruction:SelectedInstructionId({register}),place:PlaceId({place}),byte_offset:0}}~None~None~;"));
        }
        stream.push_str(concat!(
            "!Load64Frame{slot:Incoming{parameter_index:7,abi_stack_byte_offset:8},byte_offset:0}~~0,~;",
            "CopyI64~0,~1,~;CopyI64~1,~2,~;CopyI64~2,~3,~;",
            "CallUnit{target:Machine(MachineId(9))}~3,~~;~~~;!!flow2~0;5~stop~~4~[]~[]~[]~[]~[]~[];"
        ));
        stream
    }
    #[test]
    fn inline_pointer_tracks_each_writer_to_the_correct_stack_load() {
        let check = |text: &str, roster: &str| {
            let input = Input::new(7, 0, roster, text);
            let mut chains = Vec::new();
            observe(&mut chains, 4, &input, text);
            chains
                == [Chain {
                    key: (7, 4, 4),
                    index: 0,
                    operation: 11,
                    root: 7,
                    places: vec![2, 3, 3, 1],
                }]
        };
        let roster = "i0,i1.11,i2.11,i3.11,i4.11,t5,";
        let original = stream();
        assert!(check(&original, roster));
        for (from, to) in [
            ("CopyI64~1,", "CopyI64~0,"),
            ("CopyI64~1,", "CopyI64~3,"),
            ("CopyI64~1,", "SignExtendI32~1,"),
            ("PlaceId(3)", "PlaceId(1)"),
            ("parameter_index:7", "parameter_index:8"),
            ("~~~;!!", "~2,~~;!!"),
            ("CopyI64~2,~3,", "CopyI64~2,~2,"),
        ] {
            assert!(!check(&original.replacen(from, to, 1), roster), "{from}");
        }
        assert!(!check(&original, &roster.replace("i2.11", "i2.12")));
    }
}
