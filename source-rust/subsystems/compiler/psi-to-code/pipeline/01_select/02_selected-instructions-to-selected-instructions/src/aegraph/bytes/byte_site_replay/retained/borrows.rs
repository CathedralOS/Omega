// Support for `retained`: maps each stack-passed structural pointer back to
// its whole-place root in sealed Psi and checks intervening operations for
// elided shared leaf copies.
#[path = "borrows/interval.rs"]
mod interval;
use super::super::bindings::Pointer;
use super::super::visits::{field, list};
use super::{sealed, source};
pub(in crate::aegraph::byte_site_replay) use interval::check as check_copy_interval;
use semantic_vocabulary::{
    CallableInvocationSite, InvocationSite, MachineId, OperationId, PlaceId, StructuralPlaceKind,
};
use std::sync::Arc;
use terminal_psi::{OperationKind, TerminalMachine, TerminalModule};

#[derive(Default)]
pub(in crate::aegraph::byte_site_replay) struct Borrows(Vec<Call>);

struct Call {
    owner: usize, // Input stage serial
    caller: MachineId,
    operation: OperationId,
    target: Arc<str>,
    arguments: Arc<str>, // Full structural+scalar argument list from `DAGCONTRACT1`
    places: Vec<Pointer>, // Outgoing stack pointer transports in reverse ABI order
    signature: Arc<str>, // Caller's `DAGABI1` placement list
}

impl Borrows {
    pub(in crate::aegraph::byte_site_replay) fn record(
        &mut self,
        context: (usize, u64, &str),
        site: &str,
        target: &str,
        arguments: &str,
        places: &[Pointer],
    ) {
        if places.is_empty() {
            return;
        }
        let operation = site
            .strip_prefix("Operation(OperationId(")
            .unwrap()
            .strip_suffix("))")
            .unwrap()
            .parse()
            .unwrap();
        self.0.push(Call {
            owner: context.0,
            caller: MachineId::new(context.1).unwrap(),
            operation: OperationId::new(operation).unwrap(),
            target: target.into(),
            arguments: arguments.into(),
            places: places.into(),
            signature: context
                .2
                .split('\t')
                .nth(2)
                .unwrap()
                .strip_prefix("Some(")
                .unwrap()
                .strip_suffix(')')
                .unwrap()
                .into(),
        });
    }

    pub(in crate::aegraph::byte_site_replay) fn check(
        &self,
        psi: &source::Source,
        inventory: &sealed::Audit,
        incoming: &super::super::bindings::incoming::Incoming,
    ) {
        if self.0.is_empty() {
            return;
        }
        let (module, fingerprint) = psi.decode();

        let mut checked = 0;
        let mut copies = 0;
        let mut intervening = 0;
        let mut forwarded = 0;
        for record in &self.0 {
            let main = inventory.main(record.owner, *fingerprint);
            let caller = module.machine(record.caller).unwrap();
            let signature = list(&record.signature).collect::<Vec<_>>();
            let scalars = caller.parameters.len();
            assert_eq!(
                signature.len(),
                scalars + caller.structural_parameters.len(),
                "wrong caller arity"
            );
            for (index, placement) in signature.iter().enumerate() {
                let shape = field(placement, "shape: ");
                let locations = field(placement, "locations: ");
                assert_eq!(list(locations).count(), 1, "split caller parameter");
                if index < scalars {
                    assert_eq!(field(shape, "class: "), "Integer");
                    assert!(matches!(field(shape, "byte_size: "), "1" | "2" | "4" | "8"));
                } else {
                    assert_eq!(field(shape, "class: "), "BorrowedReference");
                    assert!(locations.starts_with("[Indirect { "));
                }
            }
            let site = InvocationSite::Operation(record.operation);
            let mut matches = main.invocations.iter().filter(|row| {
                row.caller == record.caller
                    && row.invocation.site == CallableInvocationSite::Invocation(site)
            });
            let reached = matches.next().expect("missing sealed pointer call");
            assert!(
                matches.next().is_none() && reached.targets_are_resolved(),
                "ambiguous pointer call"
            );
            source::check_site(caller, &reached.invocation, site);
            let operation = caller.operation(record.operation).unwrap();
            let call = operation
                .module_invocation()
                .expect("missing direct pointer call");
            assert_eq!(reached.selected_machines, [call.callee]);
            assert_eq!(
                record.target.as_ref(),
                format!("Machine({:?})", call.callee),
                "wrong pointer callee"
            );
            let callee = module.machine(call.callee).unwrap();
            let mut arguments =
                list(&record.arguments).filter(|argument| argument.starts_with("Structural { "));
            let mut places = record.places.iter().rev();
            assert_eq!(
                callee.structural_parameters.len(),
                call.structural_arguments.len()
            );
            for (actual, formal) in call
                .structural_arguments
                .iter()
                .zip(&callee.structural_parameters)
            {
                let argument = arguments.next().expect("missing structural argument");
                let target = field(argument, "target: ");
                let destination = field(target, "destination: ");
                if !field(destination, "locations: ").contains("pointer: Stack { ") {
                    continue;
                }
                let transport = places.next().expect("missing stack transport");
                assert_eq!(
                    incoming.pointer_place(record.owner, call.callee.get(), destination),
                    formal.place.get(),
                    "wrong Psi stack parameter"
                );
                let semantic = field(argument, "semantic: ");
                for key in ["access: ", "path: ", "place: "] {
                    assert_eq!(
                        field(semantic, key),
                        field(target, key),
                        "different structural labels"
                    );
                }
                assert_eq!(actual.access, formal.access, "wrong borrow access");
                assert_eq!(
                    field(semantic, "access: "),
                    format!("{:?}", actual.access),
                    "wrong Psi borrow access"
                );
                assert!(
                    actual.path.is_empty()
                        && field(semantic, "path: ") == "[]"
                        && field(target, "indices: ") == "[]"
                        && field(argument, "indices: ") == "[]"
                        && field(target, "source_byte_offset: ") == "0"
                        && field(target, "opened_referent: ") == "None",
                    "unsupported projected stack borrow"
                );
                assert_eq!(
                    field(target, "structural_type: "),
                    format!("{:?}", formal.structural_type)
                );
                assert_eq!(field(target, "shape: "), field(destination, "shape: "));
                let home = whole_place(module, caller, actual.place);
                assert_eq!(
                    field(semantic, "place: "),
                    format!("{home:?}"),
                    "wrong selected borrow place"
                );
                assert_eq!(
                    field(target, "root_structural_type: "),
                    format!("{:?}", caller.structural_place_type(home).unwrap())
                );
                let mut root = home;
                let origin = field(target, "source: ");
                if let Some((producer, _)) = caller.producing_operation(home) {
                    assert_eq!(
                        origin,
                        format!("StructuralHome {{ psi_operation: {:?} }}", producer.id),
                        "wrong Psi borrow producer"
                    );
                    assert_eq!(producer.result.as_structural().unwrap().place, home);
                    if let OperationKind::StructuralLeafCopy { source, path } = &producer.kind {
                        assert!(
                            path.is_empty() && field(semantic, "access: ") == "SharedBorrow",
                            "unsupported copied borrow"
                        );
                        root = whole_place(module, caller, *source);
                        assert_eq!(
                            caller.structural_place_type(root),
                            caller.structural_place_type(home)
                        );
                        let (block, offset) = reached.invocation.position;
                        let body = caller.block(&block).unwrap();
                        let prior = &body.operations[..offset as usize];
                        intervening += interval::check(module, caller, prior, producer);
                        copies += 1;
                    }
                } else if let Some(parameter) = caller.signature_structural_parameter(home) {
                    assert!(origin.starts_with("Placement("), "missing incoming borrow");
                    assert_eq!(parameter.access, actual.access);
                } else {
                    let mut literals = caller.operations().filter(|producer| {
                        matches!(
                            producer.kind,
                            OperationKind::EstablishByteSequenceLiteral { destination, .. }
                                if destination == home
                        )
                    });
                    let literal = literals.next().expect("unexplained stack pointer");
                    assert!(literals.next().is_none());
                    assert_eq!(
                        origin,
                        format!("EstablishedByteView {{ psi_operation: {:?} }}", literal.id)
                    );
                }
                assert_eq!(transport.place, root.get(), "wrong Psi stack pointer root");
                let ordinal = caller
                    .structural_parameters
                    .iter()
                    .position(|parameter| parameter.place == root);
                if let Some(index) = ordinal {
                    let placement = signature[scalars + index];
                    assert_eq!(field(placement, "shape: "), field(destination, "shape: "));
                    let expected = format!("Placement({placement})");
                    if root == home {
                        assert_eq!(origin, expected, "wrong pointer parameter placement");
                    }
                    transport.check_origin(scalars, ordinal, &expected);
                } else {
                    transport.check_origin(scalars, None, origin);
                }
                forwarded += usize::from(actual.place != root);
                checked += 1;
            }
            assert!(
                arguments.next().is_none() && places.next().is_none(),
                "extra pointer evidence"
            );
        }
        eprintln!(
            "DAG Psi stack pointer calls={} checked={checked} forwarded={forwarded} copies={copies} intervening={intervening}",
            self.0.len()
        );
    }
}

// Inspect every edge to a block parameter. A loop may carry itself, but
// it must have an independent initializer and all paths must agree.
pub(in crate::aegraph::byte_site_replay) fn whole_place(
    module: &TerminalModule,
    machine: &TerminalMachine,
    place: PlaceId,
) -> PlaceId {
    unique_root(place, |current| {
        let StructuralPlaceKind::BlockParameter { block, position } =
            machine.structural_place(current).unwrap().kind
        else {
            return None;
        };
        let parameters = &machine.block(&block).unwrap().structural_parameters;
        let index = position as usize;
        let formal = &parameters[index];
        assert_eq!(formal.place, current);
        let mut parents = Vec::new();
        for (predecessor, (edge, _, arguments)) in machine
            .blocks
            .iter()
            .flat_map(|body| {
                body.terminator
                    .successor_edge_transfers()
                    .map(move |transfer| (body, transfer))
            })
            .filter(|(_, (_, target, _))| *target == block)
        {
            assert_eq!(arguments.len(), parameters.len());
            let incoming = &arguments[index];
            assert!(incoming.path.is_empty(), "projected pointer transfer");
            assert_eq!(incoming.access, formal.access);
            assert_eq!(
                machine.structural_place_type(incoming.place),
                Some(formal.structural_type)
            );
            // A shared loop argument may be re-established by a leaf
            // copy on each back edge. Include that dependency in the
            // same initializer proof as a direct parameter transfer.
            let mut parent = incoming.place;
            if let Some((producer, _)) = machine.producing_operation(parent)
                && let OperationKind::StructuralLeafCopy { source, path } = &producer.kind
            {
                assert!(
                    path.is_empty()
                        && incoming.access == terminal_psi::StructuralAccess::SharedBorrow,
                    "unsupported copied pointer transfer"
                );
                assert_eq!(producer.result.as_structural().unwrap().place, parent);
                assert_eq!(
                    machine.structural_place_type(*source),
                    Some(formal.structural_type)
                );
                let mut rosters = predecessor
                    .terminator
                    .cleanup_rosters()
                    .filter(|(identity, _)| *identity == edge);
                let (_, actions) = rosters.next().expect("missing copy edge cleanup roster");
                assert!(
                    rosters.next().is_none() && interval::safe_cleanup(actions, parent),
                    "unproved cleanup after shared copy"
                );
                interval::check(module, machine, &predecessor.operations, producer);
                parent = *source;
            }
            parents.push(parent);
        }
        Some(parents)
    })
    .unwrap_or_else(|| {
        panic!(
            "ambiguous or uninitialized pointer {:?} in {:?}",
            place, machine.id
        )
    })
}

fn unique_root(
    place: PlaceId,
    parents: impl Fn(PlaceId) -> Option<Vec<PlaceId>>,
) -> Option<PlaceId> {
    let mut reachable = vec![place];
    let mut transfers = Vec::new();
    let mut root = None;
    let mut cursor = 0;
    while cursor < reachable.len() {
        let current = reachable[cursor];
        cursor += 1;
        if let Some(inputs) = parents(current) {
            for input in inputs {
                if !reachable.contains(&input) {
                    reachable.push(input);
                }
                transfers.push((input, current));
            }
        } else if root.replace(current).is_some() {
            return None;
        }
    }
    let mut initialized = vec![root?];
    let mut cursor = 0;
    while cursor < initialized.len() {
        for &(source, destination) in &transfers {
            if source == initialized[cursor] && !initialized.contains(&destination) {
                initialized.push(destination);
            }
        }
        cursor += 1;
    }
    (initialized.len() == reachable.len()).then_some(root?)
}

#[test]
fn every_pointer_path_needs_the_same_initializer() {
    let [start, left, right, source, other] =
        [1, 2, 3, 4, 5].map(|number| PlaceId::new(number).unwrap());
    let resolve = |back: Vec<PlaceId>| {
        unique_root(start, |place| {
            if place == start {
                Some(vec![left, right])
            } else if place == left {
                Some(vec![source])
            } else if place == right {
                Some(back.clone())
            } else {
                None
            }
        })
    };
    assert_eq!(resolve(vec![source, start]), Some(source));
    assert_eq!(resolve(vec![left]), Some(source));
    assert_eq!(resolve(vec![source, other]), None);
    assert_eq!(resolve(vec![right]), None);
    assert_eq!(resolve(vec![]), None);
}
