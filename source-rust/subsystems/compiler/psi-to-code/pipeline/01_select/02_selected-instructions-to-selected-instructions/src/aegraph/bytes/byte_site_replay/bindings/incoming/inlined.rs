// Support for `bindings::incoming`: verifies direct scalar stack-formal
// transfers routed through private `Local(Inlined{..})` slots after inlining,
// comparing visit and published streams independently of register renumbering.
use super::{Incoming, Input, field, list};
use std::sync::Arc;

pub(in crate::aegraph::byte_site_replay) struct Call<'a> {
    pub(in crate::aegraph::byte_site_replay) caller: u64,
    pub(in crate::aegraph::byte_site_replay) target: u64,
    pub(in crate::aegraph::byte_site_replay) site: &'a str,
    pub(in crate::aegraph::byte_site_replay) arguments: Option<&'a str>,
}

#[derive(Debug, PartialEq)]
struct Evidence {
    slot: Arc<str>,         // `Local(Inlined{call_site:..,slot_index:..})`
    kind: Arc<str>,         // Compact fixed-width integer type spelling
    actual: u64,            // Caller `ValueId` stored into `slot`
    formal: u64,            // Callee formal `ValueId` loaded from `slot`
    index: usize,           // Callee `FunctionParameter(index)`
    origin: Arc<str>,       // Block-parameter provenance of `actual`
    writers: Vec<Arc<str>>, // Reaching per-block copy sources feeding `actual`
}

pub(super) struct Transfer {
    owner: usize,
    machine: u64,
    operation: u64,
    published: bool, // False for visit stream, true for published stream
    evidence: Evidence,
}

const WORD: &str = "Integer(IntegerType{kind:Fixed(Bits(64)),sign:Unsigned})";

fn result<'a>(
    declaration: &'a str,
    register: usize,
    instruction: u32,
    kind: &str,
) -> Option<(u64, &'a str)> {
    let tail=declaration.strip_prefix(&format!("{register}~0~{kind}~InstructionResult{{instruction:SelectedInstructionId({instruction}),source_value:ValueId("))?;
    let (value, origin) = tail.split_once(")}~")?;
    Some((value.parse().ok()?, origin.strip_suffix("~None~")?))
}

// Check the copies feeding a merged argument. Retain the immediate sources
// so a change on either branch cannot hide behind the last writer's ID.
fn sources(
    input: &Input,
    declarations: &[&str],
    store: usize,
    source: usize,
) -> Option<Vec<Arc<str>>> {
    let block_of = |row| input.blocks.partition_point(|&start| start <= row) - 1;
    let mut blocks = Vec::new();
    let mut writers = Vec::new();
    for (position, row) in input
        .rows
        .iter()
        .enumerate()
        .filter(|(_, row)| row.writes.contains(&source))
    {
        let [from] = row.reads.as_slice() else {
            return None;
        };
        let block = block_of(position);
        if row.kind.as_ref() != "CopyI64"
            || row.writes != [source]
            || row.operations != input.rows[store].operations
            || position + 1 >= input.blocks[block + 1]
            || (block == block_of(store) && position >= store)
            || blocks.last() == Some(&block)
        {
            return None;
        }
        let register = &input.registers[*from];
        let producer = register.producer?;
        let definition = &input.rows[producer];
        if register.definitions != 1
            || producer >= position
            || block_of(producer) != block
            || definition.operations != row.operations
        {
            return None;
        }
        let kind = declarations[*from].split('~').nth(2)?;
        let (value, origin) = result(declarations[*from], *from, definition.id, kind)?;
        writers.push(Arc::from(format!(
            "{block}:{kind}:{value}:{origin}:{}",
            definition.kind
        )));
        blocks.push(block);
    }
    (writers.len() == input.registers[source].definitions
        && input.flow.covered_by(&blocks, block_of(store)))
    .then_some(writers)
}

fn transfer(input: &Input, declarations: &[&str], store: usize, slot: &str) -> Option<Evidence> {
    let (call_site, slot_index) = slot
        .strip_prefix("Local(Inlined{call_site:")?
        .strip_suffix("})")?
        .split_once(",slot_index:")?;
    for field in [call_site, slot_index] {
        if field.parse::<usize>().ok()?.to_string() != field {
            return None;
        }
    }
    let row = &input.rows[store];
    let [source] = row.reads.as_slice() else {
        return None;
    };
    let [scratch] = row.writes.as_slice() else {
        return None;
    };
    let unique = |register: usize| input.registers[register].definitions == 1;
    if !unique(*scratch)
        || input.registers[*scratch].uses != 0
        || declarations[*scratch]
            != format!(
                "{scratch}~0~{WORD}~InstructionScratch{{instruction:SelectedInstructionId({}),operand:1}}~None~None~",
                row.id
            )
    {
        return None;
    }
    let kind = declarations[*source].split('~').nth(2)?;
    let (bits, sign) = kind
        .strip_prefix("Integer(IntegerType{kind:Fixed(Bits(")?
        .split_once(")),sign:")?;
    let bytes = match bits {
        "8" => 1,
        "16" => 2,
        "32" => 4,
        _ => return None,
    };
    let suffix = format!("{{slot:{slot},byte_offset:0}}#{bytes}:{bytes}");
    if row.kind.as_ref() != format!("Store{bits}Frame{suffix}")
        || !matches!(sign, "Signed})" | "Unsigned})")
    {
        return None;
    }
    let last = input.registers[*source].producer?;
    let (actual, origin) = result(declarations[*source], *source, input.rows[last].id, kind)?;
    if !origin.starts_with("Some(BlockParameter{") {
        return None;
    }
    let writers = sources(input, declarations, store, *source)?;
    let mut accesses = input
        .rows
        .iter()
        .enumerate()
        .filter(|(_, site)| site.kind.contains(slot));
    let mut next = |position: usize| -> Option<(usize, Option<(usize, u32)>)> {
        let (mut index, mut site) = accesses.next()?;
        let mut address_site = None;
        if site.kind.as_ref() == format!("FrameAddress{suffix}") {
            let [address] = site.writes.as_slice() else {
                return None;
            };
            if site.operations != row.operations
                || !site.reads.is_empty()
                || !unique(*address)
                || input.registers[*address].uses != 0
            {
                return None;
            }
            address_site = Some((*address, site.id));
            let adjacent = index + 1;
            (index, site) = accesses.next()?;
            if index != adjacent {
                return None;
            }
        }
        (site.operations == row.operations && index >= position).then_some((index, address_site))
    };
    let (write, write_address) = next(0)?;
    if write != store {
        return None;
    }
    let (load, read_address) = next(store + 1)?;
    if accesses.next().is_some() {
        return None;
    }
    let end = input.blocks[input.blocks.partition_point(|&start| start <= store)];
    let reader = &input.rows[load];
    let [raw] = reader.writes.as_slice() else {
        return None;
    };
    if load + 1 >= end
        || !reader.reads.is_empty()
        || reader.kind.as_ref() != format!("Load{bits}Frame{suffix}")
        || !unique(*raw)
    {
        return None;
    }
    let (formal, parameter) = result(declarations[*raw], *raw, reader.id, kind)?;
    for (address, value, provenance) in [
        (write_address, actual, origin),
        (read_address, formal, parameter),
    ] {
        if let Some((register, instruction)) = address
            && declarations[register]
                != format!(
                    "{register}~0~{WORD}~ScalarAbiAddress{{instruction:SelectedInstructionId({instruction}),source_value:ValueId({value})}}~{provenance}~None~"
                )
        {
            return None;
        }
    }
    let index = parameter
        .strip_prefix("Some(FunctionParameter(")?
        .strip_suffix("))")?
        .parse()
        .ok()?;
    if sign == "Signed})" {
        let extension = input.rows.get(load + 1)?;
        let [destination] = extension.writes.as_slice() else {
            return None;
        };
        if load + 2 >= end
            || extension.kind.as_ref() != format!("SignExtendI{bits}")
            || extension.operations != row.operations
            || extension.reads != [*raw]
            || input.registers[*raw].uses != 1
            || !unique(*destination)
            || result(declarations[*destination], *destination, extension.id, kind)?
                != (formal, parameter)
        {
            return None;
        }
    }
    Some(Evidence {
        slot: slot.into(),
        kind: kind.into(),
        actual,
        formal,
        index,
        origin: origin.into(),
        writers,
    })
}

pub(super) fn observe(
    copies: &mut Vec<Transfer>,
    owner: usize,
    machine: u64,
    input: &Input,
    stream: &str,
    published: bool,
) {
    let declarations = stream
        .split_once('!')
        .unwrap()
        .0
        .split_terminator(';')
        .collect::<Vec<_>>();
    for (store, row) in input.rows.iter().enumerate() {
        if !row.kind.starts_with("Store") {
            continue;
        }
        let Some((_, tail)) = row.kind.split_once("{slot:") else {
            continue;
        };
        let Some((slot, _)) = tail.split_once(",byte_offset:") else {
            continue;
        };
        if !slot.starts_with("Local(Inlined{") {
            continue;
        }
        if let Some(operation) = row
            .operations
            .strip_suffix(',')
            .and_then(|value| value.parse().ok())
            && let Some(evidence) = transfer(input, &declarations, store, slot)
        {
            copies.push(Transfer {
                owner,
                machine,
                operation,
                published,
                evidence,
            });
        }
    }
}

impl Call<'_> {
    pub(super) fn operation(&self) -> u64 {
        self.site
            .strip_prefix("Operation(OperationId(")
            .and_then(|id| id.strip_suffix("))"))
            .expect("unsupported inline root")
            .parse()
            .unwrap()
    }
}

impl Incoming {
    // Body liveness has already ruled out cycles among removed machines.
    // Enumerate paths, not just callers. Each path needs its own private transfer.
    pub(in crate::aegraph::byte_site_replay) fn inlined(
        &mut self,
        owner: usize,
        removed: &[u64],
        calls: &[Call<'_>],
    ) {
        let mut formals = 0;
        let mut copies = 0;
        let mut consumed = vec![false; self.copies.len()];
        for function in self.functions.iter_mut().filter(|function| {
            function.owner == owner && removed.binary_search(&function.machine).is_ok()
        }) {
            assert!(!function.published && function.places.is_none());
            for parameter in &function.parameters {
                let Some(scalar) = &parameter.scalar else {
                    continue;
                };
                let (_, _, kind, _) = parameter.shape();
                let before = copies;
                for call in calls.iter().filter(|call| call.target == function.machine) {
                    let argument = list(call.arguments.expect("missing inline arguments"))
                        .nth(parameter.index)
                        .unwrap();
                    assert!(argument.starts_with("Scalar { "));
                    assert_eq!(
                        field(argument, "placement: "),
                        parameter.placement.as_ref(),
                        "inline placement mismatch"
                    );
                    let source = field(argument, "source: ");
                    assert!(source.starts_with("AbstractResult { "));
                    assert_eq!(
                        field(source, "scalar_type: "),
                        scalar.kind.as_ref(),
                        "inline scalar type mismatch"
                    );
                    let actual = field(source, "value: ")
                        .strip_prefix("ValueId(")
                        .unwrap()
                        .strip_suffix(')')
                        .unwrap()
                        .parse::<u64>()
                        .unwrap();
                    assert!(actual > 0);
                    let mut pending = vec![call];
                    while let Some(edge) = pending.pop() {
                        let machine = edge.caller;
                        let operation = edge.operation();
                        if removed.binary_search(&machine).is_ok() {
                            let count = pending.len();
                            pending.extend(calls.iter().filter(|prior| prior.target == machine));
                            assert!(
                                pending.len() > count && pending.len() <= self.copies.len(),
                                "missing inline expansion"
                            );
                            continue;
                        }
                        let mut pair = None;
                        for published in [false, true] {
                            let mut matches = self.copies.iter().enumerate().filter(|(_, copy)| {
                                let proof = &copy.evidence;
                                (copy.owner, copy.machine, copy.operation, copy.published)
                                    == (owner, machine, operation, published)
                                    && proof.index == parameter.index
                            });
                            let (position,copy)=matches.next().unwrap_or_else(||{
                                panic!("missing inline transfer in machine {machine} operation {operation} published={published}")
                            });
                            let proof = &copy.evidence;
                            assert_eq!(
                                (proof.formal, proof.actual, proof.kind.as_ref()),
                                (scalar.value, actual, kind.as_str()),
                                "wrong inline values"
                            );
                            assert!(
                                matches.next().is_none() && !consumed[position],
                                "ambiguous inline transfer"
                            );
                            consumed[position] = true;
                            if let Some(prior) = pair {
                                assert_eq!(prior, &copy.evidence, "changed inline transfer");
                            }
                            pair = Some(&copy.evidence);
                        }
                        copies += 1;
                    }
                }
                assert!(copies > before, "missing scalar callers");
                formals += 1;
            }
            if function
                .parameters
                .iter()
                .all(|parameter| parameter.scalar.is_some())
            {
                function.inlined = true;
            }
        }
        if formals != 0 {
            eprintln!("DAG inline scalar stack formals={formals} copies={copies}");
        }
    }
}
