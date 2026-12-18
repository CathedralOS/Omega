// Support for `bindings::flow`: verifies `edges1` incoming block-parameter
// assignments against the flat edge-access stream and marks complete parameters.
use super::super::{Register, Site, numbers};
use super::Flow;

#[derive(Default, Clone)]
struct Assignments {
    block: Option<usize>, // Target block owning this parameter register
    last_edge: usize,     // 1-based edge ordinal used to deduplicate per-edge writes
    count: usize,         // Distinct incoming edges that wrote a matching unsigned word
}

impl Flow {
    pub(in super::super) fn check_edges(
        &self,
        payload: &str,
        mut flat: &str,
        declarations: &str,
        registers: &mut [Register],
        blocks: &[usize],
        rows: &[Site],
    ) -> Vec<super::super::EdgeCopies> {
        let records = payload
            .strip_prefix("edges1;")
            .unwrap()
            .split_terminator(';')
            .collect::<Vec<_>>();
        assert_eq!(records.len(), self.successors.len());
        let identities = records
            .iter()
            .map(|record| record.split_once('~').unwrap().0.parse::<u32>().unwrap())
            .collect::<Vec<_>>();
        let mut sorted = identities.clone();
        sorted.sort_unstable();
        assert!(
            sorted.windows(2).all(|pair| pair[0] != pair[1]),
            "ambiguous block identity"
        );
        let declarations = declarations.split_terminator(';').collect::<Vec<_>>();
        let mut incoming = vec![0; records.len()];
        let mut assignments = vec![Assignments::default(); registers.len()];
        let mut ordinal = 0;
        let mut copies = Vec::with_capacity(records.len());
        for (index, record) in records.iter().enumerate() {
            let mut verified = Some(Vec::new());
            let mut fields = record.split('~').skip(1);
            assert_eq!(
                fields.next().unwrap().parse::<u32>().unwrap(),
                rows[blocks[index + 1] - 1].id,
                "edge terminator"
            );
            for &target in self.successors[index].iter().flatten() {
                ordinal += 1;
                incoming[target] += 1;
                let mut edge = fields.next().expect("missing successor").split(':');
                let selected = edge.next().unwrap().parse::<u32>().unwrap();
                assert_eq!(selected, identities[target], "edge destination");
                let source = edge.next().unwrap().parse::<u32>().unwrap();
                let size = edge.next().unwrap().parse::<usize>().unwrap();
                let (mut accesses, rest) = flat.split_at(size);
                flat = rest;
                assert!(accesses.is_empty() || accesses.ends_with(','));
                let transports = numbers(edge.next().unwrap());
                let (triples, remainder) = transports.as_chunks::<3>();
                assert!(edge.next().is_none() && remainder.is_empty());
                if !triples.is_empty() && self.successors[index][1].is_some() {
                    verified = None;
                }
                for (slot, &[argument, parameter, value]) in triples.iter().enumerate() {
                    accesses = accesses
                        .strip_prefix(&format!("u{argument},d{parameter},"))
                        .expect("edge transport disagrees with register walk");
                    let argument_type = declarations[argument].split('~').nth(2).unwrap();
                    let mut declaration = declarations[parameter].split('~').skip(3);
                    let origin = declaration.next().unwrap();
                    let binding = declaration.next().unwrap();
                    let Some(position) = binding
                        .strip_prefix(&format!(
                            "Some(BlockParameter{{block:BlockId({source}),position:"
                        ))
                        .and_then(|tail| tail.strip_suffix("})"))
                        .and_then(|number| number.parse::<usize>().ok())
                    else {
                        verified = None;
                        continue;
                    };
                    if declaration.next() != Some("None")
                        || origin
                            != format!(
                                "BlockParameter{{source_value:ValueId({value}),block:SelectedBlockId({selected}),parameter_index:{position}}}"
                            )
                    {
                        verified = None;
                        continue;
                    }
                    if position != slot
                        || registers[argument].class != 0
                        || registers[parameter].class != 0
                        || declarations[parameter].split('~').nth(2) != Some(argument_type)
                    {
                        verified = None;
                    }
                    if let Some(pairs) = &mut verified {
                        pairs.push((argument, parameter));
                    }
                    // Keep range analysis restricted to unsigned words.
                    if !registers[argument].unsigned_word || registers[argument].class != 0 {
                        continue;
                    }
                    let assignment = &mut assignments[parameter];
                    if assignment.last_edge != ordinal {
                        assignment.last_edge = ordinal;
                        assignment.block = Some(target);
                        assignment.count += 1;
                    }
                }
                if !accesses.is_empty() {
                    verified = None;
                }
            }
            copies.push(verified);
            assert!(fields.next().is_none(), "extra successor");
        }
        assert!(flat.is_empty(), "unattributed edge operands");
        // The total includes case payloads, unrelated edges and duplicates.
        // Count only distinct matching edges, so none can hide a missing write.
        for (register, assignment) in registers.iter_mut().zip(assignments) {
            if let Some(block) = assignment.block
                && block != self.entry
                && assignment.count == incoming[block]
                && assignment.count == register.edge_writes
                && register.definitions == assignment.count + 1
                && register.producer.is_none()
            {
                register.parameter_block = Some(block);
            }
        }
        copies
    }
}
