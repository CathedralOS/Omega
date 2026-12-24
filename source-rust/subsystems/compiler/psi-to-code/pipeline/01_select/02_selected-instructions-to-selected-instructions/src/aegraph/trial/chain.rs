// Detects tied copy-chain proposals in `dag-trial` mode so the emitted image
// can decide whether shortening a source lifetime pays off.
use super::{Arc, GraphComparison, Mutex, Observation, SelectedInstruction, Trial};
use crate::aegraph::SelectedInstructionKind;

const LIMIT: usize = 8;

fn copy(row: &SelectedInstruction) -> Option<(u32, u32)> {
    match (row.kind, row.operands.as_slice()) {
        (SelectedInstructionKind::CopyI64, [source, destination]) => {
            Some((source.virtual_register.0, destination.virtual_register.0))
        }
        _ => None,
    }
}

pub(super) fn matches(input: &[SelectedInstruction], output: &[SelectedInstruction]) -> bool {
    if !(2..=4).contains(&input.len()) || input.len() != output.len() {
        return false;
    }
    input.iter().filter_map(copy).any(|(source, first)| {
        output
            .iter()
            .filter_map(copy)
            .any(|edge| edge == (source, first))
            && input.iter().filter_map(copy).any(|(other, second)| {
                source == other
                    && first != second
                    && output
                        .iter()
                        .filter_map(copy)
                        .any(|edge| edge == (first, second))
            })
    })
}

#[derive(Debug, Default)]
pub(super) struct Chains(Vec<(u64, usize, usize, Arc<str>)>); // Sorted `(machine, block, start, key)` tuples, capped at 2 regions per first `LIMIT` machines.

impl Chains {
    pub(super) fn consider(&mut self, key: &str) {
        let mut fields = key.split('.');
        let (Some(machine), Some(block), Some(start)) = (
            fields.next().and_then(|field| field.parse().ok()),
            fields.next().and_then(|field| field.parse().ok()),
            fields.next().and_then(|field| field.parse().ok()),
        ) else {
            return;
        };
        if block == 0 {
            return;
        }
        if self.0.iter().any(|row| {
            row.0 == machine && row.1 == block && row.2 == start && row.3.as_ref() == key
        }) {
            return;
        }
        if self.0.len() == LIMIT * 2 {
            let cutoff = &self.0[LIMIT * 2 - 1];
            if (machine, block, start, key) >= (cutoff.0, cutoff.1, cutoff.2, cutoff.3.as_ref()) {
                return;
            }
        }
        self.0.push((machine, block, start, Arc::from(key)));
        self.0.sort_unstable();
        // Retain the first two distinct regions for each of the first
        // LIMIT machines. Later arrivals can only tighten either cutoff.
        self.0.dedup();
        let mut previous = None;
        let mut machines = 0;
        let mut regions = 0;
        self.0.retain(|row| {
            if previous != Some(row.0) {
                previous = Some(row.0);
                machines += 1;
                regions = 0;
            }
            regions += 1;
            machines <= LIMIT && regions <= 2
        });
    }

    pub(super) fn keys(&self) -> Vec<String> {
        self.0
            .chunk_by(|left, right| left.0 == right.0)
            .map(|regions| regions[0].3.as_ref().to_owned())
            .collect()
    }

    pub(super) fn extended(&self) -> Vec<String> {
        let mut keys = self.keys();
        let spare = LIMIT - keys.len();
        if spare == 0 || self.0.len() == keys.len() {
            return Vec::new();
        }
        keys.extend(
            self.0
                .chunk_by(|left, right| left.0 == right.0)
                .filter_map(|regions| regions.get(1))
                .take(spare)
                .map(|row| row.3.as_ref().to_owned()),
        );
        keys
    }
}

impl GraphComparison {
    pub fn begin_chains(keys: &[String]) -> Option<Self> {
        if !(1..=LIMIT).contains(&keys.len())
            || keys
                .iter()
                .enumerate()
                .any(|(index, key)| key.contains(',') || keys[..index].contains(key))
        {
            return None;
        }
        let mut trial = Trial::parse(&format!("observe,{}", keys.join(",")))?;
        trial.mode = "chain";
        trial.comparison = Some(Mutex::new(
            keys.iter().map(|_| Observation::default()).collect(),
        ));
        let trial = Arc::new(trial);
        let scope = worker_budget::begin_experiment(trial.clone())?;
        Some(Self { trial, scope })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aegraph::{EmitRows, SelectedInstructionId, VirtualRegisterId};
    use register_environment::baseline_target_register_environment;
    use target::NativeTarget;

    #[test]
    fn first_nonzero_block_per_machine_is_bounded_and_order_independent() {
        let mut chains = Chains::default();
        for machine in (1..=10).rev() {
            for suffix in ["10.0", "0.1", "2.10", "2.3"] {
                chains.consider(&format!("{machine}.{suffix}.4.5"));
            }
        }
        assert_eq!(
            chains.keys(),
            (1..=8)
                .map(|machine| format!("{machine}.2.3.4.5"))
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn second_choices_use_spare_slots_in_numeric_order() {
        let mut chains = Chains::default();
        assert!(chains.extended().is_empty());
        for machine in [10, 9, 6, 4, 3, 2, 1] {
            for block in [7, 4, 4, 3] {
                chains.consider(&format!("{machine}.{block}.0.3.1"));
            }
        }
        let extended = chains.extended();
        assert_eq!(extended.len(), LIMIT);
        assert_eq!(extended[..7], chains.keys());
        assert_eq!(extended[7], "1.4.0.3.1");
        chains.consider("5.1.0.3.1");
        assert!(chains.extended().is_empty());
    }

    #[test]
    fn chain_requires_both_edges_and_a_shared_source() {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let edge = |source, destination| {
            rows.build_copy(
                VirtualRegisterId(source),
                VirtualRegisterId(destination),
                SelectedInstructionId(destination),
                Default::default(),
            )
        };
        let input = [edge(1, 2), edge(1, 3)];
        let output = [edge(1, 2), edge(2, 3)];
        assert!(matches(&input, &output));
        worker_budget::ExecutionBudget::with_workers(2)
            .unwrap()
            .run(|| {
                let key = "1.2.0.2.5".to_owned();
                assert!(GraphComparison::begin_chains(&[key.clone(), key.clone()]).is_none());
                for selected in [&input, &output] {
                    let comparison =
                        GraphComparison::begin_chains(std::slice::from_ref(&key)).unwrap();
                    let decision = super::super::Decision {
                        key: Arc::from(key.as_str()),
                        mode: "chain",
                        width: 2,
                    };
                    assert!(decision.inspect(target.architecture, &input, &output, false));
                    decision.outcome(Some(selected));
                    assert_eq!(comparison.matches_plan(), selected == &output);
                    decision.outcome(Some(selected));
                    assert!(!comparison.matches_plan());
                }
            });
        assert!(!matches(&input, &input));
        assert!(!matches(&[edge(1, 2), edge(4, 3)], &output));
        assert!(!matches(&input, &[edge(4, 2), edge(2, 3)]));
    }
}
