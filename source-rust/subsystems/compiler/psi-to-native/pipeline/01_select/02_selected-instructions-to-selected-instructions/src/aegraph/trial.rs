//! Diagnostic-only control of individual graph decisions. Each compiler
//! probe uses one immutable treatment, independent of worker order.
use super::{Architecture, SelectedInstruction, TargetCostModel, byte_cost};
use std::sync::OnceLock;

#[derive(Debug)]
struct Trial {
    mode: String,
    sites: Vec<String>,
}

impl Trial {
    fn parse(value: &str) -> Option<Self> {
        let mut fields = value.split(',');
        let mode = fields.next()?;
        if !matches!(
            mode,
            "alternative"
                | "observe"
                | "keep"
                | "heuristic"
                | "exact"
                | "revisit"
                | "extended"
                | "lookback"
        ) {
            return None;
        }
        let sites = fields.map(str::to_owned).collect::<Vec<_>>();
        if mode == "alternative" && sites.is_empty() {
            return None;
        }
        for site in &sites {
            let parts = site.split('.').collect::<Vec<_>>();
            if parts.len() != 5 || parts.iter().any(|part| part.parse::<u64>().is_err()) {
                return None;
            }
        }
        Some(Self {
            mode: mode.to_owned(),
            sites,
        })
    }

    fn applies(&self, key: &str) -> bool {
        self.sites.is_empty() || self.sites.iter().any(|site| site == key)
    }
}

/// Install a single comparison in the current compiler worker pool.
pub fn begin_graph_trial(value: &str) -> Option<worker_budget::Experiment> {
    worker_budget::begin_experiment(std::sync::Arc::new(Trial::parse(value)?))
}

pub(super) struct Decision {
    key: String,
    mode: String,
    width: usize,
}

impl Decision {
    pub(super) fn begin(
        machine: u64,
        block: usize,
        start: usize,
        region: &[SelectedInstruction],
    ) -> Option<Self> {
        static TRIAL: OnceLock<Option<Trial>> = OnceLock::new();
        let scoped = worker_budget::experiment::<Trial>();
        let trial = scoped.as_deref().or_else(|| {
            TRIAL
                .get_or_init(|| {
                    std::env::var_os("OMEGA_DAG_TRIAL").map(|value| {
                        Trial::parse(&value.to_string_lossy()).expect("invalid OMEGA_DAG_TRIAL")
                    })
                })
                .as_ref()
        })?;
        // The digest guards against changes to the input at the same offset.
        // Compare the full rows too when pairing separate compiler runs.
        use std::hash::{DefaultHasher, Hash, Hasher};
        let mut digest = DefaultHasher::new();
        format!("{region:?}").hash(&mut digest);
        let key = format!(
            "{machine}.{block}.{start}.{}.{}",
            region.len(),
            digest.finish()
        );
        let mode = if trial.applies(&key) {
            trial.mode.as_str()
        } else {
            "observe"
        };
        Some(Self {
            key,
            mode: mode.to_owned(),
            width: region.len(),
        })
    }

    pub(super) fn model(&self, mut model: TargetCostModel) -> TargetCostModel {
        let search = &mut model.search;
        match self.mode.as_str() {
            "heuristic" | "exact" | "revisit" => {
                search.exact = self.mode == "exact";
                search.revisit = self.mode == "revisit";
            }
            "extended" => search.extended = true,
            "lookback" => search.lookback = true,
            _ => {}
        }
        model
    }

    pub(super) fn outcome(&self, selected: Option<&[SelectedInstruction]>) {
        eprintln!(
            "outcome {} {} {}",
            self.key,
            self.mode,
            selected.map_or_else(|| "original".into(), sequence)
        );
    }

    pub(super) fn inspect(
        &self,
        arch: Architecture,
        original: &[SelectedInstruction],
        replacement: &[SelectedInstruction],
        improved: bool,
    ) -> bool {
        let local = original.len() == self.width;
        let accepted = (improved && self.mode != "keep") || (local && self.mode == "alternative");
        let before = byte_cost::sequence_bytes(arch, original);
        let after = byte_cost::sequence_bytes(arch, replacement);
        eprintln!(
            "decision {} {} {improved} {accepted} {before:?} {after:?} local={local} {} => {}",
            self.key,
            self.mode,
            sequence(original),
            sequence(replacement)
        );
        accepted
    }
}

fn sequence(rows: &[SelectedInstruction]) -> String {
    use std::fmt::Write;
    let mut output = String::new();
    for row in rows {
        write!(output, "{}:{:?}(", row.id.0, row.kind).unwrap();
        for operand in &row.operands {
            write!(output, "{},", operand.virtual_register.0).unwrap();
        }
        output.push(')');
    }
    output
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ordinary_trials_never_promote_a_loss() {
        let arch = Architecture::X86_64;
        let alternative = Decision {
            key: "1.2.3.4.5".into(),
            mode: "alternative".into(),
            width: 0,
        };
        assert!(alternative.inspect(arch, &[], &[], false));
        for mode in ["observe", "keep", "heuristic", "extended"] {
            let control = Decision {
                key: "1.2.3.4.5".into(),
                mode: mode.into(),
                width: 0,
            };
            assert!(!control.inspect(arch, &[], &[], false));
            assert_eq!(control.inspect(arch, &[], &[], true), mode != "keep");
            let baseline = TargetCostModel::for_architecture(arch);
            let changed = control.model(baseline);
            assert!(baseline.search.exact && baseline.search.revisit);
            assert_eq!(changed.search.exact, mode != "heuristic");
            assert_eq!(changed.search.revisit, mode != "heuristic");
            assert_eq!(changed.search.extended, mode == "extended");
        }
    }

    #[test]
    fn scopes_interventions_to_complete_coordinates() {
        let trial = Trial::parse("keep,1.0.2.3.8,4.5.6.7.9").unwrap();
        assert!(trial.applies("1.0.2.3.8"));
        assert!(trial.applies("4.5.6.7.9"));
        assert!(!trial.applies("1.0.2.3.81"));
        assert!(Trial::parse("keep").unwrap().applies("1.0.2.3.8"));
        for invalid in [
            "",
            "skip",
            "alternative",
            "keep,",
            "keep,1.2.3",
            "keep,1.2.3.x",
        ] {
            assert!(Trial::parse(invalid).is_none());
        }
    }
}
