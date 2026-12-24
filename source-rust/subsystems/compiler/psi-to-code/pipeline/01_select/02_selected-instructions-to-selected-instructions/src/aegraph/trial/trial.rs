// Diagnostic-only experiment harness for controlling individual aegraph rewrite
// decisions during compiler probes. Every worker in a pool sees one immutable
// `Trial` treatment (installed via `worker_budget::begin_experiment` or the
// `OMEGA_DAG_TRIAL` environment variable), keyed by a 5-part site coordinate
// (`machine.block.start.len.digest`) so results stay independent of worker
// completion order.
//
// `GraphComparison` runs a bounded 1..=3 site A/B probe where `keep_mask`
// selects which named sites veto their rewrite (`keep`) while the remaining
// named sites must take a rewrite. `Decision::begin`, `Decision::inspect`, and
// `Decision::outcome` intercept each region, log the trace to stderr, and
// record per-site `Observation` rows so `matches_plan` can verify that every
// site fired exactly once with the expected veto, rewrite, and chain-promotion
// counts.
//
// This module is strictly a diagnostic probe layer: ordinary publication runs
// without an active experiment and bypasses all overrides. Site discovery and
// snapshot reuse live in the sibling `screen` and `reuse` support modules.

use super::{Architecture, SelectedInstruction, TargetCostModel, byte_cost};

use std::sync::{Arc, Mutex, OnceLock};
mod chain;
#[cfg(test)]
mod context;
pub(super) mod reuse;
mod screen;
pub use reuse::GraphReuse;
pub use screen::GraphScreen;

#[derive(Debug, Default)]
struct Observation {
    vetoed: bool,      // True when an improved candidate was rejected by `keep` mode.
    promotions: usize, // Count of equal-byte chain rewrites promoted in `chain` mode.
    proposed: Option<Vec<SelectedInstruction>>, // Last promoted sequence, matched in `outcome`.
    outcomes: usize,   // Must equal 1 per site for `GraphComparison::matches_plan` to hold.
    rewritten: bool, // True when a non-original sequence was selected (and matched `proposed` in `chain` mode).
}

/// A bounded set of sites in canonical order. The mask chooses which
/// inputs survive. Every other named site must still take a rewrite.
pub struct GraphComparison {
    trial: Arc<Trial>,
    scope: worker_budget::Experiment,
}

impl GraphComparison {
    pub fn attach<T: std::any::Any + Send + Sync>(&self, state: Arc<T>) -> Option<()> {
        self.scope.attach(state)
    }

    pub fn begin(sites: &[&str], mask: usize) -> Option<Self> {
        Self::begin_with_reuse(sites, mask, None)
    }

    pub fn begin_with_reuse(
        sites: &[&str],
        mask: usize,
        mut reuse: Option<GraphReuse>,
    ) -> Option<Self> {
        if !(1..=3).contains(&sites.len())
            || mask >= 1 << sites.len()
            || sites.windows(2).any(|pair| pair[0] >= pair[1])
            || sites.iter().any(|site| site.contains(','))
        {
            return None;
        }
        let mut trial = Trial::parse(&format!("observe,{}", sites.join(",")))?;
        trial.comparison = Some(Mutex::new(
            (0..sites.len()).map(|_| Observation::default()).collect(),
        ));
        if let Some(cache) = &mut reuse {
            cache.prepare(&trial.sites);
        }
        trial.reuse = reuse;
        trial.keep_mask = mask;
        let trial = Arc::new(trial);
        let scope = worker_budget::begin_experiment(trial.clone())?;
        Some(Self { trial, scope })
    }

    pub fn publish(&self) {
        self.scope.publish();
    }

    /// End this comparison before reusing discovery snapshots in another
    /// private probe. No observations or intervention state carry over.
    pub fn into_reuse(self) -> Option<GraphReuse> {
        drop(self.scope);
        Arc::into_inner(self.trial)?.reuse
    }

    pub fn matches_plan(&self) -> bool {
        if let Some(cache) = &self.trial.reuse {
            cache.report();
        }
        let Some(observations) = &self.trial.comparison else {
            return false;
        };
        observations.lock().is_ok_and(|rows| {
            rows.iter().enumerate().all(|(index, row)| {
                let keep = self.trial.keep_mask & (1 << index) != 0;
                row.outcomes == 1
                    && row.rewritten != keep
                    && row.vetoed == keep
                    && row.promotions == usize::from(self.trial.mode == "chain")
            })
        })
    }
}

fn record(key: &str, update: impl FnOnce(&mut Observation)) {
    if let Some(trial) = worker_budget::experiment::<Trial>()
        && let Some(rows) = &trial.comparison
        && let Some(index) = trial.sites.iter().position(|site| site.as_ref() == key)
        && let Ok(mut rows) = rows.lock()
    {
        update(&mut rows[index]);
    }
}

#[derive(Debug)]
struct Trial {
    mode: &'static str, // Treatment mode ("observe", "keep", "alternative", "heuristic", "exact", "revisit", "extended", "lookback", "screen", "chain-screen", "chain").
    sites: Vec<Arc<str>>, // Canonical 5-part coordinates; empty means apply `mode` to every site.
    keep_mask: usize, // Bit `index` set => `sites[index]` is forced to `"keep"` regardless of `mode`.
    screen: Option<Arc<Mutex<screen::Screen>>>, // Active shortlist collector during discovery runs.
    comparison: Option<Mutex<Vec<Observation>>>, // 1:1 with `sites` during `GraphComparison`.
    capture: Option<Arc<Mutex<GraphReuse>>>, // Populated during discovery when snapshot capture is enabled.
    reuse: Option<GraphReuse>, // Frozen discovery snapshots served during follow-up probes.
}

impl Trial {
    fn parse(value: &str) -> Option<Self> {
        let mut fields = value.split(',');
        let mode: &'static str = match fields.next()? {
            "alternative" => "alternative",
            "observe" => "observe",
            "keep" => "keep",
            "heuristic" => "heuristic",
            "exact" => "exact",
            "revisit" => "revisit",
            "extended" => "extended",
            "lookback" => "lookback",
            _ => return None,
        };
        let sites = fields.map(Arc::from).collect::<Vec<Arc<str>>>();
        if mode == "alternative" && sites.is_empty() {
            return None;
        }
        for site in &sites {
            let mut count = 0usize;
            for part in site.split('.') {
                if part.parse::<u64>().is_err() {
                    return None;
                }
                count += 1;
            }
            if count != 5 {
                return None;
            }
        }
        Some(Self {
            mode,
            sites,
            keep_mask: 0,
            screen: None,
            comparison: None,
            capture: None,
            reuse: None,
        })
    }

    fn applies(&self, key: &str) -> bool {
        self.sites.is_empty() || self.sites.iter().any(|site| site.as_ref() == key)
    }
}

/// Install a single comparison in the current compiler worker pool.
pub fn begin_graph_trial(value: &str) -> Option<worker_budget::Experiment> {
    worker_budget::begin_experiment(std::sync::Arc::new(Trial::parse(value)?))
}

pub(super) struct Decision {
    key: Arc<str>,      // 5-part coordinate: `machine.block.start.len.digest`.
    mode: &'static str, // Effective mode for this site after `keep_mask` and `sites` filtering.
    width: usize, // Original region instruction count; distinguishes full-region (`local`) from sub-region proposals.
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
        let mode = if trial.sites.iter().enumerate().any(|(index, site)| {
            trial.keep_mask != 0
                && site.as_ref() == key.as_str()
                && trial.keep_mask & (1 << index) != 0
        }) {
            "keep"
        } else if trial.applies(&key) {
            trial.mode
        } else {
            "observe"
        };
        Some(Self {
            key: Arc::from(key),
            mode,
            width: region.len(),
        })
    }

    pub(super) fn model(&self, mut model: TargetCostModel) -> TargetCostModel {
        let search = &mut model.search;
        match self.mode {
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

    pub(super) fn screen(
        &self,
        arch: Architecture,
        input: &[SelectedInstruction],
        selected: Option<&[SelectedInstruction]>,
    ) {
        if matches!(self.mode, "screen" | "chain-screen")
            && let Some(output) = selected
        {
            screen::observe(&self.key, arch, input, output);
        }
    }

    pub(super) fn outcome(&self, selected: Option<&[SelectedInstruction]>) {
        record(&self.key, |row| {
            row.outcomes += 1;
            row.rewritten =
                selected.is_some() && (self.mode != "chain" || row.proposed.as_deref() == selected);
        });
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
        let before = byte_cost::sequence_bytes(arch, original);
        let after = byte_cost::sequence_bytes(arch, replacement);
        let mut promote = false;
        if matches!(self.mode, "chain-screen" | "chain")
            && local
            && !improved
            && before.is_some()
            && before == after
            && chain::matches(original, replacement)
        {
            if self.mode == "chain" {
                promote = true;
                record(&self.key, |row| {
                    row.promotions += 1;
                    row.proposed = Some(replacement.to_vec());
                });
            } else if let Some(trial) = worker_budget::experiment::<Trial>()
                && let Some(screen) = &trial.screen
                && let Ok(mut screen) = screen.lock()
            {
                screen.chains.consider(&self.key);
            }
        }
        let accepted =
            promote || (improved && self.mode != "keep") || (local && self.mode == "alternative");
        if improved && !accepted {
            record(&self.key, |row| row.vetoed = true);
        }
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
    fn frontier_requires_a_real_veto_and_unique_outcomes() {
        worker_budget::ExecutionBudget::with_workers(2)
            .unwrap()
            .run(|| {
                let first = "1.2.3.4.5";
                let second = "2.3.4.5.6";
                for invalid in [
                    &[][..],
                    &[first, first],
                    &[second, first],
                    &["bad"],
                    &[first, second, "3.4.5.6.7", "4.5.6.7.8"],
                ] {
                    assert!(GraphComparison::begin(invalid, 0).is_none());
                }
                assert!(GraphComparison::begin(&[first], 2).is_none());
                let comparison = GraphComparison::begin(&[first, second], 1).unwrap();
                let decision = |key: &str, mode: &'static str| Decision {
                    key: key.into(),
                    mode,
                    width: 0,
                };
                let kept = decision(first, "keep");
                let ordinary = decision(second, "observe");
                ordinary.outcome(Some(&[]));
                assert!(!comparison.matches_plan());
                kept.outcome(None);
                assert!(!comparison.matches_plan());
                assert!(!kept.inspect(Architecture::X86_64, &[], &[], true));
                assert!(comparison.matches_plan());
                ordinary.outcome(Some(&[]));
                assert!(!comparison.matches_plan());
            });
    }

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
