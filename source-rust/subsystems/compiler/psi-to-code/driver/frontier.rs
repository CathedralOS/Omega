//! Bounded downstream comparison over a small, explicit set of graph choices.
// Support module for `driver` (`graph-probes` feature): compares direct image
// text/file/occupied-byte measurements across a bounded bitmask of rewrite sites
// and verifies that the winning configuration reproduces before publication.

use super::{Diagnostic, FinishedNativeImage, RetainedStageInputs};
use native_artifact::RequestedNativeArtifact;
use selected_rewrites::GraphComparison;

type ResearchResult<Value> = Result<Value, Vec<Diagnostic>>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Measurement {
    mask: usize, // Bitmask over sorted rewrite sites (0 = ordinary baseline; bits 3..4 = copy chains).
    text: usize, // Final `.text` section length in bytes; primary objective.
    file: usize, // Complete emitted image length in bytes; co-primary Pareto objective.
    digest: std::sync::Arc<str>, // BLAKE3 hex digest of the emitted image bytes for exact tie/reproduction checks.
    occupied: u64, // Sum of occupied body bytes across workers; breaks only exact `(text, file)` ties.
}

type Compilation = (FinishedNativeImage, RetainedStageInputs);

// Callable bodies may run on different workers. Share only this pass's
// counter across those workers and read it after compilation has joined.
pub(super) fn measured(
    clock: &super::observations::NativeTimings,
    run: impl FnOnce(&super::observations::NativeTimings) -> ResearchResult<Compilation>,
) -> ResearchResult<(Compilation, u64)> {
    let total = std::sync::Arc::new(std::sync::atomic::AtomicU64::new(0));
    let mut trial = clock.clone();
    trial.occupied = Some(total.clone());
    let result = run(&trial)?;
    Ok((result, total.load(std::sync::atomic::Ordering::Relaxed)))
}

impl Measurement {
    fn read(mask: usize, image: &FinishedNativeImage, occupied: u64) -> ResearchResult<Self> {
        let RequestedNativeArtifact::Direct(artifact) = image.parts().0 else {
            return Err(vec![Diagnostic::error(
                "graph frontier requires a direct image",
            )]);
        };
        let output = artifact.image().output();
        Ok(Self {
            mask,
            text: output.final_text_bytes.len(),
            file: output.bytes.len(),
            occupied,
            digest: wire::crypto::blake3::hash(&output.bytes[..])
                .to_string()
                .into(),
        })
    }

    fn dominates(&self, other: &Self) -> bool {
        self.text <= other.text
            && self.file <= other.file
            && (self.text < other.text || self.file < other.file)
    }

    pub(super) fn verify(
        &self,
        scope: Option<&GraphComparison>,
        image: &FinishedNativeImage,
        occupied: u64,
    ) -> ResearchResult<()> {
        if scope.is_none() && self.mask != 0
            || scope.is_some_and(|comparison| !comparison.matches_plan())
            || Self::read(self.mask, image, occupied)? != *self
        {
            return Err(vec![Diagnostic::error(
                "graph frontier winner did not reproduce",
            )]);
        }
        eprintln!("frontier verified {self:?}");
        Ok(())
    }
}

fn winner(rows: &[Measurement]) -> &Measurement {
    let baseline = &rows[0];
    rows.iter()
        .filter(|row| row.mask == 0 || row.dominates(baseline))
        .min_by_key(|row| (row.text, row.file, row.mask.count_ones(), row.mask))
        .expect("ordinary compilation is always eligible")
}

// Keep the two primary objectives identical to the ordinary singles
// winner. Only a strict reduction in occupied bytes can change a tie.
fn occupied_winner(rows: &[Measurement]) -> &Measurement {
    let selected = winner(rows);
    rows.iter()
        .filter(|row| {
            row.text == selected.text
                && row.file == selected.file
                && row.occupied < selected.occupied
        })
        .min_by_key(|row| (row.occupied, row.mask))
        .unwrap_or(selected)
}

// A profile refers to complete images. Site numbers and mask positions
// alone are not stable across changes to inputs or compiler revisions.
fn tied_image<'rows>(
    rows: &'rows [Measurement],
    request: &str,
) -> ResearchResult<&'rows Measurement> {
    let baseline = &rows[0];
    let Some((ordinary, alternative)) = request.split_once(':') else {
        return Err(vec![Diagnostic::error(
            "graph tie expects ordinary and alternative BLAKE3 hashes",
        )]);
    };
    if baseline.digest.as_ref() != ordinary || winner(rows).mask != 0 {
        return Err(vec![Diagnostic::error(
            "graph tie requires the recorded ordinary image to win singles",
        )]);
    }
    rows.iter()
        .find(|row| {
            row.text == baseline.text
                && row.file == baseline.file
                && row.digest != baseline.digest
                && row.digest.as_ref() == alternative
        })
        .ok_or_else(|| {
            vec![Diagnostic::error(
                "graph tie requires a distinct matching equal-size image",
            )]
        })
}

#[derive(Clone, Copy)]
enum Probes {
    Exhaustive,
    Singles,
    Joint,
}

impl Probes {
    fn masks(self, count: usize) -> impl Iterator<Item = usize> {
        let limit = 1usize << count;
        (0..limit).filter(move |mask| match self {
            Self::Exhaustive => true,
            Self::Singles => mask.is_power_of_two(),
            Self::Joint => *mask != 0 && *mask == limit - 1,
        })
    }
}

// Discovery ranks the widest site first, then copy reductions. Masks
// instead use sorted keys. Equal totals can hide offsetting changes.
// Only adaptive stops on a joint win. Never repeat mask zero.
fn copy_fallback(
    sites: &[&str],
    widest: &str,
    rows: &[Measurement],
    compare_both: bool,
) -> Option<usize> {
    let [_, joint] = rows else { return None };
    if sites.len() < 2 || (!compare_both && occupied_winner(rows).mask != 0) {
        return None;
    }
    let index = sites.binary_search(&widest).ok()?;
    Some(joint.mask & !(1 << index))
}

// Literal masks use bits 0..=2. Each additional mask identifies a
// complete copy proposal, independent of the literal interventions.
const CHAIN: usize = 8;
const CHAIN_PAIRS: usize = 16;

fn improves_chain(candidate: &Measurement, incumbent: &Measurement) -> bool {
    candidate.dominates(incumbent)
        || (candidate.text == incumbent.text
            && candidate.file == incumbent.file
            && candidate.occupied < incumbent.occupied)
}

fn begin_chains(keys: &[String]) -> ResearchResult<GraphComparison> {
    GraphComparison::begin_chains(keys)
        .ok_or_else(|| vec![Diagnostic::error("copy chain comparison unavailable")])
}

// Apply the size guard against the incumbent at each step. In particular,
// the extra probe cannot trade a larger file for less text than chain.
fn chain_winner<'rows>(
    candidates: &'rows [(Measurement, Vec<String>)],
    baseline: &Measurement,
) -> Option<&'rows (Measurement, Vec<String>)> {
    let mut incumbent = baseline;
    let mut winner = None;
    for candidate in candidates {
        if improves_chain(&candidate.0, incumbent) {
            incumbent = &candidate.0;
            winner = Some(candidate);
        }
    }
    winner
}

pub(super) fn compare(
    keys: &str,
    probe: impl Fn() -> ResearchResult<(Compilation, u64)>,
) -> ResearchResult<(Option<GraphComparison>, Measurement)> {
    let pairs = keys == "chain-pairs";
    let chains = pairs || keys == "chain";
    let keys = if chains { "literal" } else { keys };
    let mut chain_keys = Vec::new();
    let mut extended = Vec::new();
    let mut chain_rows = Vec::new();
    let tie = keys.strip_prefix("tie:");
    let probes = match keys {
        "joint" | "local" | "homes" | "adaptive" | "literal" => Probes::Joint,
        "singles" | "occupied" => Probes::Singles,
        _ if tie.is_some() => Probes::Singles,
        _ => Probes::Exhaustive,
    };
    // Discovery already measures mask zero for both bounded searches.
    let reuse_ordinary = !matches!(probes, Probes::Exhaustive);
    let mut rows = Vec::new();
    let mut discovered = Vec::new();
    let mut reference = None;
    let mut reuse = None;
    let capture = matches!(keys, "homes" | "adaptive" | "literal")
        .then(|| std::sync::Arc::new(allocation::HomeCapture::default()));
    let unavailable = || vec![Diagnostic::error("register placement probe unavailable")];
    if reuse_ordinary || keys == "screen" {
        let screen = if chains {
            selected_rewrites::GraphScreen::begin_chains()
        } else if keys == "literal" {
            selected_rewrites::GraphScreen::begin_literal()
        } else {
            selected_rewrites::GraphScreen::begin_with_capture(matches!(
                keys,
                "local" | "homes" | "adaptive"
            ))
        }
        .ok_or_else(|| {
            vec![Diagnostic::error(
                "graph screen requires an available worker pool",
            )]
        })?;
        if let Some(state) = &capture {
            screen.attach(state.clone()).ok_or_else(unavailable)?;
        }
        let ((image, _), occupied) = probe()?;
        if chains {
            let unavailable = || vec![Diagnostic::error("copy chain discovery unavailable")];
            chain_keys = screen.chain_keys().ok_or_else(unavailable)?;
            if pairs {
                extended = screen.extended_chain_keys().ok_or_else(unavailable)?;
            }
        }
        (discovered, reuse) = screen
            .finish_with_reuse()
            .ok_or_else(|| vec![Diagnostic::error("graph screen observation unavailable")])?;
        let ordinary = Measurement::read(0, &image, occupied)?;
        for (mask, chain_keys) in [(CHAIN, chain_keys), (CHAIN_PAIRS, extended)] {
            if chain_keys.is_empty() {
                continue;
            }
            eprintln!("frontier chains {chain_keys:?}");
            let scope = begin_chains(&chain_keys)?;
            let ((candidate, _), body) = probe()?;
            if scope.matches_plan() {
                let row = Measurement::read(mask, &candidate, body)?;
                eprintln!("frontier measured {row:?}");
                chain_rows.push((row, chain_keys));
            } else {
                eprintln!("frontier skipped ambiguous copy chains");
            }
        }
        if reuse_ordinary {
            eprintln!("frontier measured {ordinary:?}");
            if discovered.is_empty() {
                if tie.is_some() {
                    return Err(vec![Diagnostic::error(
                        "graph tie requires a nonempty shortlist",
                    )]);
                }
                if let Some((candidate, sites)) = chain_winner(&chain_rows, &ordinary) {
                    return Ok((Some(begin_chains(sites)?), candidate.clone()));
                }
                return Ok((None, ordinary));
            }
            rows.push(ordinary);
        } else {
            if discovered.is_empty() {
                return Err(vec![Diagnostic::error(
                    "graph screen requires a priced, improving rewrite",
                )]);
            }
            reference = Some(ordinary);
        }
    }
    let mut sites = if discovered.is_empty() {
        keys.split(',').collect::<Vec<_>>()
    } else {
        discovered.iter().map(String::as_str).collect()
    };
    sites.sort_unstable();
    if !(1..=3).contains(&sites.len()) {
        return Err(vec![Diagnostic::error(
            "graph frontier expects one to three sites",
        )]);
    }
    let begin = |mask, cache| {
        GraphComparison::begin_with_reuse(&sites, mask, cache).ok_or_else(|| {
            vec![Diagnostic::error(
                "invalid graph frontier sites or unavailable worker pool",
            )]
        })
    };
    eprintln!("frontier sites {sites:?}");
    let homes = capture
        .map(|state| {
            std::sync::Arc::into_inner(state)
                .and_then(allocation::HomeCapture::finish)
                .map(std::sync::Arc::new)
                .ok_or_else(unavailable)
        })
        .transpose()?;
    let mut masks = probes.masks(sites.len());
    let mut fallback = None;
    while let Some(mask) = masks.next().or_else(|| fallback.take()) {
        let scope = begin(mask, reuse.take())?;
        if let Some(state) = &homes {
            scope.attach(state.clone()).ok_or_else(unavailable)?;
        }
        let ((image, _), occupied) = probe()?;
        if let Some(homes) = &homes {
            homes.report();
        }
        if !scope.matches_plan() {
            return Err(vec![Diagnostic::error(format!(
                "graph frontier mask {mask} requires each named rewrite exactly once"
            ))]);
        }
        let row = Measurement::read(mask, &image, occupied)?;
        if mask == 0 && reference.as_ref().is_some_and(|baseline| baseline != &row) {
            return Err(vec![Diagnostic::error(
                "graph screen did not reproduce the ordinary image",
            )]);
        }
        eprintln!("frontier measured {row:?}");
        rows.push(row);
        if matches!(keys, "adaptive" | "literal")
            && let Some(next) = copy_fallback(&sites, &discovered[0], &rows, keys == "literal")
        {
            fallback = Some(next);
            reuse = Some(
                scope
                    .into_reuse()
                    .ok_or_else(|| vec![Diagnostic::error("graph discovery cache unavailable")])?,
            );
        }
    }
    let measured = || rows.iter().chain(chain_rows.iter().map(|(row, _)| row));
    for row in measured() {
        if !measured().any(|other| other.dominates(row)) {
            eprintln!("frontier nondominated {}", row.mask);
        }
    }
    let selected = match tie {
        Some(request) => tied_image(&rows, request)?,
        None if matches!(
            keys,
            "occupied" | "joint" | "local" | "homes" | "adaptive" | "literal"
        ) =>
        {
            occupied_winner(&rows)
        }
        None => winner(&rows),
    };
    if let Some((candidate, sites)) = chain_winner(&chain_rows, selected) {
        return Ok((Some(begin_chains(sites)?), candidate.clone()));
    }
    let scope = if reuse_ordinary && selected.mask == 0 {
        None
    } else {
        Some(begin(selected.mask, None)?)
    };
    Ok((scope, selected.clone()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extended_chain_must_improve_the_actual_incumbent() {
        let baseline = measurement(0, 100, 120);
        let first = measurement(CHAIN, 90, 110);
        let mut candidates = [(first, vec![]), (measurement(CHAIN_PAIRS, 80, 115), vec![])];
        assert_eq!(chain_winner(&candidates, &baseline).unwrap().0.mask, CHAIN);
        candidates[1].0 = measurement(CHAIN_PAIRS, 90, 110);
        assert_eq!(chain_winner(&candidates, &baseline).unwrap().0.mask, CHAIN);
        candidates[1].0.occupied -= 1;
        assert_eq!(
            chain_winner(&candidates, &baseline).unwrap().0.mask,
            CHAIN_PAIRS
        );
        assert!(chain_winner(&[], &baseline).is_none());
    }

    #[test]
    fn chains_require_strict_progress_without_primary_regressions() {
        let incumbent = measurement(7, 80, 100);
        assert!(!improves_chain(&measurement(CHAIN, 79, 101), &incumbent));
        assert!(!improves_chain(&measurement(CHAIN, 81, 99), &incumbent));
        assert!(improves_chain(&measurement(CHAIN, 79, 100), &incumbent));
        let mut tied = incumbent.clone();
        tied.mask = CHAIN;
        assert!(!improves_chain(&tied, &incumbent));
        tied.occupied -= 1;
        assert!(improves_chain(&tied, &incumbent));
    }

    #[test]
    fn fallback_excludes_the_widest_key_once_on_loss_or_tie() {
        let sites = ["a", "b", "c"];
        let mut rows = vec![measurement(0, 80, 100), measurement(7, 96, 100)];
        for (widest, expected) in [("a", 6), ("b", 5), ("c", 3)] {
            assert_eq!(copy_fallback(&sites, widest, &rows, false), Some(expected));
        }
        assert_eq!(copy_fallback(&["a"], "a", &rows, false), None);
        rows[1] = measurement(7, 80, 100);
        assert_eq!(copy_fallback(&sites, "b", &rows, false), Some(5));
        let mut tied = rows.clone();
        tied.push(measurement(5, 80, 100));
        tied[2].occupied -= 8;
        assert_eq!(occupied_winner(&tied).mask, 5);
        rows[1].occupied -= 1;
        assert_eq!(copy_fallback(&sites, "a", &rows, false), None);
        assert_eq!(copy_fallback(&sites, "a", &rows, true), Some(6));
        rows[1].occupied += 2;
        assert_eq!(copy_fallback(&sites, "c", &rows, false), Some(3));
        rows.push(measurement(3, 79, 100));
        assert_eq!(occupied_winner(&rows).mask, 3);
        assert_eq!(copy_fallback(&sites, "c", &rows, false), None);
    }

    #[test]
    fn joint_measures_only_the_complete_nonempty_veto() {
        for (count, expected) in [None, Some(1), Some(3), Some(7)].into_iter().enumerate() {
            assert!(Probes::Joint.masks(count).eq(expected));
        }
    }

    #[test]
    fn joint_cannot_assume_individual_savings_survive() {
        let ordinary = measurement(0, 80, 100);
        let first = measurement(1, 78, 98);
        let second = measurement(2, 79, 99);
        let combined = measurement(3, 81, 100);
        assert_eq!(occupied_winner(&[ordinary.clone(), first, second]).mask, 1);
        assert_eq!(occupied_winner(&[ordinary, combined]).mask, 0);
    }

    #[test]
    fn singles_reuse_discovery_and_preserve_sparse_mask_identity() {
        for count in 0..=3 {
            assert_eq!(
                Probes::Singles.masks(count).collect::<Vec<_>>(),
                &[1, 2, 4][..count]
            );
            assert_eq!(
                Probes::Exhaustive.masks(count).collect::<Vec<_>>(),
                (0..1 << count).collect::<Vec<_>>()
            );
        }
        let rows = [
            measurement(0, 80, 100),
            measurement(1, 79, 101),
            measurement(2, 80, 100),
            measurement(4, 78, 100),
        ];
        assert_eq!(winner(&rows).mask, 4);
    }

    #[test]
    fn singles_can_miss_joint_savings_but_retain_the_reference() {
        let rows = [
            measurement(0, 80, 100),
            measurement(1, 81, 100),
            measurement(2, 82, 100),
            measurement(3, 70, 100),
        ];
        assert_eq!(winner(&rows[..3]).mask, 0);
        assert_eq!(winner(&rows).mask, 3);
    }

    fn measurement(mask: usize, text: usize, file: usize) -> Measurement {
        Measurement {
            mask,
            text,
            file,
            digest: "".into(),
            occupied: text as u64,
        }
    }

    #[test]
    fn occupied_bytes_break_only_exact_size_ties() {
        let mut rows = [
            measurement(0, 80, 100),
            measurement(1, 80, 100),
            measurement(2, 79, 101),
            measurement(4, 81, 99),
        ];
        rows[2].occupied = 40;
        rows[3].occupied = 40;
        assert_eq!(occupied_winner(&rows).mask, 0);
        rows[1].occupied = 77;
        assert_eq!(occupied_winner(&rows).mask, 1);
        assert_eq!(winner(&rows).mask, 0);
        rows[2] = measurement(2, 79, 100);
        assert_eq!(occupied_winner(&rows).mask, 2);
        rows[3] = measurement(4, 79, 100);
        rows[3].occupied = 78;
        assert_eq!(occupied_winner(&rows).mask, 4);
    }

    #[test]
    fn ties_bind_both_images_and_preserve_the_size_winner() {
        let mut rows = [measurement(0, 80, 100), measurement(4, 80, 100)];
        rows[0].digest = "ordinary".into();
        rows[1].digest = "alternative".into();
        let request = "ordinary:alternative";
        assert_eq!(tied_image(&rows, request).unwrap().mask, 4);
        assert_eq!(winner(&rows).mask, 0);
        for invalid in [
            "ordinary",
            "old:alternative",
            "ordinary:old",
            "ordinary:ordinary",
        ] {
            assert!(tied_image(&rows, invalid).is_err());
        }
        assert!(tied_image(&rows[..1], request).is_err());
        for (text, file) in [(81, 100), (80, 101), (79, 101), (81, 99)] {
            rows[1].text = text;
            rows[1].file = file;
            assert!(tied_image(&rows, request).is_err());
        }
        rows[1].text = 80;
        rows[1].file = 100;
        let mut with_saving = rows.to_vec();
        with_saving.push(measurement(2, 79, 100));
        assert!(tied_image(&with_saving, request).is_err());
    }

    #[test]
    fn preserves_ordinary_on_ties_and_tradeoffs() {
        let rows = [
            measurement(0, 80, 100),
            measurement(1, 80, 100),
            measurement(2, 70, 110),
            measurement(3, 90, 99),
        ];
        assert_eq!(winner(&rows).mask, 0);
    }

    #[test]
    fn measures_joint_choices_even_when_both_singles_lose() {
        let mut rows = [
            measurement(0, 80, 100),
            measurement(1, 81, 100),
            measurement(2, 81, 100),
            measurement(3, 70, 100),
        ];
        assert_eq!(winner(&rows).mask, 3);
        rows[2].text = 70;
        assert_eq!(winner(&rows).mask, 2);
        rows[1].text = 70;
        assert_eq!(winner(&rows).mask, 1);
        rows[3].file = 99;
        assert_eq!(winner(&rows).mask, 3);
    }
}
