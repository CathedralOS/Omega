//! Bounded downstream comparison over a small, explicit set of graph choices.
use super::{Diagnostic, FinishedNativeImage, RetainedStageInputs};
use native_artifact::RequestedNativeArtifact;
use selected_rewrites::GraphComparison;

type ResearchResult<Value> = Result<Value, Vec<Diagnostic>>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Measurement {
    mask: usize,
    text: usize,
    file: usize,
    digest: String,
}

impl Measurement {
    fn read(mask: usize, image: &FinishedNativeImage) -> ResearchResult<Self> {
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
            digest: wire::crypto::blake3::hash(&output.bytes[..]).to_string(),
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
    ) -> ResearchResult<()> {
        if scope.is_none() && self.mask != 0
            || scope.is_some_and(|comparison| !comparison.matches_plan())
            || Self::read(self.mask, image)? != *self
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

// Discovery is already an ordinary compilation. In singles mode keep its
// measurement, then change exactly one site per additional probe.
fn probe_masks(count: usize, singles: bool) -> impl Iterator<Item = usize> {
    (0..1usize << count).filter(move |mask| !singles || mask.is_power_of_two())
}

pub(super) fn compare(
    keys: &str,
    probe: impl Fn() -> ResearchResult<(FinishedNativeImage, RetainedStageInputs)>,
) -> ResearchResult<(Option<GraphComparison>, Measurement)> {
    let singles = keys == "singles";
    let mut rows = Vec::new();
    let mut discovered = Vec::new();
    let mut reference = None;
    if singles || keys == "screen" {
        let screen = selected_rewrites::GraphScreen::begin().ok_or_else(|| {
            vec![Diagnostic::error(
                "graph screen requires an available worker pool",
            )]
        })?;
        let (image, _) = probe()?;
        discovered = screen
            .finish()
            .ok_or_else(|| vec![Diagnostic::error("graph screen observation unavailable")])?;
        let ordinary = Measurement::read(0, &image)?;
        if singles {
            eprintln!("frontier measured {ordinary:?}");
            if discovered.is_empty() {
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
    let begin = |mask| {
        GraphComparison::begin(&sites, mask).ok_or_else(|| {
            vec![Diagnostic::error(
                "invalid graph frontier sites or unavailable worker pool",
            )]
        })
    };
    eprintln!("frontier sites {sites:?}");
    for mask in probe_masks(sites.len(), singles) {
        let scope = begin(mask)?;
        let (image, _) = probe()?;
        if !scope.matches_plan() {
            return Err(vec![Diagnostic::error(format!(
                "graph frontier mask {mask} requires each named rewrite exactly once"
            ))]);
        }
        let row = Measurement::read(mask, &image)?;
        if mask == 0 && reference.as_ref().is_some_and(|baseline| baseline != &row) {
            return Err(vec![Diagnostic::error(
                "graph screen did not reproduce the ordinary image",
            )]);
        }
        eprintln!("frontier measured {row:?}");
        rows.push(row);
    }
    for row in &rows {
        if !rows.iter().any(|other| other.dominates(row)) {
            eprintln!("frontier nondominated {}", row.mask);
        }
    }
    let selected = winner(&rows);
    let scope = if singles && selected.mask == 0 {
        None
    } else {
        Some(begin(selected.mask)?)
    };
    Ok((scope, selected.clone()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn singles_reuse_discovery_and_preserve_sparse_mask_identity() {
        for count in 0..=3 {
            assert_eq!(
                probe_masks(count, true).collect::<Vec<_>>(),
                &[1, 2, 4][..count]
            );
            assert_eq!(
                probe_masks(count, false).collect::<Vec<_>>(),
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
            digest: String::new(),
        }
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
