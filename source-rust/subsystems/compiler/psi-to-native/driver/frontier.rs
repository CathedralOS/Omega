//! Exhaustive downstream comparison over a small, explicit set of graph choices.
use super::{Diagnostic, FinishedNativeImage, RetainedStageInputs};
use native_artifact::RequestedNativeArtifact;
use selected_rewrites::GraphComparison;

type ResearchResult<Value> = Result<Value, Vec<Diagnostic>>;

#[derive(Debug, PartialEq, Eq)]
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
        scope: &GraphComparison,
        image: &FinishedNativeImage,
    ) -> ResearchResult<()> {
        if !scope.matches_plan() || Self::read(self.mask, image)? != *self {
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

pub(super) fn compare(
    keys: &str,
    probe: impl Fn() -> ResearchResult<(FinishedNativeImage, RetainedStageInputs)>,
) -> ResearchResult<(GraphComparison, Measurement)> {
    let discovery = if keys == "screen" {
        let screen = selected_rewrites::GraphScreen::begin().ok_or_else(|| {
            vec![Diagnostic::error(
                "graph screen requires an available worker pool",
            )]
        })?;
        let (image, _) = probe()?;
        let keys = screen
            .finish()
            .filter(|keys| !keys.is_empty())
            .ok_or_else(|| {
                vec![Diagnostic::error(
                    "graph screen requires a priced, improving rewrite",
                )]
            })?;
        Some((keys, Measurement::read(0, &image)?))
    } else {
        None
    };
    let mut sites = match &discovery {
        Some((sites, _)) => sites.iter().map(String::as_str).collect::<Vec<_>>(),
        None => keys.split(',').collect(),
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
    let mut rows = Vec::new();
    for mask in 0..1 << sites.len() {
        let scope = begin(mask)?;
        let (image, _) = probe()?;
        if !scope.matches_plan() {
            return Err(vec![Diagnostic::error(format!(
                "graph frontier mask {mask} requires each named rewrite exactly once"
            ))]);
        }
        let row = Measurement::read(mask, &image)?;
        if mask == 0
            && discovery
                .as_ref()
                .is_some_and(|(_, baseline)| baseline != &row)
        {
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
    let mask = winner(&rows).mask;
    Ok((begin(mask)?, rows.swap_remove(mask)))
}

#[cfg(test)]
mod tests {
    use super::*;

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
