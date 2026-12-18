// Validates task suspension crossing identities, canonical ordering, and
// uniqueness of live places and claims across suspension points.

use super::TaskPlanDiagnostic;
use semantic_vocabulary::{ClaimId, SuspensionCrossingId};
use terminal_psi::{TerminalTaskActivationDemand, TerminalTaskSuspensionCrossing};

pub(super) fn validate_crossing_identities(
    crossings: &[TerminalTaskSuspensionCrossing],
) -> Result<(), TaskPlanDiagnostic> {
    for crossing in crossings {
        for live in &crossing.live_carry {
            if live.place == 0 {
                return Err(TaskPlanDiagnostic(
                    "normalized live-carry-place identity cannot be zero".into(),
                ));
            }
            if live.value_type == 0 {
                return Err(TaskPlanDiagnostic(
                    "normalized live-carry-type identity cannot be zero".into(),
                ));
            }
            if live
                .claims
                .iter()
                .any(|claim| ClaimId::new(*claim).is_none())
            {
                return Err(TaskPlanDiagnostic(
                    "task carry claim has zero identity".into(),
                ));
            }
        }
        if SuspensionCrossingId::new(crossing.identity).is_none() {
            return Err(TaskPlanDiagnostic("task crossing has zero identity".into()));
        }
    }
    Ok(())
}

const LINEAR_UNIQUE_THRESHOLD: usize = 16;

// Fast-path check for strictly increasing order avoids allocating in the
// canonical case; small unsorted slices scan quadratically to stay off the heap.
fn has_duplicate_places(live_carry: &[terminal_psi::TerminalTaskLiveCarry]) -> bool {
    if live_carry.len() <= 1 {
        return false;
    }
    if live_carry
        .windows(2)
        .all(|pair| pair[0].place < pair[1].place)
    {
        return false;
    }
    if live_carry.len() <= LINEAR_UNIQUE_THRESHOLD {
        return live_carry.iter().enumerate().any(|(live_index, live)| {
            live_carry[..live_index]
                .iter()
                .any(|prior| prior.place == live.place)
        });
    }
    let mut places: Vec<u64> = live_carry.iter().map(|live| live.place).collect();
    places.sort_unstable();
    places.windows(2).any(|pair| pair[0] == pair[1])
}

fn has_duplicate_claims(claims: &[u64]) -> bool {
    if claims.len() <= 1 {
        return false;
    }
    if claims.windows(2).all(|pair| pair[0] < pair[1]) {
        return false;
    }
    if claims.len() <= LINEAR_UNIQUE_THRESHOLD {
        return claims
            .iter()
            .enumerate()
            .any(|(claim_index, claim)| claims[..claim_index].contains(claim));
    }
    let mut sorted = claims.to_vec();
    sorted.sort_unstable();
    sorted.windows(2).any(|pair| pair[0] == pair[1])
}

pub(super) fn validate_crossings(
    demand: &TerminalTaskActivationDemand,
) -> Result<(), TaskPlanDiagnostic> {
    if demand.may_suspend && demand.crossings.is_empty() {
        return Err(TaskPlanDiagnostic(
            "a suspending activation has no canonical suspension crossings".into(),
        ));
    }
    if !demand.may_suspend && !demand.crossings.is_empty() {
        return Err(TaskPlanDiagnostic(
            "a non-suspending activation cannot publish suspension crossings".into(),
        ));
    }
    let mut previous_crossing = None;
    for crossing in &demand.crossings {
        if previous_crossing == Some(crossing.identity) {
            return Err(TaskPlanDiagnostic(
                "canonical suspension crossings carry a duplicate crossing identity".into(),
            ));
        }
        if previous_crossing.is_some_and(|previous| crossing.identity < previous) {
            return Err(TaskPlanDiagnostic(
                "canonical suspension crossings are not in canonical identity order".into(),
            ));
        }
        previous_crossing = Some(crossing.identity);
        if has_duplicate_places(&crossing.live_carry) {
            return Err(TaskPlanDiagnostic(
                "a canonical suspension crossing carries duplicate live places".into(),
            ));
        }
        for live in &crossing.live_carry {
            if has_duplicate_claims(&live.claims) {
                return Err(TaskPlanDiagnostic(
                    "a live place at a suspension crossing carries a duplicate claim".into(),
                ));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unique_place_and_claim_helpers_handle_sorted_unsorted_and_duplicates_past_threshold() {
        let sorted_claims: Vec<u64> = (1..=48).collect();
        assert!(!has_duplicate_claims(&sorted_claims));

        let mut reversed_claims = sorted_claims.clone();
        reversed_claims.reverse();
        assert!(!has_duplicate_claims(&reversed_claims));

        let mut dup_claims = reversed_claims.clone();
        dup_claims[30] = dup_claims[5];
        assert!(has_duplicate_claims(&dup_claims));

        let sorted_places: Vec<terminal_psi::TerminalTaskLiveCarry> = (1..=48)
            .map(|place| terminal_psi::TerminalTaskLiveCarry {
                place,
                value_type: 1,
                storage: terminal_psi::TerminalTaskCarryStorage::Local,
                claims: Vec::new(),
            })
            .collect();
        assert!(!has_duplicate_places(&sorted_places));

        let mut reversed_places = sorted_places.clone();
        reversed_places.reverse();
        assert!(!has_duplicate_places(&reversed_places));

        let mut dup_places = reversed_places.clone();
        dup_places[25].place = dup_places[3].place;
        assert!(has_duplicate_places(&dup_places));
    }
}
