// Unit tests verifying that `CutIndex::require_transition` accepts a unique
// matching source view and rejects missing or ambiguous matches.

use super::*;

#[test]
fn incoming_cut_requires_one_matching_source_view() {
    let site = VirtualFixedConstraintSite::Operand {
        position: selected_instructions::LivenessPosition(4),
        point: selected_instructions::LiveRangePoint(8),
        instruction: selected_instructions::SelectedInstructionId(2),
        operand: 0,
        access: RegisterOperandAccess::Use,
    };
    let destination = RegisterViewId(3);
    let transitions =
        [RegisterViewId(1), RegisterViewId(2)].map(|from_view| EntryFixedViewTransition {
            from_view,
            to_site: site,
            to_view: destination,
        });
    let cuts = CutIndex::new(&[], &transitions);
    let check = |views: &[u16]| {
        let mut sources: Vec<RegisterViewId> = views.iter().copied().map(RegisterViewId).collect();
        sources.sort_unstable();
        sources.dedup();
        cuts.require_transition(0, 1, &sources, site, destination)
    };
    assert!(check(&[1, 4]).is_ok());
    for rejected in [&[4][..], &[1, 2][..]] {
        assert!(matches!(
            check(rejected),
            Err(
                FixedPrecoloredSplitRequirementError::UnauthenticatedDomainBreak {
                    function: 0,
                    register: 1,
                    point: 8,
                }
            )
        ));
    }
}
