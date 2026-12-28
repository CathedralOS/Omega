// Shared Stage-03 non-aliasing and disjointness proofs for counted loops.
//
// `proves_stage03_disjointness` is the single authority used by both
// `auto_vectorize` and `loop_optimization` diagnostics. It fails closed
// whenever structural ownership contracts are missing, the destination is not
// exclusively borrowed or owned, or any source place aliases the destination
// or lacks a declared parameter/local identity.

use semantic_vocabulary::PlaceId;
use target_vocabulary::{LegalizedCallUnitParameter, LegalizedStructuralContract};
use terminal_psi::{ByteSequenceCarrier, StructuralAccess, StructuralTypeShape};

/// Reason a loop failed Stage-03 destination/source disjointness verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DependenceRefusalReason {
    EmptySources,
    DestinationAliasesSource { place: PlaceId },
    MissingStructuralContract,
    DestinationNotExclusiveParameter { place: PlaceId },
    UnprovedSourcePlace { place: PlaceId },
}

/// Classification of Stage-03 non-aliasing between a destination and source places.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoopDependenceVerdict {
    ExclusiveDestinationDisjointSources {
        destination_place: PlaceId,
        source_count: usize,
    },
    Refused(DependenceRefusalReason),
}

impl LoopDependenceVerdict {
    pub const fn is_disjoint(self) -> bool {
        matches!(self, Self::ExclusiveDestinationDisjointSources { .. })
    }
}

/// Return true when `parameter` carries Stage-03 exclusive write ownership
/// (either direct `MutableBorrow` / `WriteOnlyBorrow` / `Owned` access or a
/// mutable view descriptor whose structural type carries exclusive access).
pub fn parameter_is_exclusive(
    structural: &LegalizedStructuralContract,
    parameter: &LegalizedCallUnitParameter,
) -> bool {
    if matches!(
        parameter.semantic.access,
        StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
            | StructuralAccess::Owned
    ) {
        return true;
    }
    structural
        .structural_type(parameter.semantic.structural_type)
        .is_some_and(|declaration| {
            matches!(
                declaration.shape,
                StructuralTypeShape::ElementView {
                    access: Some(
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    ),
                    ..
                } | StructuralTypeShape::ByteSequence(
                    ByteSequenceCarrier::BorrowedView {
                        access: Some(
                            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                        ),
                    } | ByteSequenceCarrier::BoundedView {
                        access: Some(
                            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                        ),
                        ..
                    }
                )
            )
        })
}

/// Return true when `structural` declares at least one exclusive parameter.
pub fn has_exclusive_structural_parameter(
    structural: Option<&LegalizedStructuralContract>,
) -> bool {
    structural.is_some_and(|contract| {
        contract
            .parameters
            .iter()
            .any(|parameter| parameter_is_exclusive(contract, parameter))
    })
}

/// Classify Stage-03 non-aliasing / disjointness between `destination_place`
/// and all `source_places`, returning the exact refusal reason on failure.
pub fn classify_stage03_disjointness(
    structural: Option<&LegalizedStructuralContract>,
    destination_place: PlaceId,
    source_places: &[PlaceId],
) -> LoopDependenceVerdict {
    if source_places.is_empty() {
        return LoopDependenceVerdict::Refused(DependenceRefusalReason::EmptySources);
    }
    // 1. Written place must be strictly distinct from every read place.
    if source_places.contains(&destination_place) {
        return LoopDependenceVerdict::Refused(DependenceRefusalReason::DestinationAliasesSource {
            place: destination_place,
        });
    }
    let Some(structural) = structural else {
        return LoopDependenceVerdict::Refused(DependenceRefusalReason::MissingStructuralContract);
    };

    // 2. Written place must be a Stage-03 exclusively borrowed or owned parameter
    //    (either direct MutableBorrow/WriteOnlyBorrow/Owned access, or a mutable
    //    view descriptor whose structural type carries MutableBorrow/WriteOnlyBorrow).
    let destination_parameter = structural
        .parameters
        .iter()
        .find(|parameter| parameter.semantic.place == destination_place);
    let destination_is_exclusive = destination_parameter
        .is_some_and(|parameter| parameter_is_exclusive(structural, parameter));
    if !destination_is_exclusive {
        return LoopDependenceVerdict::Refused(
            DependenceRefusalReason::DestinationNotExclusiveParameter {
                place: destination_place,
            },
        );
    }

    // 3. Every read place must be a distinct structural parameter (guaranteed
    //    non-aliasing with an ExclusiveBorrow/Owned parameter by Stage 03) or
    //    a distinct declared local place.
    for &source_place in source_places {
        let is_parameter = structural
            .parameters
            .iter()
            .any(|parameter| parameter.semantic.place == source_place);
        let is_local = structural
            .structural_places
            .iter()
            .any(|place| place.id == source_place);
        if !is_parameter && !is_local {
            return LoopDependenceVerdict::Refused(DependenceRefusalReason::UnprovedSourcePlace {
                place: source_place,
            });
        }
    }

    LoopDependenceVerdict::ExclusiveDestinationDisjointSources {
        destination_place,
        source_count: source_places.len(),
    }
}

/// Verify Stage-03 non-aliasing / disjointness between `dst_place` and all `src_places`.
pub fn proves_stage03_disjointness(
    structural: Option<&LegalizedStructuralContract>,
    destination_place: PlaceId,
    source_places: &[PlaceId],
) -> bool {
    classify_stage03_disjointness(structural, destination_place, source_places).is_disjoint()
}
