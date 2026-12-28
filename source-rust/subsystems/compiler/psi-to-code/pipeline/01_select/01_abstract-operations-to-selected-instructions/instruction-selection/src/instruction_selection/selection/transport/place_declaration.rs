// Queries legalized structural place declarations and block-parameter arrival
// sites for transport planning.

use std::cell::Cell;

use legalized_operations::LegalizedStructuralContract;
use semantic_vocabulary::{BlockId, OperationId, PlaceId, StructuralPlaceKind, StructuralTypeId};
use terminal_psi::StructuralParameterDeclaration;

#[derive(Clone, Copy)]
struct VerifiedFunctionPlaces {
    function: *const legalized_operations::LegalizedScalarFunction,
    contract: *const LegalizedStructuralContract,
    places_unique: bool,
    parameters_unique: bool,
    graph_accepted: Option<bool>,
}

thread_local! {
    static VERIFIED_FUNCTION_PLACES: Cell<Option<VerifiedFunctionPlaces>> = const { Cell::new(None) };
}

/// Scoped RAII witness asserting whether the active function's
/// `structural_places` and structural parameter rosters contain duplicate IDs,
/// turning per-operand uniqueness scans inside `select_function` into O(1).
pub(crate) struct ScopedVerifiedFunctionPlaces {
    previous: Option<VerifiedFunctionPlaces>,
}

impl Drop for ScopedVerifiedFunctionPlaces {
    fn drop(&mut self) {
        VERIFIED_FUNCTION_PLACES.with(|cell| cell.set(self.previous));
    }
}

pub(crate) fn verify_function_places(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
) -> ScopedVerifiedFunctionPlaces {
    let previous = VERIFIED_FUNCTION_PLACES.with(|cell| cell.get());
    let next = source.structural.as_ref().map(|contract| {
        let places_unique = are_places_unique(
            contract.structural_places.iter().map(|row| row.id),
            contract.structural_places.len(),
        );
        let has_block_parameters = source
            .blocks
            .iter()
            .any(|block| !block.structural_parameters.is_empty());
        let parameters_unique = if !has_block_parameters {
            are_places_unique(
                contract.parameters.iter().map(|row| row.semantic.place),
                contract.parameters.len(),
            )
        } else {
            let total = contract.parameters.len()
                + source
                    .blocks
                    .iter()
                    .map(|block| block.structural_parameters.len())
                    .sum::<usize>();
            are_places_unique(
                contract
                    .parameters
                    .iter()
                    .map(|row| row.semantic.place)
                    .chain(source.block_structural_parameters().map(|row| row.place)),
                total,
            )
        };
        VerifiedFunctionPlaces {
            function: std::ptr::from_ref(&**source),
            contract: std::ptr::from_ref(contract),
            places_unique,
            parameters_unique,
            graph_accepted: None,
        }
    });
    VERIFIED_FUNCTION_PLACES.with(|cell| cell.set(next));
    ScopedVerifiedFunctionPlaces { previous }
}

fn are_places_unique(iter: impl Iterator<Item = PlaceId>, expected_len: usize) -> bool {
    if expected_len <= 1 {
        return true;
    }
    let mut ids = Vec::with_capacity(expected_len);
    let mut strictly_ascending = true;
    let mut prev: Option<PlaceId> = None;
    for id in iter {
        if prev.is_some_and(|previous| id <= previous) {
            strictly_ascending = false;
        }
        prev = Some(id);
        ids.push(id);
    }
    if strictly_ascending {
        return true;
    }
    ids.sort_unstable();
    ids.windows(2).all(|pair| pair[0] != pair[1])
}

/// Returns `(places_unique, parameters_unique)` if `source` is the active
/// function guarded by `verify_function_places`.
#[inline]
pub(crate) fn active_place_uniqueness(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
) -> Option<(bool, bool)> {
    let contract = source.structural.as_ref()?;
    let active = VERIFIED_FUNCTION_PLACES.with(|cell| cell.get())?;
    (std::ptr::eq(active.function, std::ptr::from_ref(&**source))
        && std::ptr::eq(active.contract, std::ptr::from_ref(contract)))
    .then_some((active.places_unique, active.parameters_unique))
}

/// Evaluates `structural_unit_input::accepts_graph` at most once per active
/// function guarded by `verify_function_places`, avoiding repeated full
/// `CallPlan` re-evaluation on every borrowed call argument.
#[inline]
pub(crate) fn active_graph_accepted(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
) -> bool {
    let Some(contract) = source.structural.as_ref() else {
        return true;
    };
    let active_match = VERIFIED_FUNCTION_PLACES.with(|cell| {
        let active = cell.get()?;
        (std::ptr::eq(active.function, std::ptr::from_ref(&**source))
            && std::ptr::eq(active.contract, std::ptr::from_ref(contract)))
        .then_some(active)
    });
    if let Some(active) = active_match
        && let Some(accepted) = active.graph_accepted
    {
        return accepted;
    }
    let parameters =
        crate::instruction_selection::structural_inputs::structural_unit_input::parameter_views(
            contract,
        );
    let accepted =
        crate::instruction_selection::structural_inputs::structural_unit_input::accepts_graph(
            &source.call_plan,
            &parameters,
            source.geometry(),
        );
    if let Some(mut active) = active_match {
        active.graph_accepted = Some(accepted);
        VERIFIED_FUNCTION_PLACES.with(|cell| cell.set(Some(active)));
    }
    accepted
}

pub(crate) fn declares_operation_result(
    contract: &LegalizedStructuralContract,
    place: PlaceId,
    producer: OperationId,
    structural_type: StructuralTypeId,
) -> bool {
    contract
        .structural_place(place)
        .and_then(|declaration| declaration.kind.as_operation_result())
        == Some((producer, structural_type))
}

pub(crate) fn declares_block_parameter(
    contract: &LegalizedStructuralContract,
    place: PlaceId,
    block: BlockId,
    position: u32,
) -> bool {
    contract.structural_place(place).is_some_and(|declaration| {
        declaration.kind == StructuralPlaceKind::BlockParameter { block, position }
    })
}

pub(crate) fn arrivals<'a>(
    source: &'a crate::instruction_selection::native_geometry::NativeFunction<'a>,
    place: PlaceId,
) -> impl Iterator<Item = (BlockId, &'a StructuralParameterDeclaration)> + 'a {
    source.blocks.iter().flat_map(move |block| {
        block
            .structural_parameters
            .iter()
            .filter(move |parameter| parameter.place == place)
            .map(move |parameter| (block.id, parameter))
    })
}
