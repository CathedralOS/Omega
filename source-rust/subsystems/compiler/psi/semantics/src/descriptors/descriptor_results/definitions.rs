// Structural place definition resolution for `DescriptorMachine` adaptation.
//
// `adapt_places` sorts and deduplicates a `TerminalMachine`'s `structural_places`
// and resolves each place into a `DescriptorPlace`, its `place_types` entry, and
// whether its owned storage is retained (non-unrestricted multiplicity). To keep
// adaptation linear in machine size, `Definitions::new` scans the machine's
// operations at most once — and only when the machine actually declares
// `OperationResult` or `ByteSequenceLiteral` places — then indexes parameters,
// blocks, producers, and literals in `DefinitionRows`. Contiguous ID sequences
// address the backing vector directly; sparse or repeated IDs sort stably so
// declaration order is preserved among duplicate owners.
//
// Provenance: unit tests in `definitions/tests.rs` verify linear operation-scan
// scaling, setup-error refusals for missing or ambiguous owners, and
// declaration-order tie-breaking.

use super::{DescriptorDefinition, DescriptorMachine, DescriptorPlace};
use arena::NumericId;
use semantic_vocabulary::{BlockId, OperationId, PlaceId, StructuralPlaceKind, StructuralTypeId};
use std::borrow::Cow;
use terminal_psi::{
    Block, OperationKind, StructuralOperationResult, StructuralParameterDeclaration,
    StructuralPlaceDeclaration, StructuralResultDeclaration, TerminalMachine,
};

/// Dense identities address the body-local vector directly. Sparse or repeated
/// identities need a sorted lookup. Both representations retain every match.
struct DefinitionRows<Id, T> {
    rows: Vec<(Id, T)>, // Direct-indexed when `dense_start` is Some; stably sorted by `Id` otherwise.
    dense_start: Option<u64>, // Starting raw ID when rows form a contiguous 1-per-ID sequence.
}

impl<Id: NumericId, T> DefinitionRows<Id, T> {
    fn new(mut rows: Vec<(Id, T)>) -> Self {
        if rows.len() <= 1 {
            let dense_start = rows.first().map(|row| row.0.get());
            return Self { rows, dense_start };
        }
        let dense_start = rows.first().map(|row| row.0.get()).filter(|start| {
            rows.iter()
                .enumerate()
                .all(|(index, (id, _))| id.get().checked_sub(*start) == Some(index as u64))
        });
        if dense_start.is_none() && !rows.is_sorted_by_key(|row| row.0) {
            // Preserve declaration order among owners of the same place.
            rows.sort_by_key(|row| row.0);
        }
        Self { rows, dense_start }
    }

    fn matches(&self, id: Id) -> &[(Id, T)] {
        if self.rows.is_empty() {
            return &[];
        }
        if let Some(start) = self.dense_start {
            return id
                .get()
                .checked_sub(start)
                .and_then(|offset| usize::try_from(offset).ok())
                .and_then(|index| self.rows.get(index))
                .map_or(&[], std::slice::from_ref);
        }
        let start = self.rows.partition_point(|row| row.0 < id);
        let tail = &self.rows[start..];
        &tail[..tail.partition_point(|row| row.0 == id)]
    }
}

struct Definitions<'a> {
    entry: BlockId, // Machine entry block; entry block parameters are not retained arrival places.
    result: Option<&'a StructuralResultDeclaration>, // Declared structural return place, if any.
    parameters: DefinitionRows<PlaceId, (Option<usize>, &'a StructuralParameterDeclaration)>, // `Some(ordinal)` for machine parameters, `None` for block parameters.
    blocks: DefinitionRows<BlockId, &'a Block>, // Populated only when the machine declares at least one `BlockParameter`.
    producers: DefinitionRows<OperationId, Option<&'a StructuralOperationResult>>, // Includes non-structural ops as `None` so duplicate IDs fail closed.
    literals: DefinitionRows<PlaceId, ()>, // Destinations of `EstablishByteSequenceLiteral` operations.
}

impl<'a> Definitions<'a> {
    fn new(machine: &'a TerminalMachine) -> Self {
        let parameters = machine
            .structural_parameters
            .iter()
            .enumerate()
            .map(|(ordinal, parameter)| (parameter.place, (Some(ordinal), parameter)))
            .chain(
                machine
                    .block_structural_parameters()
                    .map(|parameter| (parameter.place, (None, parameter))),
            )
            .collect();
        let mut needs_blocks = false;
        let mut needs_producer = false;
        let mut needs_literal = false;
        for row in &machine.structural_places {
            match row.kind {
                StructuralPlaceKind::BlockParameter { .. } => needs_blocks = true,
                StructuralPlaceKind::OperationResult { .. } => needs_producer = true,
                StructuralPlaceKind::ByteSequenceLiteral { .. } => needs_literal = true,
                StructuralPlaceKind::Parameter { .. }
                | StructuralPlaceKind::Result
                | StructuralPlaceKind::ProviderAttachment { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. } => {}
            }
        }
        let mut producers = if needs_producer {
            Vec::with_capacity(
                machine
                    .blocks
                    .iter()
                    .map(|block| block.operations.len())
                    .sum(),
            )
        } else {
            Vec::new()
        };
        let mut literals = Vec::new();
        if needs_producer || needs_literal {
            for operation in machine.operations() {
                #[cfg(test)]
                OPERATION_VISITS.set(OPERATION_VISITS.get() + 1);
                if needs_producer {
                    // A scalar or unit producer with the same ID also makes a result ambiguous.
                    producers.push((operation.id, operation.result.structural()));
                }
                if needs_literal
                    && let OperationKind::EstablishByteSequenceLiteral { destination, .. } =
                        operation.kind
                {
                    literals.push((destination, ()));
                }
            }
        }
        let blocks = if needs_blocks {
            machine
                .blocks
                .iter()
                .map(|block| (block.id, block))
                .collect()
        } else {
            Vec::new()
        };
        Self {
            entry: machine.entry,
            result: machine.result.structural(),
            parameters: DefinitionRows::new(parameters),
            blocks: DefinitionRows::new(blocks),
            producers: DefinitionRows::new(producers),
            literals: DefinitionRows::new(literals),
        }
    }

    fn resolve(
        &self,
        place: &StructuralPlaceDeclaration,
    ) -> Option<(DescriptorDefinition, Option<StructuralTypeId>, Option<bool>)> {
        let owners = self.parameters.matches(place.id);
        let (definition, owned_retained) = match place.kind {
            StructuralPlaceKind::Parameter { position } => {
                let mut matching = owners.iter().filter_map(|(_, (ordinal, parameter))| {
                    ordinal
                        .filter(|_| parameter.position == position)
                        .map(|ordinal| (ordinal, parameter))
                });
                let (ordinal, parameter) = matching.next()?;
                if matching.next().is_some() {
                    return None;
                }
                let retained = (owners.len() == 1 && ordinal == position as usize).then_some(
                    parameter.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted,
                );
                (
                    DescriptorDefinition::Parameter {
                        position: ordinal,
                        access: parameter.access,
                        structural_type: parameter.structural_type,
                    },
                    retained,
                )
            }
            StructuralPlaceKind::BlockParameter { block, position } => {
                let [(_, owner)] = self.blocks.matches(block) else {
                    return None;
                };
                let parameter = owner.structural_parameters.get(position as usize)?;
                if parameter.place != place.id {
                    return None;
                }
                let retained = (block != self.entry
                    && parameter.position == position
                    && matches!(owners, [(_, (None, _))]))
                .then_some(
                    parameter.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted,
                );
                (
                    DescriptorDefinition::Arrival {
                        access: parameter.access,
                    },
                    retained,
                )
            }
            StructuralPlaceKind::ByteSequenceLiteral { .. } => {
                let [_] = self.literals.matches(place.id) else {
                    return None;
                };
                (DescriptorDefinition::Literal, Some(false))
            }
            StructuralPlaceKind::OperationResult {
                producer,
                structural_type,
            } => {
                let [(_, Some(result))] = self.producers.matches(producer) else {
                    return None;
                };
                if result.place != place.id || result.structural_type != structural_type {
                    return None;
                }
                (
                    DescriptorDefinition::Local,
                    Some(result.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted),
                )
            }
            StructuralPlaceKind::TrivialAffineLocal { .. } => {
                (DescriptorDefinition::Local, Some(true))
            }
            _ => (DescriptorDefinition::Local, None),
        };
        let value_type = owners
            .first()
            .map(|(_, (_, parameter))| parameter.structural_type)
            .or_else(|| match place.kind {
                StructuralPlaceKind::Result => self
                    .result
                    .filter(|result| result.place == place.id)
                    .map(|result| result.structural_type),
                _ => place.kind.produced_structural_type(),
            });
        Some((definition, value_type, owned_retained))
    }
}

pub(super) fn adapt_places<'a>(
    machine: &'a TerminalMachine,
    graph: &mut DescriptorMachine,
) -> Option<(
    Cow<'a, [StructuralPlaceDeclaration]>,
    super::FlatIdMap<PlaceId, bool>,
)> {
    let mut places = Cow::Borrowed(machine.structural_places.as_slice());
    let mut owned_place_retained = super::FlatIdMap::new();
    if places.is_empty() {
        return Some((places, owned_place_retained));
    }
    if !places.is_sorted_by_key(|place| place.id) {
        places.to_mut().sort_unstable_by_key(|place| place.id);
    }
    if places.windows(2).any(|pair| pair[0].id == pair[1].id) {
        return None;
    }
    let definitions = Definitions::new(machine);
    graph.places.reserve(places.len());
    for place in places.iter() {
        let (definition, ty, owned_retained) = definitions.resolve(place)?;
        graph.places.push(DescriptorPlace {
            producer: None,
            place: place.id,
            definition,
        });
        if let Some(ty) = ty {
            graph.place_types.insert(place.id, ty);
        }
        if let Some(retained) = owned_retained {
            owned_place_retained.insert(place.id, retained);
        }
    }
    Some((places, owned_place_retained))
}

#[cfg(test)]
thread_local! {
    static OPERATION_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
mod tests;
