//! The declarations and edge arguments of one machine's structural block inputs.
//! A source lineage identifies an edge operand. Its contents and any captured
//! backing are established at the actual edge whenever a storage query follows it.

use super::super::*;
use std::cell::OnceCell;

#[derive(Default)]
pub(in crate::storage::places) struct Arrival {
    borrowed: OnceCell<bool>,
    sources: OnceCell<Vec<(BlockId, Lineage)>>,
}

impl Storage<'_> {
    pub(in crate::storage::places) fn is_borrowed_arrival(
        &self,
        root: PlaceId,
        concerns: Construct,
    ) -> Checked<bool> {
        let StructuralPlaceKind::BlockParameter { block, position } =
            self.root_kind(root, concerns)?
        else {
            return Ok(false);
        };
        let Some(target) = self.lowered.blocks.get(index(block.get())) else {
            return Ok(false);
        };
        let position = position as usize;
        if target
            .structural_parameters
            .get(position)
            .is_none_or(|parameter| parameter.place != root)
        {
            return Ok(false);
        }
        let slot = &self.arrivals[index(block.get())][position];
        Ok(*slot.borrowed.get_or_init(|| {
            terminal_semantics::arrival_parameter(self.lowered, root).is_some_and(|parameter| {
                parameter.access != StructuralAccess::Owned
                    && !self.type_index.is_descriptor(parameter.structural_type)
            })
        }))
    }

    /// A folded call may give a borrowed view a different, call-local element
    /// ID. Follow its actual, checked block bindings back to the original
    /// element. A subslice keeps its source element. A cycle alone proves
    /// nothing about the storage that entered it.
    pub(in crate::storage::places) fn view_arrives_with_element(
        &self,
        view: &StructuralArgument,
        element: StructuralTypeId,
        concerns: Construct,
    ) -> Checked<bool> {
        if self.nominal_calls.is_empty() {
            return Ok(false);
        }
        let element_of = |place: &Lineage| {
            let ty = self.projection_type(place, concerns)?;
            match self.declaration(ty, concerns).ok()?.shape {
                StructuralTypeShape::ElementView { element, .. } => Some(element),
                _ => None,
            }
        };
        let mut pending = vec![self.argument(view, concerns)?];
        let mut seen = Vec::new();
        let mut entered = false;
        while let Some(place) = pending.pop() {
            match seen.binary_search(&place) {
                Ok(_) => continue,
                Err(pos) => seen.insert(pos, place.clone()),
            }
            let Some(selected) = element_of(&place) else {
                return Ok(false);
            };
            if selected == element {
                entered = true;
                continue;
            }
            if !place.segments.is_empty() {
                return Ok(false);
            }
            match self.root_kind(place.root, concerns)? {
                StructuralPlaceKind::BlockParameter { block, position } => {
                    self.visit_incoming_storage(
                        self.block(block)?,
                        position as usize,
                        concerns,
                        |_, actual| {
                            pending.push(actual.clone());
                            Ok(())
                        },
                    )?;
                }
                StructuralPlaceKind::OperationResult { producer, .. } => {
                    let operation = self.operation(producer, concerns)?;
                    let source = match &operation.kind {
                        OperationKind::EstablishElementView {
                            source,
                            region: terminal_psi::ElementViewRegion::WholeCollection,
                            ..
                        }
                        | OperationKind::ElementViewSubslice { source, .. } => {
                            self.argument(source, concerns)?
                        }
                        OperationKind::StructuralLeafCopy { source, path } => {
                            self.stored_at(*source, path, concerns)?
                        }
                        OperationKind::StructuralCaseLeafCopy { source, path } => {
                            self.canonical_stored_at(*source, path, concerns)?
                        }
                        _ => return Ok(false),
                    };
                    if element_of(&source) != Some(selected) {
                        return Ok(false);
                    }
                    pending.push(source);
                }
                _ => return Ok(false),
            }
        }
        Ok(entered)
    }

    /// Visit every incoming binding of one block input in checker order.
    /// Retain its argument lineages only after each edge and its requested
    /// observation have been checked.
    pub(in crate::storage::places) fn visit_incoming_storage(
        &self,
        target: &Block,
        position: usize,
        concerns: Construct,
        mut visit: impl FnMut(BlockId, &Lineage) -> Checked<()>,
    ) -> Checked<()> {
        let slot = &self.arrivals[index(target.id.get())][position].sources;
        if let Some(sources) = slot.get() {
            for (predecessor, source) in sources {
                visit(*predecessor, source)?;
            }
            return Ok(());
        }
        let parameter = &target.structural_parameters[position];
        let mut predecessors = self.graph.predecessors(target.id)?.to_vec();
        if predecessors.len() > 1 {
            if !predecessors.is_sorted() {
                predecessors.sort_unstable();
            }
            predecessors.dedup();
        }
        let mut sources = Vec::new();
        for predecessor in predecessors {
            let terminator = &self.block(predecessor)?.terminator;
            let successors = terminator.successor_edges();
            let bindings = terminator.successor_block_arguments();
            if successors.len() != bindings.len() {
                return Err(self.foreign(concerns, "an edge has no complete binding roster"));
            }
            for ((edge, into), arguments) in successors.into_iter().zip(bindings) {
                if into != target.id {
                    continue;
                }
                if arguments.len() != target.structural_parameters.len() {
                    return Err(self.foreign(
                        Construct::Edge(edge),
                        "structural edge arguments differ from the target telescope",
                    ));
                }
                let argument = &arguments[position];
                if !terminal_psi::structural_access_covers(argument.access, parameter.access) {
                    return Err(self.foreign(
                        Construct::Edge(edge),
                        "a structural edge argument has insufficient access",
                    ));
                }
                let source = self.argument(argument, Construct::Edge(edge))?;
                if !terminal_semantics::successor_argument_carrier_matches(
                    self.types,
                    Some((
                        terminal_semantics::calls::NominalTailCalls {
                            module: self.module,
                            caller: self.lowered,
                            rows: self.nominal_calls,
                        },
                        terminator,
                    )),
                    self.root_type(argument.place, Construct::Edge(edge))?,
                    argument,
                    parameter,
                ) {
                    return Err(self.foreign(
                        Construct::Edge(edge),
                        "a structural edge argument has another type",
                    ));
                }
                visit(predecessor, &source)?;
                sources.push((predecessor, source));
            }
        }
        if sources.is_empty() {
            return Err(self.foreign(concerns, "a block formal has no incoming binding"));
        }
        slot.get_or_init(|| sources);
        Ok(())
    }
}
