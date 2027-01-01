// Unified read-only view over one machine's body, preferring `Psi::machine_body`
// (`(&WaveBodySlab, MachineBodySpan)`) whenever `module.wave_bodies` is populated
// and reading `TerminalMachine::blocks` only during transition when `wave_bodies`
// is empty.

use std::borrow::Cow;
use std::ops::ControlFlow;

use semantic_vocabulary::{BlockId, OperationId, PlaceId, StructuralPlaceKind, StructuralTypeId};
use terminal_psi::machines::body_slab::{
    BlockFields, MachineBodySpan, OperationHeader, ResultFields, TermTag, WaveBodySlab,
};
use terminal_psi::{
    Block, Operation, StructuralOperationResult, StructuralParameterDeclaration, TerminalMachine,
    TerminalModule, Terminator, ValueDeclaration,
};

#[derive(Clone, Copy)]
pub(crate) enum MachineBodyView<'a> {
    Blocks(&'a [Block]),
    Slab {
        slab: &'a WaveBodySlab,
        span: MachineBodySpan,
    },
}

/// Zero-copy cursor naming one operation inside a [`MachineBodyView`], avoiding
/// `WaveBodySlab` operation decoding on hot VM paths unless a cold bailout fires.
#[derive(Clone, Copy)]
pub(crate) struct LazyOperation<'a> {
    body: MachineBodyView<'a>,
    block_index: usize,
    operation_index: usize,
}

impl<'a> LazyOperation<'a> {
    #[inline]
    pub(crate) fn new(
        body: MachineBodyView<'a>,
        block_index: usize,
        operation_index: usize,
    ) -> Self {
        Self {
            body,
            block_index,
            operation_index,
        }
    }

    #[inline]
    pub(crate) fn resolve(self) -> Option<Cow<'a, Operation>> {
        self.body
            .operation_at(self.block_index, self.operation_index)
    }
}

/// Resolve a machine's body view by slot in `module.machines`.
#[inline]
pub(crate) fn machine_body_in_module(
    module: &TerminalModule,
    slot: usize,
) -> Option<MachineBodyView<'_>> {
    if !module.wave_bodies.is_empty() {
        let (slab, span) = module.machine_body(slot)?;
        Some(MachineBodyView::Slab { slab, span })
    } else {
        Some(MachineBodyView::Blocks(&module.machines.get(slot)?.blocks))
    }
}

impl<'a> MachineBodyView<'a> {
    #[inline]
    pub(crate) fn block_count(self) -> usize {
        match self {
            Self::Blocks(blocks) => blocks.len(),
            Self::Slab { span, .. } => span.blocks_len as usize,
        }
    }

    #[inline]
    pub(crate) fn block_id_at(self, block_index: usize) -> Option<BlockId> {
        match self {
            Self::Blocks(blocks) => blocks.get(block_index).map(|block| block.id),
            Self::Slab { slab, span } => (block_index < span.blocks_len as usize)
                .then(|| slab.block_fields(span, block_index).id),
        }
    }

    /// Mirrors `TerminalMachine::block_slot` across both block lists and wave slabs.
    #[inline]
    pub(crate) fn block_slot(self, target: BlockId) -> Option<usize> {
        let count = self.block_count();
        if let Ok(slot) = usize::try_from(target.get() - 1)
            && slot < count
            && self.block_id_at(slot) == Some(target)
        {
            return Some(slot);
        }
        (0..count).find(|&slot| self.block_id_at(slot) == Some(target))
    }

    #[inline]
    pub(crate) fn block_fields(self, block_index: usize) -> Option<BlockFields<'a>> {
        match self {
            Self::Blocks(blocks) => {
                let block = blocks.get(block_index)?;
                Some(BlockFields {
                    id: block.id,
                    parameters: &block.parameters,
                    structural_parameters: &block.structural_parameters,
                    erased_scalar_formals: &block.erased_scalar_formals,
                    erased_proof_formals: &block.erased_proof_formals,
                    assembly_exit: block.assembly_exit.as_ref(),
                })
            }
            Self::Slab { slab, span } => (block_index < span.blocks_len as usize)
                .then(|| slab.block_fields(span, block_index)),
        }
    }

    #[inline]
    pub(crate) fn block_fields_by_id(self, target: BlockId) -> Option<BlockFields<'a>> {
        let slot = self.block_slot(target)?;
        self.block_fields(slot)
    }

    #[inline]
    pub(crate) fn block_operation_count(self, block_index: usize) -> usize {
        match self {
            Self::Blocks(blocks) => blocks
                .get(block_index)
                .map_or(0, |block| block.operations.len()),
            Self::Slab { slab, span } => slab
                .blocks(span)
                .get(block_index)
                .map_or(0, |row| slab.block_ops(row).len()),
        }
    }

    #[inline]
    pub(crate) fn operation_at(
        self,
        block_index: usize,
        operation_index: usize,
    ) -> Option<Cow<'a, Operation>> {
        match self {
            Self::Blocks(blocks) => blocks
                .get(block_index)?
                .operations
                .get(operation_index)
                .map(Cow::Borrowed),
            Self::Slab { slab, span } => {
                let row = slab
                    .block_ops(slab.blocks(span).get(block_index)?)
                    .get(operation_index)?;
                Some(Cow::Owned(row.decode_operation(slab)))
            }
        }
    }

    #[inline]
    pub(crate) fn operation_at_block_id(
        self,
        block_id: BlockId,
        operation_index: usize,
    ) -> Option<Cow<'a, Operation>> {
        let slot = self.block_slot(block_id)?;
        self.operation_at(slot, operation_index)
    }

    #[inline]
    pub(crate) fn operation_header_at(
        self,
        block_index: usize,
        operation_index: usize,
    ) -> Option<OperationHeader<'a>> {
        match self {
            Self::Blocks(blocks) => blocks
                .get(block_index)?
                .operations
                .get(operation_index)
                .map(OperationHeader::from),
            Self::Slab { slab, span } => slab
                .block_ops(slab.blocks(span).get(block_index)?)
                .get(operation_index)
                .map(|row| row.header(slab)),
        }
    }

    #[inline]
    pub(crate) fn operation_header_at_block_id(
        self,
        block_id: BlockId,
        operation_index: usize,
    ) -> Option<OperationHeader<'a>> {
        let slot = self.block_slot(block_id)?;
        self.operation_header_at(slot, operation_index)
    }

    #[inline]
    pub(crate) fn terminator_at(self, block_index: usize) -> Option<Cow<'a, Terminator>> {
        match self {
            Self::Blocks(blocks) => blocks
                .get(block_index)
                .map(|block| Cow::Borrowed(&block.terminator)),
            Self::Slab { slab, span } => {
                let row = slab.blocks(span).get(block_index)?;
                Some(Cow::Owned(slab.terminator(row).decode_terminator(slab)))
            }
        }
    }

    #[inline]
    pub(crate) fn terminator_tag_at(self, block_index: usize) -> Option<TermTag> {
        match self {
            Self::Blocks(blocks) => blocks
                .get(block_index)
                .map(|block| terminator_tag(&block.terminator)),
            Self::Slab { slab, span } => {
                let row = slab.blocks(span).get(block_index)?;
                slab.terminator(row).term_tag()
            }
        }
    }

    #[inline]
    pub(crate) fn visit_successor_targets(
        self,
        block_index: usize,
        mut visit: impl FnMut(BlockId),
    ) {
        match self {
            Self::Blocks(blocks) => {
                if let Some(block) = blocks.get(block_index) {
                    for target in block.terminator.successor_target_iter() {
                        visit(target);
                    }
                }
            }
            Self::Slab { slab, span } => {
                if let Some(row) = slab.blocks(span).get(block_index) {
                    slab.terminator(row).visit_successor_targets(slab, visit);
                }
            }
        }
    }

    /// Mirrors `TerminalMachine::operation(id)` across both block lists and wave slabs.
    pub(crate) fn operation_by_id(self, id: OperationId) -> Option<Cow<'a, Operation>> {
        match self {
            Self::Blocks(blocks) => {
                let mut low_block = 0usize;
                let mut high_block = blocks.len();
                while low_block < high_block {
                    let middle_block = low_block + (high_block - low_block) / 2;
                    let mut candidate_block = middle_block;
                    while candidate_block < high_block
                        && blocks[candidate_block].operations.is_empty()
                    {
                        candidate_block += 1;
                    }
                    if candidate_block == high_block {
                        high_block = middle_block;
                    } else if blocks[candidate_block]
                        .operations
                        .last()
                        .is_some_and(|operation| operation.id < id)
                    {
                        low_block = candidate_block + 1;
                    } else {
                        high_block = candidate_block;
                    }
                }
                if let Some(block) = blocks.get(low_block)
                    && let Ok(index) = block
                        .operations
                        .binary_search_by_key(&id, |operation| operation.id)
                {
                    return Some(Cow::Borrowed(&block.operations[index]));
                }
                blocks
                    .iter()
                    .flat_map(|block| block.operations.iter())
                    .find(|operation| operation.id == id)
                    .map(Cow::Borrowed)
            }
            Self::Slab { slab, span } => {
                let ops = slab.ops(span);
                let found = ops
                    .binary_search_by_key(&id, |row| row.header(slab).id)
                    .ok()
                    .map(|index| &ops[index])
                    .or_else(|| ops.iter().find(|row| row.header(slab).id == id));
                found.map(|row| Cow::Owned(row.decode_operation(slab)))
            }
        }
    }

    /// Mirrors `TerminalMachine::producing_operation(place)`.
    #[inline]
    pub(crate) fn producing_operation(
        self,
        machine: &'a TerminalMachine,
        place: PlaceId,
    ) -> Option<(Cow<'a, Operation>, StructuralTypeId)> {
        let declaration = machine.structural_place(place)?;
        let (producer, structural_type) = declaration.kind.as_operation_result()?;
        let operation = self.operation_by_id(producer)?;
        Some((operation, structural_type))
    }

    pub(crate) fn scalar_value_is_secret(self, id: semantic_vocabulary::ValueId) -> bool {
        let block_count = self.block_count();
        for block_index in 0..block_count {
            if let Some(fields) = self.block_fields(block_index)
                && fields
                    .parameters
                    .iter()
                    .any(|param| param.id == id && param.secrecy.is_secret())
            {
                return true;
            }
            let op_count = self.block_operation_count(block_index);
            for op_index in 0..op_count {
                if let Some(op) = self.operation_at(block_index, op_index)
                    && op
                        .result
                        .scalar()
                        .is_some_and(|decl| decl.id == id && decl.secrecy.is_secret())
                {
                    return true;
                }
            }
        }
        false
    }

    /// Mirrors `TerminalMachine::structural_parameter(place)` without reading `machine.blocks`.
    pub(crate) fn structural_parameter(
        self,
        machine: &'a TerminalMachine,
        place: PlaceId,
    ) -> Option<&'a StructuralParameterDeclaration> {
        if let Some(parameter) = machine
            .structural_parameters
            .iter()
            .find(|parameter| parameter.place == place)
        {
            return Some(parameter);
        }
        if let Some(declaration) = machine.structural_place(place) {
            match declaration.kind {
                StructuralPlaceKind::Parameter { .. } => {}
                StructuralPlaceKind::BlockParameter { block, position } => {
                    if let Some(parameter) = self
                        .block_fields_by_id(block)
                        .and_then(|fields| fields.structural_parameters.get(position as usize))
                        .filter(|parameter| parameter.place == place)
                    {
                        return Some(parameter);
                    }
                }
                StructuralPlaceKind::Result
                | StructuralPlaceKind::OperationResult { .. }
                | StructuralPlaceKind::ByteSequenceLiteral { .. }
                | StructuralPlaceKind::ProviderAttachment { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. } => return None,
            }
        }
        self.find_block_structural_parameter(|parameter| parameter.place == place)
    }

    #[inline]
    pub(crate) fn for_each_block_structural_parameter(
        self,
        mut visit: impl FnMut(&'a StructuralParameterDeclaration),
    ) {
        for block_index in 0..self.block_count() {
            if let Some(fields) = self.block_fields(block_index) {
                for parameter in fields.structural_parameters {
                    visit(parameter);
                }
            }
        }
    }

    #[inline]
    pub(crate) fn find_block_structural_parameter(
        self,
        mut predicate: impl FnMut(&'a StructuralParameterDeclaration) -> bool,
    ) -> Option<&'a StructuralParameterDeclaration> {
        for block_index in 0..self.block_count() {
            if let Some(fields) = self.block_fields(block_index) {
                for parameter in fields.structural_parameters {
                    if predicate(parameter) {
                        return Some(parameter);
                    }
                }
            }
        }
        None
    }

    #[inline]
    pub(crate) fn for_each_structural_result(
        self,
        mut visit: impl FnMut(&'a StructuralOperationResult) -> ControlFlow<()>,
    ) {
        match self {
            Self::Blocks(blocks) => {
                for block in blocks {
                    for operation in &block.operations {
                        if let Some(result) = operation.result.structural()
                            && visit(result).is_break()
                        {
                            return;
                        }
                    }
                }
            }
            Self::Slab { slab, span } => {
                for row in slab.ops(span) {
                    if let Some(result) = row.structural_result(slab)
                        && visit(result).is_break()
                    {
                        return;
                    }
                }
            }
        }
    }

    #[inline]
    pub(crate) fn find_structural_result(
        self,
        mut predicate: impl FnMut(&'a StructuralOperationResult) -> bool,
    ) -> Option<&'a StructuralOperationResult> {
        let mut matched = None;
        self.for_each_structural_result(|result| {
            if predicate(result) {
                matched = Some(result);
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        });
        matched
    }

    #[inline]
    pub(crate) fn for_each_scalar_result(
        self,
        mut visit: impl FnMut(ValueDeclaration) -> ControlFlow<()>,
    ) {
        match self {
            Self::Blocks(blocks) => {
                for block in blocks {
                    for operation in &block.operations {
                        if let Some(declaration) = operation.result.scalar()
                            && visit(declaration).is_break()
                        {
                            return;
                        }
                    }
                }
            }
            Self::Slab { slab, span } => {
                for row in slab.ops(span) {
                    if row.result_kind == 1
                        && let ResultFields::Scalar(declaration) = row.header(slab).result
                        && visit(declaration).is_break()
                    {
                        return;
                    }
                }
            }
        }
    }

    #[inline]
    pub(crate) fn for_each_block_structural_result(
        self,
        block_index: usize,
        mut visit: impl FnMut(&'a StructuralOperationResult),
    ) {
        match self {
            Self::Blocks(blocks) => {
                if let Some(block) = blocks.get(block_index) {
                    for operation in &block.operations {
                        if let Some(result) = operation.result.structural() {
                            visit(result);
                        }
                    }
                }
            }
            Self::Slab { slab, span } => {
                if let Some(row) = slab.blocks(span).get(block_index) {
                    for op_row in slab.block_ops(row) {
                        if let Some(result) = op_row.structural_result(slab) {
                            visit(result);
                        }
                    }
                }
            }
        }
    }

    /// Mirrors `terminal_semantics::arrival_parameter(machine, place)` without reading `machine.blocks`.
    pub(crate) fn arrival_parameter(
        self,
        machine: &'a TerminalMachine,
        place: PlaceId,
    ) -> Option<&'a StructuralParameterDeclaration> {
        let mut place_matches = machine
            .structural_places
            .iter()
            .filter(|declaration| declaration.id == place);
        let place_declaration = place_matches.next()?;
        if place_matches.next().is_some() {
            return None;
        }
        match place_declaration.kind {
            StructuralPlaceKind::Parameter { position } => {
                let parameter = machine.structural_parameters.get(position as usize)?;
                let duplicate_in_machine = machine.structural_parameters.iter().enumerate().any(
                    |(parameter_index, candidate)| {
                        parameter_index != position as usize && candidate.place == place
                    },
                );
                let duplicate_in_blocks = self
                    .find_block_structural_parameter(|candidate| candidate.place == place)
                    .is_some();
                (parameter.place == place
                    && parameter.position == position
                    && !duplicate_in_machine
                    && !duplicate_in_blocks)
                    .then_some(parameter)
            }
            StructuralPlaceKind::BlockParameter { block, position } => {
                if block == machine.entry
                    || machine
                        .structural_parameters
                        .iter()
                        .any(|candidate| candidate.place == place)
                {
                    return None;
                }
                let mut owner_slot = None;
                for slot in 0..self.block_count() {
                    if self.block_id_at(slot) == Some(block) {
                        if owner_slot.is_some() {
                            return None;
                        }
                        owner_slot = Some(slot);
                    }
                }
                let owner_fields = self.block_fields(owner_slot?)?;
                let parameter = owner_fields.structural_parameters.get(position as usize)?;
                let mut count = 0usize;
                self.for_each_block_structural_parameter(|candidate| {
                    if candidate.place == place {
                        count += 1;
                    }
                });
                (parameter.place == place && parameter.position == position && count == 1)
                    .then_some(parameter)
            }
            StructuralPlaceKind::Result
            | StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
        }
    }

    /// Mirrors `terminal_semantics::structural_argument_source(machine, place, result_position)`
    /// without reading `machine.blocks`.
    pub(crate) fn structural_argument_source(
        self,
        machine: &'a TerminalMachine,
        place: PlaceId,
        result_position: u32,
    ) -> Option<Cow<'a, StructuralParameterDeclaration>> {
        if let Some(parameter) = self.arrival_parameter(machine, place) {
            return Some(Cow::Borrowed(parameter));
        }
        let mut place_matches = machine
            .structural_places
            .iter()
            .filter(|declaration| declaration.id == place);
        let root = place_matches.next()?;
        if place_matches.next().is_some() {
            return None;
        }
        let (structural_type, multiplicity, qualifications, projected, additional) = match root.kind
        {
            StructuralPlaceKind::OperationResult {
                producer,
                structural_type,
            } => {
                let mut matched_operation: Option<Cow<'a, Operation>> = None;
                for block_index in 0..self.block_count() {
                    for operation_index in 0..self.block_operation_count(block_index) {
                        let header = self.operation_header_at(block_index, operation_index)?;
                        if header.id == producer {
                            if matched_operation.is_some() {
                                return None;
                            }
                            matched_operation = self.operation_at(block_index, operation_index);
                        }
                    }
                }
                let operation = matched_operation?;
                let result = operation.result.as_structural().filter(|result| {
                    result.place == place && result.structural_type == structural_type
                })?;
                (
                    structural_type,
                    result.multiplicity,
                    result.qualifications.clone(),
                    result.projected_qualifications.clone(),
                    result.additional_input_qualifications.clone(),
                )
            }
            StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            } => {
                let mut matched_operation: Option<Cow<'a, Operation>> = None;
                for block_index in 0..self.block_count() {
                    for operation_index in 0..self.block_operation_count(block_index) {
                        let operation = self.operation_at(block_index, operation_index)?;
                        if matches!(
                            operation.kind,
                            terminal_psi::OperationKind::EstablishByteSequenceLiteral {
                                destination,
                                ..
                            } if destination == place
                        ) {
                            if matched_operation.is_some() {
                                return None;
                            }
                            matched_operation = Some(operation);
                        }
                    }
                }
                let operation = matched_operation?;
                let terminal_psi::OperationKind::EstablishByteSequenceLiteral {
                    qualifications,
                    ..
                } = &operation.kind
                else {
                    return None;
                };
                if operation.result != terminal_psi::OperationResult::Unit {
                    return None;
                }
                (
                    structural_type,
                    terminal_psi::StructuralMultiplicity::Unrestricted,
                    terminal_psi::ThinList::from(qualifications.clone()),
                    terminal_psi::ThinList::new(),
                    terminal_psi::ThinList::new(),
                )
            }
            StructuralPlaceKind::TrivialAffineLocal {
                structural_type, ..
            } => {
                let mut established = false;
                for block_index in 0..self.block_count() {
                    for operation_index in 0..self.block_operation_count(block_index) {
                        let operation = self.operation_at(block_index, operation_index)?;
                        if matches!(
                            operation.kind,
                            terminal_psi::OperationKind::EstablishTrivialAffineLocal {
                                destination
                            } if destination == place
                        ) {
                            if operation.result != terminal_psi::OperationResult::Unit {
                                return None;
                            }
                            established = true;
                        }
                    }
                }
                if !established {
                    return None;
                }
                (
                    structural_type,
                    terminal_psi::StructuralMultiplicity::Affine,
                    terminal_psi::ThinList::new(),
                    terminal_psi::ThinList::new(),
                    terminal_psi::ThinList::new(),
                )
            }
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::Result
            | StructuralPlaceKind::ProviderAttachment { .. } => return None,
        };
        Some(Cow::Owned(StructuralParameterDeclaration {
            place,
            position: result_position,
            structural_type,
            multiplicity,
            access: terminal_psi::StructuralAccess::Owned,
            qualifications,
            projected_qualifications: projected,
            additional_input_qualifications: additional,
        }))
    }

    /// Mirrors `TerminalMachine::direct_partial_initializer` without reading `machine.blocks`.
    pub(crate) fn direct_partial_initializer(
        self,
        block: BlockId,
        store_position: usize,
        source: &terminal_psi::StructuralArgument,
    ) -> Option<(
        Option<semantic_vocabulary::StructuralCaseId>,
        Vec<terminal_psi::RecordFieldInitializer>,
    )> {
        if source.access != terminal_psi::StructuralAccess::Owned || !source.path.is_empty() {
            return None;
        }
        let producer = self.operation_at_block_id(block, store_position.checked_sub(1)?)?;
        if producer.result.as_structural()?.place != source.place {
            return None;
        }
        let (case, fields) = producer.kind.constructor_fields()?;
        fields
            .iter()
            .any(|field| field.value == terminal_psi::RecordFieldValue::Uninitialized)
            .then(|| (case, fields.to_vec()))
    }

    /// Compute the dominator tree of reachable blocks from `entry` without
    /// reading `TerminalMachine::blocks`.
    pub(crate) fn dominators(self, entry: BlockId) -> BodyDominators {
        BodyDominators::build(self, entry)
    }
}

#[inline]
fn terminator_tag(terminator: &Terminator) -> TermTag {
    match terminator {
        Terminator::Return { .. } => TermTag::Return,
        Terminator::ReturnUnit { .. } => TermTag::ReturnUnit,
        Terminator::EliminateEmpty { .. } => TermTag::EliminateEmpty,
        Terminator::InvokeNoNormal { .. } => TermTag::InvokeNoNormal,
        Terminator::ExternalCompletion { .. } => TermTag::ExternalCompletion,
        Terminator::Jump { .. } => TermTag::Jump,
        Terminator::Conditional { .. } => TermTag::Conditional,
        Terminator::StructuralCase { .. } => TermTag::StructuralCase,
        Terminator::ReturnStructural { .. } => TermTag::ReturnStructural,
        Terminator::Crash { .. } => TermTag::Crash,
        Terminator::PrivilegeExit { .. } => TermTag::PrivilegeExit,
    }
}

/// Compact Cooper-Harvey-Kennedy dominator tree built directly from a
/// [`MachineBodyView`], matching `terminal_semantics::control_graph::DominatorTree`.
pub(crate) struct BodyDominators {
    /// Block slot -> reverse-postorder position (`usize::MAX` if unreachable).
    rpo_of_slot: Vec<usize>,
    /// Reverse-postorder position -> immediate dominator RPO position (`None` for entry).
    idom: Vec<Option<usize>>,
}

impl BodyDominators {
    fn build(body: MachineBodyView<'_>, entry: BlockId) -> Self {
        let block_count = body.block_count();
        let Some(entry_slot) = body.block_slot(entry) else {
            return Self {
                rpo_of_slot: vec![usize::MAX; block_count],
                idom: Vec::new(),
            };
        };

        // Build flat CSR successor table in block-slot order.
        let mut succ_offsets = Vec::with_capacity(block_count + 1);
        let mut succ_slots = Vec::with_capacity(block_count);
        succ_offsets.push(0usize);
        for block_index in 0..block_count {
            body.visit_successor_targets(block_index, |target| {
                if let Some(target_slot) = body.block_slot(target) {
                    succ_slots.push(target_slot);
                }
            });
            succ_offsets.push(succ_slots.len());
        }

        // Iterative postorder DFS from `entry_slot`.
        let mut visited = vec![false; block_count];
        let mut postorder = Vec::with_capacity(block_count);
        let mut stack: Vec<(usize, usize)> = Vec::with_capacity(block_count.min(64));
        visited[entry_slot] = true;
        stack.push((entry_slot, succ_offsets[entry_slot]));
        while let Some((slot, cursor)) = stack.last_mut() {
            let end = succ_offsets[*slot + 1];
            if *cursor < end {
                let target_slot = succ_slots[*cursor];
                *cursor += 1;
                if !visited[target_slot] {
                    visited[target_slot] = true;
                    stack.push((target_slot, succ_offsets[target_slot]));
                }
            } else {
                let finished = *slot;
                stack.pop();
                postorder.push(finished);
            }
        }

        let reachable_count = postorder.len();
        let mut rpo_of_slot = vec![usize::MAX; block_count];
        let mut slot_of_rpo = Vec::with_capacity(reachable_count);
        for (rpo, &slot) in postorder.iter().rev().enumerate() {
            rpo_of_slot[slot] = rpo;
            slot_of_rpo.push(slot);
        }

        // Build CSR predecessor lists over reachable RPO indices.
        let mut pred_counts = vec![0usize; reachable_count + 1];
        for (from_rpo, &from_slot) in slot_of_rpo.iter().enumerate() {
            let _ = from_rpo;
            for &to_slot in &succ_slots[succ_offsets[from_slot]..succ_offsets[from_slot + 1]] {
                let to_rpo = rpo_of_slot[to_slot];
                if to_rpo != usize::MAX {
                    pred_counts[to_rpo + 1] += 1;
                }
            }
        }
        for index in 0..reachable_count {
            pred_counts[index + 1] += pred_counts[index];
        }
        let mut pred_rpos = vec![0usize; pred_counts[reachable_count]];
        let mut write_cursors = pred_counts[..reachable_count].to_vec();
        for (from_rpo, &from_slot) in slot_of_rpo.iter().enumerate() {
            for &to_slot in &succ_slots[succ_offsets[from_slot]..succ_offsets[from_slot + 1]] {
                let to_rpo = rpo_of_slot[to_slot];
                if to_rpo != usize::MAX {
                    let cursor = write_cursors[to_rpo];
                    pred_rpos[cursor] = from_rpo;
                    write_cursors[to_rpo] = cursor + 1;
                }
            }
        }

        let mut idom = vec![None; reachable_count];
        idom[0] = Some(0);
        let intersect =
            |idom: &[Option<usize>], mut finger_a: usize, mut finger_b: usize| -> usize {
                while finger_a != finger_b {
                    while finger_a > finger_b {
                        finger_a = idom[finger_a].expect("processed dominator");
                    }
                    while finger_b > finger_a {
                        finger_b = idom[finger_b].expect("processed dominator");
                    }
                }
                finger_a
            };
        let mut changed = true;
        while changed {
            changed = false;
            for rpo in 1..reachable_count {
                let preds = &pred_rpos[pred_counts[rpo]..pred_counts[rpo + 1]];
                let mut new_idom: Option<usize> = None;
                for &pred in preds {
                    if idom[pred].is_some() {
                        new_idom = Some(match new_idom {
                            None => pred,
                            Some(current) => intersect(&idom, pred, current),
                        });
                    }
                }
                if idom[rpo] != new_idom {
                    idom[rpo] = new_idom;
                    changed = true;
                }
            }
        }
        idom[0] = None;
        Self { rpo_of_slot, idom }
    }

    #[inline]
    pub(crate) fn position_of_slot(&self, block_slot: usize) -> Option<usize> {
        let rpo = *self.rpo_of_slot.get(block_slot)?;
        (rpo != usize::MAX).then_some(rpo)
    }

    #[inline]
    pub(crate) fn immediate_dominator_position(&self, position: usize) -> Option<usize> {
        *self.idom.get(position)?
    }

    #[inline]
    pub(crate) fn dominates_slots(&self, dominator_slot: usize, target_slot: usize) -> bool {
        let Some(dom_rpo) = self.position_of_slot(dominator_slot) else {
            return false;
        };
        let Some(mut cursor) = self.position_of_slot(target_slot) else {
            return false;
        };
        loop {
            if cursor == dom_rpo {
                return true;
            }
            let Some(parent) = self.immediate_dominator_position(cursor) else {
                return false;
            };
            cursor = parent;
        }
    }
}
