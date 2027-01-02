// Store-log derivation and indexing for one machine: we derive every storage
// write directly from the lowered operations (`Storage::stores`), fold in
// retained-mutable-loan invalidations (`record_retained_mutable_loan_writes`),
// and pack the completed log into a two-level `(block, root) -> &[log_index]`
// CSR (`BlockWriteIndex`) so `reaching_writes_rev` scans only writes sharing a
// physical root in reverse authored order.
//
// Each lowered operation emits its stores with whole-root writes before field
// writes:
// - record and case literals store each scalar or moved structural operand
//   (with `Stored::Case` preceding payload fields and `Stored::ErasedScalar`
//   for erased field terms);
// - zero establishments write `Stored::Zeroed` once on the fresh root so reads
//   derive typed zeros and first-declared sum cases on demand;
// - copies, field stores, and view field stores emit `Stored::Moved`, while
//   scalar stores emit `Stored::Value`;
// - calls emit `Stored::Established` for their result and writable borrows,
//   plus `Stored::IdentityTransfer` where checked `ensures` prove pure value
//   identity with an owned or shared argument;
// - retained mutable loans emit `Stored::MayChange(RetainedMutableLoan)` where
//   the loan leaves `live` so pre-completion value facts cannot survive past
//   the holder's mutation window.
//
// Before any reaching walk queries the log, we authenticate the two tables
// elaboration still supplies: `places_are_interned` verifies one unique place
// row per `(parent, segment)` path, and `Storage::initial_contents_are_declared`
// verifies every storage snapshot against its owner's entry or call return.

// Scope boundary: we never read elaboration's write log, because every field
// goal is stated over the value its leaf holds — a mismatched log row would
// prove another goal. Any operation not accounted for here that produces
// storage or lacks scalar semantics fails closed as `ForeignIdentity`.

use arena::{IdTable, NumericId};
use semantic_vocabulary::{
    BlockId, MachineId, OperationId, PlaceId, ScalarType, StructuralCaseId, ValueId,
};
use terminal_check_tables::bindings::{PlaceOrigin, Segment};
use terminal_check_tables::{Checked, Construct, MachineTables};
use terminal_psi::{
    Operation, OperationKind, RecordFieldValue, StructuralAccess, StructuralTypeShape,
};
use terminal_semantics::descriptor_lifetimes::DescriptorSteps;

mod package_fields;

use super::{Backing, Lineage, Shape, Storage, StorageAddresses, index};
use crate::refusal;
use terminal_check_tables::RefusalReason;

/// A possible mutation preserves the requirement that its storage was already initialized.
pub(super) enum MutationSource {
    NativeAddress(terminal_semantics::descriptor_lifetimes::DescriptorPosition),
    BorrowUpgrade,
    SharedAtomic,
    /// A retained exclusive/mutable loan ended (for example, when a completion
    /// call consumed its carrier). The holder may have mutated the borrowed
    /// backing during the retained window, so pre-completion value facts cannot
    /// survive past the release point.
    RetainedMutableLoan,
}

/// What one store put into its place.
pub(super) enum Stored {
    /// The exact region transferred its value to another owner.
    Vacated,
    /// The call may change an existing value without initializing it.
    MayChange(MutationSource),
    /// Exactly this scalar value.
    Value(ValueId),
    /// An erased scalar field term recorded in `MachineTables::erased_field_terms`.
    ErasedScalar(usize),
    /// What this other place held just before the store, leaf for leaf.
    Moved(Lineage),
    /// A sum established whole as this case. Its payload operands are
    /// stores of their own, after this one.
    Case(StructuralCaseId),
    /// The authenticated zero value of the whole result.
    Zeroed,
    /// What a call returned, or left in storage this machine lent it
    /// exclusively. Only this call may supply the returned leaf identities;
    /// an earlier snapshot never names the contents after it.
    Established,
    /// A projected call result whose checked `ensures` proves typed value
    /// identity with an owned or shared invocation argument's pre-call value.
    /// Pure value projections (fields, sum cases, fixed-array elements, and
    /// embedded descriptor extents) transfer to the pre-call source;
    /// referenced storage behind borrows or views never transfers.
    IdentityTransfer(Lineage),
    /// Elements behind an incoming view may have changed. The descriptor
    /// itself, including its stored length, keeps its reaching value.
    ViewPayload,
    /// A call may write through contents whose backing cannot be enumerated.
    /// This invalidates possible aliases; it establishes no replacement value.
    UnknownPayloadWrite {
        receiving: Backing,
        contents: terminal_semantics::descriptor_results::UnknownDescriptorContents,
    },
}

/// One store, located in the graph.
pub(super) struct Logged {
    /// The logical destination is retained for permission checks after the
    /// reaching-write owner resolves its separately captured backing.
    pub(super) destination: Lineage,
    pub(super) backing: Backing,
    pub(super) block: BlockId,
    /// The normal continuation of its operation, as `Graph::locate` orders
    /// points: one past the operation's index in the block.
    pub(super) position: usize,
    pub(super) operation: OperationId,
    pub(super) stored: Stored,
}

fn foreign(
    machine: MachineId,
    concerns: Construct,
    detail: &str,
) -> terminal_check_tables::Refusal {
    refusal(RefusalReason::ForeignIdentity, machine, concerns, detail)
}

/// Refuses a place table that is not an interning of paths: one row per
/// root and per (parent, segment) pair, each listed by its parent, and each
/// row's `writes` column the rows of the log that name it.
///
/// A table names a place by its identity (an invocation's record actual, the
/// place of an entry content value, a write row), and the walk reads that
/// identity as a path. Two paths that share a row, or a row whose parent
/// link says another path than the one that leads to it, would let one
/// place's contents answer for another's.
pub(super) fn places_are_interned(machine: MachineId, tables: &MachineTables) -> Checked<()> {
    for (root, exact) in tables.roots.iter() {
        let own = tables
            .places
            .get(*exact)
            .is_some_and(|row| row.origin == PlaceOrigin::Root(root));
        if !own {
            return Err(foreign(
                machine,
                Construct::Place(*exact),
                "a root place's row is not its own",
            ));
        }
    }
    let place_count = tables.places.len();
    let mut indexed = vec![0u64; place_count.div_ceil(64)];
    for (place, row) in tables.places.iter() {
        let concerns = Construct::Place(place);
        let listed = match row.origin {
            PlaceOrigin::Root(root) => tables.roots.get(root) == Some(&place),
            // A parent precedes its children, so its index was already checked.
            PlaceOrigin::Projection { parent, .. } => {
                let place_slot = (place.get() - 1) as usize;
                parent < place
                    && place_slot < place_count
                    && (indexed[place_slot >> 6] & (1u64 << (place_slot & 63))) != 0
            }
        };
        if !listed {
            return Err(foreign(
                machine,
                concerns,
                "a place row is not the projection its parent lists",
            ));
        }
        let mut previous = None;
        for child in row.children.iter() {
            let segment = match tables.places.get(child).map(|row| row.origin) {
                Some(PlaceOrigin::Projection { parent, segment }) if parent == place => segment,
                _ => {
                    return Err(foreign(
                        machine,
                        concerns,
                        "a place row is not the projection its parent lists",
                    ));
                }
            };
            if previous.is_some_and(|prior| prior >= segment) {
                return Err(foreign(
                    machine,
                    concerns,
                    "a place's projections are not sorted, one per segment",
                ));
            }
            let child_slot = (child.get() - 1) as usize;
            if child_slot >= place_count {
                return Err(foreign(
                    machine,
                    concerns,
                    "a place row is not the projection its parent lists",
                ));
            }
            indexed[child_slot >> 6] |= 1u64 << (child_slot & 63);
            previous = Some(segment);
        }
    }
    Ok(())
}

impl<'a> Storage<'a> {
    /// A published write frame takes precedence. Without one, only calls with the
    /// corresponding installed core permission can widen the ordinary borrow ceiling.
    pub(super) fn native_write_ceiling(
        &self,
        operation: &Operation,
        concerns: Construct,
    ) -> Checked<(bool, bool)> {
        use semantic_vocabulary::dependency_reach::UnsafeAtom::{
            BorrowMutabilityUpgrade, RawMemoryWrite,
        };
        use terminal_psi::TargetMachineCallable;
        let reach = if let Some(call) = operation.declared_invocation() {
            match call.callee {
                TargetMachineCallable::Machine(id) => self
                    .module
                    .invocation_machine_contract(id, call.required_contract)
                    .map(|contract| contract.published_service_ceiling.as_slice()),
                TargetMachineCallable::Boundary(id) => self
                    .module
                    .boundary_machine(id)
                    .map(|boundary| boundary.published_service_ceiling.as_slice()),
            }
        } else {
            operation.kind.callable_invocation().and_then(|call| {
                self.module
                    .execution
                    .callables
                    .contract(call.contract)
                    .map(|contract| contract.envelope.service_reach.as_slice())
            })
        }
        .ok_or_else(|| self.foreign(concerns, "call write ceiling has no retained contract"))?;
        if reach.is_empty() {
            return Ok((false, false));
        }
        let ids = self.native_write_services.get_or_init(|| {
            [BorrowMutabilityUpgrade, RawMemoryWrite]
                .map(|atom| self.module.core_unsafe_service(atom).ok().map(|row| row.id))
        });
        let permits = |id: Option<semantic_vocabulary::ServiceId>| {
            id.is_some_and(|id| reach.binary_search(&id).is_ok())
        };
        Ok((permits(ids[0]), permits(ids[1])))
    }

    /// Every store of the machine, in block and operation order.
    pub(super) fn stores(
        &mut self,
        references: &mut super::DescriptorAnalysis<'a>,
        tables: &MachineTables,
        value_types: &IdTable<ValueId, ScalarType>,
    ) -> Checked<Vec<Logged>> {
        let mut log = Vec::new();
        let mut writes = Vec::new();
        let package_sites = std::cell::OnceCell::new();
        for block in &self.lowered.blocks {
            for (position, operation) in block.operations.iter().enumerate() {
                writes.clear();
                self.stored_by_into(references, tables, operation, value_types, &mut writes)?;
                self.package_field_moves(operation, &package_sites, &mut writes)?;
                for (lineage, stored) in writes.drain(..) {
                    log.push(Logged {
                        destination: lineage.clone(),
                        backing: Backing::direct(lineage),
                        block: block.id,
                        position: position + 1,
                        operation: operation.id,
                        stored,
                    });
                }
            }
        }
        Ok(log)
    }

    fn check_overlay_constructor(
        &self,
        operation: &Operation,
        fields: &[terminal_psi::RecordFieldInitializer],
        tables: &MachineTables,
        concerns: Construct,
    ) -> Checked<()> {
        let result = operation
            .result
            .structural()
            .ok_or_else(|| self.foreign(concerns, "record constructor has no result"))?;
        let Some(application) = self
            .module
            .layouts
            .target_layout_applications
            .iter()
            .find(|application| application.record == result.structural_type)
        else {
            return Ok(());
        };
        let record = self.declaration(application.record, concerns)?;
        for realization in &application.realizations {
            let mut groups = terminal_psi::layouts::overlay::OverlayFields::default();
            groups.add(record, realization).map_err(|reason| {
                if reason == "overlay writes need proof of the record requirements"
                    || reason == "overlay access needs proof of the member's scalar validity"
                {
                    self.unsupported(concerns, reason)
                } else if reason == "unsupported overlay integer width" {
                    refusal(RefusalReason::Violation, self.machine, concerns, reason)
                } else {
                    self.foreign(concerns, reason)
                }
            })?;
            groups
                .check_values(|field| {
                    let RecordFieldValue::Scalar { value, .. } =
                        &fields.iter().find(|entry| entry.field == field)?.value
                    else {
                        return None;
                    };
                    let terminal_check_tables::values::ValueOrigin::Operation(producer) =
                        tables.values.get(*value)?.origin
                    else {
                        return None;
                    };
                    let (_, bits) = terminal_semantics::scalar_operation_literal(
                        self.lowered.operation(producer)?,
                        *value,
                    )?;
                    Some(match bits {
                        semantic_vocabulary::IntegerValue::Signed(value) => value as u128,
                        semantic_vocabulary::IntegerValue::Unsigned(value) => value,
                    })
                })
                .map_err(|reason| {
                    refusal(RefusalReason::Violation, self.machine, concerns, reason)
                })?;
        }
        Ok(())
    }

    /// The stores an operation makes, with each whole store before its fields.
    fn stored_by_into(
        &self,
        references: &mut super::DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
        value_types: &IdTable<ValueId, ScalarType>,
        rows: &mut Vec<(Lineage, Stored)>,
    ) -> Checked<()> {
        let concerns = Construct::Operation(operation.id);
        let produced = operation.result.as_structural();
        let fresh = || {
            produced
                .map(|result| Lineage {
                    root: result.place,
                    segments: Vec::new(),
                })
                .ok_or_else(|| {
                    self.foreign(concerns, "an operation that makes storage has no place")
                })
        };
        let beneath = |place: &Lineage, steps: &[Segment]| -> Checked<Lineage> {
            let leaf = place.beneath(steps);
            // Resolving the shape checks each step against its type.
            self.shape(&leaf, concerns)?;
            Ok(leaf)
        };
        let operand = |value: &RecordFieldValue| -> Checked<Stored> {
            Ok(match value {
                RecordFieldValue::Uninitialized | RecordFieldValue::PendingScalar { .. } => {
                    if tables
                        .mutable_omission_constructions
                        .binary_search(&operation.id)
                        .is_err()
                    {
                        return Err(refusal(
                            RefusalReason::Unestablished,
                            self.machine,
                            concerns,
                            "an established literal cannot leave a field without its complete value",
                        ));
                    }
                    match value {
                        RecordFieldValue::PendingScalar { value } => Stored::Value(*value),
                        RecordFieldValue::Uninitialized
                        | RecordFieldValue::Scalar { .. }
                        | RecordFieldValue::Structural(_) => Stored::Vacated,
                    }
                }
                RecordFieldValue::Scalar { value, .. } => Stored::Value(*value),
                RecordFieldValue::Structural(argument) => {
                    Stored::Moved(self.argument(argument, concerns)?)
                }
            })
        };
        if let Some(source) = self.moved_source(operation)? {
            rows.push((fresh()?, Stored::Moved(source.clone())));
            rows.push((source, Stored::Vacated));
            return Ok(());
        }
        match &operation.kind {
            OperationKind::AtomicAccess {
                place,
                path,
                event,
                resident_obligation,
            } => {
                let leaf = self.stored_at(*place, path, concerns)?;
                let Shape::Atomic(cell) = self.shape(&leaf, concerns)? else {
                    return Err(self.foreign(
                        concerns,
                        "atomic event does not name dedicated atomic storage",
                    ));
                };
                if !event.supports_cell(cell)
                    || cell.bounds().is_some()
                    || resident_obligation.is_some()
                {
                    return Err(self.foreign(
                        concerns,
                        "atomic variable has an unsupported or unchecked resident type",
                    ));
                }
                if !event.ordering_is_legal() {
                    return Err(self.foreign(concerns, "atomic event has an illegal ordering"));
                }
                if event
                    .operands()
                    .iter()
                    .any(|operand| value_types.get(*operand) != Some(&cell.scalar_type()))
                {
                    return Err(
                        self.foreign(concerns, "atomic operand differs from its resident type")
                    );
                }
                match (&operation.result, event.single_attempt_custody()) {
                    (terminal_psi::OperationResult::Scalar(result), None)
                        if event.observes_resident()
                            && result.scalar_type == cell.scalar_type() => {}
                    (terminal_psi::OperationResult::Unit, None) if !event.observes_resident() => {}
                    (terminal_psi::OperationResult::Structural(result), Some(custody))
                        if terminal_psi::types::atomic_once_result_is_plain(result, custody)
                            && terminal_psi::types::atomic_once_outcome_cases(
                                self.declaration(result.structural_type, concerns)?,
                                cell.scalar_type(),
                                custody,
                            )
                            .is_some() =>
                    {
                        rows.push((fresh()?, Stored::Established));
                    }
                    _ => return Err(self.foreign(concerns, "atomic result differs from its event")),
                }
                if matches!(
                    event,
                    terminal_psi::AtomicAccessEvent::ReadModifyWrite { .. }
                ) && !matches!(cell.scalar_type(), ScalarType::Integer(_))
                {
                    return Err(refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "atomic read-modify-write requires an integer resident",
                    ));
                }
                if event.modifies_resident() {
                    rows.push((leaf, Stored::Established));
                }
            }
            // A claim attempt is a fresh owned outcome; its committed bytes
            // are zeroed before any loan reads them
            // (resources/activation_storage.md, "The bounded claim").
            OperationKind::EstablishActivationClaim { .. } => {
                rows.push((fresh()?, Stored::Established));
            }
            // Releasing a claim consumes its owned descriptor.
            OperationKind::ReleaseActivationClaim { source, .. } => {
                if source.access != StructuralAccess::Owned {
                    return Err(self.foreign(concerns, "an activation release must own its claim"));
                }
                rows.push((self.argument(source, concerns)?, Stored::Vacated));
            }
            OperationKind::EstablishStructuralLocal {} => {
                rows.push((fresh()?, Stored::Vacated));
            }
            // Literal bytes establish the explicitly named home. Unlike a
            // record constructor, this operation has no structural result.
            OperationKind::EstablishByteSequenceLiteral { destination, .. } => {
                rows.push((
                    self.stored_at(*destination, &[], concerns)?,
                    Stored::Established,
                ));
            }
            OperationKind::EstablishScalarArray { elements } => {
                let root = fresh()?;
                rows.push((root.clone(), Stored::Established));
                let shape = &self
                    .declaration(self.root_type(root.root, concerns)?, concerns)?
                    .shape;
                if matches!(
                    shape,
                    StructuralTypeShape::FixedArray {
                        length: terminal_psi::ArrayExtent::Parameter { .. }
                            | terminal_psi::ArrayExtent::Application(_),
                        ..
                    }
                ) {
                    return Ok(());
                }
                for (index, value) in elements.iter().enumerate() {
                    let index = u64::try_from(index)
                        .map_err(|_| self.foreign(concerns, "array element index exceeds u64"))?;
                    rows.push((
                        beneath(&root, &[Segment::FixedIndex(index)])?,
                        Stored::Value(*value),
                    ));
                }
            }
            OperationKind::EstablishStructuralArray { elements } => {
                let root = fresh()?;
                rows.push((root.clone(), Stored::Established));
                let shape = &self
                    .declaration(self.root_type(root.root, concerns)?, concerns)?
                    .shape;
                if matches!(shape, StructuralTypeShape::ElementView { .. }) {
                    if !super::is_shared_view(shape) {
                        return Err(self.foreign(
                            concerns,
                            "mutable sequence construction must borrow storage instead of forming an array literal",
                        ));
                    }
                    // The operation's actual element arguments are required
                    // established by operation_uses. Its result is a descriptor,
                    // not inline storage with fixed-index child places.
                    return Ok(());
                }
                if matches!(
                    shape,
                    StructuralTypeShape::FixedArray {
                        length: terminal_psi::ArrayExtent::Parameter { .. }
                            | terminal_psi::ArrayExtent::Application(_),
                        ..
                    }
                ) {
                    return Ok(());
                }
                for (index, value) in elements.iter().enumerate() {
                    let index = u64::try_from(index)
                        .map_err(|_| self.foreign(concerns, "array element index exceeds u64"))?;
                    rows.push((
                        beneath(&root, &[Segment::FixedIndex(index)])?,
                        Stored::Moved(self.argument(value, concerns)?),
                    ));
                }
            }
            OperationKind::EstablishRecord { fields } => {
                if !self.field_overlaps.is_empty() {
                    self.check_overlay_constructor(operation, fields, tables, concerns)?;
                }
                let root = fresh()?;
                for field in fields {
                    rows.push((
                        beneath(&root, &[Segment::Field(field.field)])?,
                        operand(&field.value)?,
                    ));
                }
                for (index, erased) in tables.erased_field_terms.iter().enumerate() {
                    if erased.operation == operation.id {
                        rows.push((
                            beneath(&root, &[Segment::Field(erased.field)])?,
                            Stored::ErasedScalar(index),
                        ));
                    }
                }
            }
            OperationKind::EstablishScalarCase {
                result_case,
                fields,
            } => {
                let root = fresh()?;
                for field in fields {
                    rows.push((
                        beneath(
                            &root,
                            &[Segment::Case(*result_case), Segment::Field(field.field)],
                        )?,
                        Stored::Value(field.value),
                    ));
                }
                for (index, erased) in tables.erased_field_terms.iter().enumerate() {
                    if erased.operation == operation.id {
                        rows.push((
                            beneath(
                                &root,
                                &[Segment::Case(*result_case), Segment::Field(erased.field)],
                            )?,
                            Stored::ErasedScalar(index),
                        ));
                    }
                }
                rows.push((root, Stored::Case(*result_case)));
                rows.rotate_right(1);
            }
            OperationKind::EstablishStructuralCase {
                result_case,
                fields,
            } => {
                let root = fresh()?;
                for field in fields {
                    rows.push((
                        beneath(
                            &root,
                            &[Segment::Case(*result_case), Segment::Field(field.field)],
                        )?,
                        operand(&field.value)?,
                    ));
                }
                for (index, erased) in tables.erased_field_terms.iter().enumerate() {
                    if erased.operation == operation.id {
                        rows.push((
                            beneath(
                                &root,
                                &[Segment::Case(*result_case), Segment::Field(erased.field)],
                            )?,
                            Stored::ErasedScalar(index),
                        ));
                    }
                }
                rows.push((root, Stored::Case(*result_case)));
                rows.rotate_right(1);
            }
            OperationKind::EstablishZeroedStructural {} => {
                let at = fresh()?;
                let result = produced.ok_or_else(|| {
                    self.foreign(concerns, "zero establishment has no structural result")
                })?;
                // prepare_contract_checking already checks this exact immutable module's
                // zero eligibility and qualifications through the shared
                // zeroed-declaration graph in scalar_qualifications::validate.
                // Retain fresh-result authorization here without a second
                // whole declaration walk for every tiny establishment.
                if !matches!(self.root_kind(at.root, concerns)?, semantic_vocabulary::StructuralPlaceKind::OperationResult { producer, structural_type } if producer == operation.id && structural_type == result.structural_type)
                    || !matches!(
                        result.multiplicity,
                        terminal_psi::nonlinear_multiplicity_pair_pattern!()
                    )
                    || !result.claims.is_empty()
                    || !result.qualification_establishments.is_empty()
                {
                    return Err(
                        self.foreign(concerns, "zero establishment has an invalid result shape")
                    );
                }
                rows.push((at, Stored::Zeroed));
            }
            OperationKind::StructuralLeafCopy { source, path } => {
                rows.push((
                    fresh()?,
                    Stored::Moved(self.stored_at(*source, path, concerns)?),
                ));
            }
            OperationKind::StructuralCaseLeafCopy { source, path } => {
                rows.push((
                    fresh()?,
                    Stored::Moved(self.canonical_stored_at(*source, path, concerns)?),
                ));
            }
            OperationKind::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                ..
            } => {
                rows.push((
                    self.stored_at(*destination, path, concerns)?,
                    Stored::Value(*value),
                ));
            }
            OperationKind::StructuralScalarFieldStore {
                destination,
                path,
                field,
                value,
                ..
            } => {
                let carrier = self.stored_at(*destination, path, concerns)?;
                rows.push((
                    beneath(&carrier, &[Segment::Field(*field)])?,
                    Stored::Value(*value),
                ));
            }
            OperationKind::StoreStructuralField {
                destination,
                path,
                field,
                value,
                ..
            } => {
                rows.push((
                    self.projected_storage(*destination, path, *field, concerns)?,
                    Stored::Moved(self.argument(value, concerns)?),
                ));
            }
            // The field takes the source's descriptor (structural_access.md:
            // "The field then denotes the source's exact backing and
            // extent"), so it holds what the source held. The whole-home
            // form (`field: None`) is not derived and stays refused below.
            OperationKind::StructuralByteViewFieldStore {
                destination,
                path,
                field: Some(field),
                source,
                ..
            } => {
                let carrier = self.stored_at(*destination, path, concerns)?;
                let stored = beneath(&carrier, &[Segment::Field(*field)])?;
                if !matches!(self.shape(&stored, concerns)?, Shape::View) {
                    return Err(
                        self.foreign(concerns, "a view store into a field that stores none")
                    );
                }
                rows.push((
                    stored,
                    Stored::Moved(self.stored_at(*source, &[], concerns)?),
                ));
            }
            OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ElementViewSubslice { .. } => {
                self.subslice(references, operation)?;
                rows.push((fresh()?, Stored::Established));
            }
            OperationKind::ElementViewFixedArray { .. } => {
                self.fixed_array_view(references, operation)?;
                rows.push((fresh()?, Stored::Established));
            }
            OperationKind::EstablishReference {
                source, storage, ..
            } => {
                rows.push((fresh()?, Stored::Established));
                if let Some(storage) = storage
                    && let Some(result) = produced
                    && let StructuralTypeShape::Reference {
                        referent,
                        access:
                            terminal_psi::StructuralAccess::MutableBorrow
                            | terminal_psi::StructuralAccess::WriteOnlyBorrow,
                    } = self.declaration(result.structural_type, concerns)?.shape
                    && !self.declaration(referent, concerns)?.requires.is_empty()
                {
                    let mut target = self.argument(source, concerns)?;
                    target.segments.push(Segment::RepresentationView {
                        structural_type: referent,
                        stored_scalar: storage
                            .projection_scalar(&self.declaration(referent, concerns)?.shape),
                    });
                    rows.push((target, Stored::Established));
                }
            }
            OperationKind::BorrowAt { .. }
            | OperationKind::UpgradeMutability { .. }
            | OperationKind::ReclassifyStorage { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::EstablishAccessReference { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. } => {
                rows.push((fresh()?, Stored::Established));
            }
            OperationKind::ReleaseReference { source, path } => {
                rows.push((
                    self.released_reference(*source, path, concerns)?,
                    Stored::Vacated,
                ));
            }
            OperationKind::EstablishPrimitiveLocal { value, .. } => {
                rows.push((fresh()?, Stored::Value(*value)));
            }
            OperationKind::ByteSequenceWrite { destination, .. } => {
                self.writable_byte_view(operation, destination)?;
                // Payload writes are tracked by descriptor backing analysis.
                // The descriptor itself retains its extent and initialization.
            }
            OperationKind::ElementViewWrite { destination, .. } => {
                self.writable_element_view(operation, destination)?;
                // Payload writes are tracked by descriptor backing analysis.
                // The descriptor itself retains its extent and initialization.
            }
            // A checked decomposition ends the wrapper role, not its bytes.
            // Shared affine replay authenticates the complete component roster.
            OperationKind::DecomposeStructuralValue { .. } => {}
            OperationKind::PackedIntegerBinary {
                operation: primitive,
                left,
                right,
            } => {
                let result = produced.ok_or_else(|| {
                    self.foreign(concerns, "packed arithmetic has no owned array result")
                })?;
                let expected = result.structural_type;
                if terminal_semantics::packed_integer_array_type(
                    self.type_index,
                    expected,
                    *primitive,
                    terminal_semantics::PackedArrayRole::Result,
                )
                .is_none()
                    || !result.is_unrestricted_plain()
                    || !result.additional_input_qualifications.is_empty()
                    || !result.qualification_establishments.is_empty()
                {
                    return Err(refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "packed arithmetic has another result shape or authority",
                    ));
                }
                for (index, argument) in [left, right].into_iter().enumerate() {
                    let place = self.argument(argument, concerns)?;
                    let role = if index == 1 {
                        terminal_semantics::PackedArrayRole::RightInput
                    } else {
                        terminal_semantics::PackedArrayRole::Input
                    };
                    if argument.access != StructuralAccess::SharedBorrow
                        || !self.projection_type(&place, concerns).is_some_and(|ty| {
                            terminal_semantics::packed_integer_array_type(
                                self.type_index,
                                ty,
                                *primitive,
                                role,
                            )
                            .is_some()
                        })
                    {
                        return Err(refusal(
                            RefusalReason::Violation,
                            self.machine,
                            concerns,
                            "packed arithmetic requires shared arrays of the input type",
                        ));
                    }
                }
                rows.push((fresh()?, Stored::Established));
            }
            OperationKind::PackedFloatBinary {
                operation: primitive,
                left,
                right,
            } => {
                use terminal_semantics::PackedFloatRole;
                let result = produced.ok_or_else(|| {
                    self.foreign(concerns, "packed float operation has no owned array result")
                })?;
                if terminal_semantics::packed_float_binary_operand_type(
                    self.type_index,
                    result.structural_type,
                    *primitive,
                    PackedFloatRole::Result,
                )
                .is_none()
                    || !result.is_unrestricted_plain()
                    || !result.additional_input_qualifications.is_empty()
                    || !result.qualification_establishments.is_empty()
                {
                    return Err(refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "packed float operation requires a plain result array",
                    ));
                }
                for (argument, role) in [
                    (left, PackedFloatRole::FirstInput),
                    (right, PackedFloatRole::SecondInput),
                ] {
                    let place = self.argument(argument, concerns)?;
                    if argument.access != StructuralAccess::SharedBorrow
                        || !self.projection_type(&place, concerns).is_some_and(|ty| {
                            terminal_semantics::packed_float_binary_operand_type(
                                self.type_index,
                                ty,
                                *primitive,
                                role,
                            )
                            .is_some()
                        })
                    {
                        return Err(refusal(
                            RefusalReason::Violation,
                            self.machine,
                            concerns,
                            "packed float operation requires shared arrays of the expected shape",
                        ));
                    }
                }
                rows.push((fresh()?, Stored::Established));
            }
            OperationKind::PackedFloatUnary {
                operation: primitive,
                source,
            } => {
                use terminal_semantics::PackedFloatRole;
                let result = produced.ok_or_else(|| {
                    self.foreign(concerns, "packed float operation has no owned array result")
                })?;
                if terminal_semantics::packed_float_unary_operand_type(
                    self.type_index,
                    result.structural_type,
                    *primitive,
                    PackedFloatRole::Result,
                )
                .is_none()
                    || !result.is_unrestricted_plain()
                    || !result.additional_input_qualifications.is_empty()
                {
                    return Err(refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "packed float operation requires an unrestricted plain array result",
                    ));
                }
                let place = self.argument(source, concerns)?;
                if source.access != StructuralAccess::SharedBorrow
                    || !self.projection_type(&place, concerns).is_some_and(|ty| {
                        terminal_semantics::packed_float_unary_operand_type(
                            self.type_index,
                            ty,
                            *primitive,
                            PackedFloatRole::FirstInput,
                        )
                        .is_some()
                    })
                {
                    return Err(refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "packed float operation requires shared arrays of the expected shape",
                    ));
                }
                rows.push((fresh()?, Stored::Established));
            }
            OperationKind::PackedIntegerTernary {
                operation: primitive,
                a: first_input,
                b: second_input,
                c: third_input,
            } => {
                let result = produced.ok_or_else(|| {
                    self.foreign(
                        concerns,
                        "packed integer operation has no owned array result",
                    )
                })?;
                if terminal_semantics::packed_integer_ternary_array_type(
                    self.types.iter(),
                    result.structural_type,
                    *primitive,
                    terminal_semantics::PackedArrayRole::Result,
                )
                .is_none()
                    || !result.is_unrestricted_plain()
                    || !result.additional_input_qualifications.is_empty()
                    || !result.qualification_establishments.is_empty()
                {
                    return Err(refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "packed integer operation requires a plain result array",
                    ));
                }
                for (argument, role) in [
                    (first_input, terminal_semantics::PackedArrayRole::Input),
                    (
                        second_input,
                        terminal_semantics::PackedArrayRole::RightInput,
                    ),
                    (third_input, terminal_semantics::PackedArrayRole::ThirdInput),
                ] {
                    let place = self.argument(argument, concerns)?;
                    if argument.access != StructuralAccess::SharedBorrow
                        || !self.projection_type(&place, concerns).is_some_and(|ty| {
                            terminal_semantics::packed_integer_ternary_array_type(
                                self.types.iter(),
                                ty,
                                *primitive,
                                role,
                            )
                            .is_some()
                        })
                    {
                        return Err(refusal(
                            RefusalReason::Violation,
                            self.machine,
                            concerns,
                            "packed integer operation requires shared arrays of the expected shape",
                        ));
                    }
                }
                rows.push((fresh()?, Stored::Established));
            }
            OperationKind::PackedFloatTernary {
                operation: primitive,
                a: first_input,
                b: second_input,
                c: third_input,
            } => {
                use terminal_semantics::PackedFloatRole;
                let result = produced.ok_or_else(|| {
                    self.foreign(concerns, "packed float operation has no owned array result")
                })?;
                if terminal_semantics::packed_float_ternary_operand_type(
                    self.type_index,
                    result.structural_type,
                    *primitive,
                    PackedFloatRole::Result,
                )
                .is_none()
                    || !result.is_unrestricted_plain()
                    || !result.additional_input_qualifications.is_empty()
                    || !result.qualification_establishments.is_empty()
                {
                    return Err(refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "packed float operation requires a plain result array",
                    ));
                }
                for (argument, role) in [
                    (first_input, PackedFloatRole::FirstInput),
                    (second_input, PackedFloatRole::SecondInput),
                    (third_input, PackedFloatRole::ThirdInput),
                ] {
                    let place = self.argument(argument, concerns)?;
                    if argument.access != StructuralAccess::SharedBorrow
                        || !self.projection_type(&place, concerns).is_some_and(|ty| {
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.type_index,
                                ty,
                                *primitive,
                                role,
                            )
                            .is_some()
                        })
                    {
                        return Err(refusal(
                            RefusalReason::Violation,
                            self.machine,
                            concerns,
                            "packed float operation requires shared arrays of the expected shape",
                        ));
                    }
                }
                rows.push((fresh()?, Stored::Established));
            }
            OperationKind::PackedIntegerUnary {
                operation: primitive,
                source,
            } => {
                let result = produced.ok_or_else(|| {
                    self.foreign(concerns, "packed unary operation has no owned array result")
                })?;
                let expected = result.structural_type;
                if terminal_semantics::packed_integer_unary_array_type(
                    self.type_index,
                    expected,
                    *primitive,
                    terminal_semantics::PackedArrayRole::Result,
                )
                .is_none()
                    || !result.is_unrestricted_plain()
                    || !result.additional_input_qualifications.is_empty()
                    || !result.qualification_establishments.is_empty()
                {
                    return Err(refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "packed unary operation has another result shape or authority",
                    ));
                }
                let place = self.argument(source, concerns)?;
                let Some(input_type) = self.projection_type(&place, concerns) else {
                    return Err(refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "packed unary operation requires a shared input array",
                    ));
                };
                if source.access != StructuralAccess::SharedBorrow
                    || terminal_semantics::packed_integer_unary_array_type(
                        self.type_index,
                        input_type,
                        *primitive,
                        terminal_semantics::PackedArrayRole::Input,
                    )
                    .is_none()
                {
                    return Err(refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "packed unary operation requires a shared array of the declared input type",
                    ));
                }
                rows.push((fresh()?, Stored::Established));
            }
            // These operations observe their exact operands and store nothing;
            // readability and same-view measurements remain independently checked.
            OperationKind::ByteSequenceEqual { .. }
            | OperationKind::ByteSequencePredicate { .. } => self.observed_byte_views(operation)?,
            // A fence or pure scalar secrecy operation orders or classifies without replacing storage.
            OperationKind::AtomicFence { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. } => {}
            // A completed port output or register/control operation takes scalar
            // operands and writes no Omega storage place.
            OperationKind::PortWrite { .. }
                if matches!(operation.result, terminal_psi::OperationResult::Unit) => {}
            OperationKind::RegisterAccess { service, event } => {
                let register_operation = event.operation();
                let result_matches = matches!(
                    (register_operation.result_carrier(), &operation.result),
                    (None, terminal_psi::OperationResult::Unit)
                        | (Some(_), terminal_psi::OperationResult::Scalar(_))
                );
                if !register_operation.is_admitted()
                    || service.is_some() != register_operation.requires_service_authority()
                    || !result_matches
                {
                    return Err(self.foreign(
                        concerns,
                        "register access disagrees with its catalog service authority or result",
                    ));
                }
            }
            // `lgdt` reads a borrowed 10-byte descriptor; `sgdt` overwrites it.
            OperationKind::GlobalDescriptorTable {
                operation: action,
                source,
                ..
            } if matches!(operation.result, terminal_psi::OperationResult::Unit) => {
                let place = self.argument(source, concerns)?;
                if action.writes_operand() {
                    if !matches!(
                        source.access,
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    ) {
                        return Err(self.foreign(
                            concerns,
                            "descriptor-table store requires a mutable or write-only byte array loan",
                        ));
                    }
                    rows.push((place, Stored::Established));
                } else if !matches!(
                    source.access,
                    StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                ) {
                    return Err(self.foreign(
                        concerns,
                        "descriptor-table load requires a readable byte array loan",
                    ));
                }
            }
            // `fxsave64` overwrites a borrowed 512-byte area; `fxrstor64` reads it.
            OperationKind::FxState {
                operation: action,
                source,
            } if matches!(operation.result, terminal_psi::OperationResult::Unit) => {
                let place = self.argument(source, concerns)?;
                if action.writes_operand() {
                    if !matches!(
                        source.access,
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    ) {
                        return Err(self.foreign(
                            concerns,
                            "fxsave64 requires a mutable or write-only 512-byte array loan",
                        ));
                    }
                    rows.push((place, Stored::Established));
                } else if !matches!(
                    source.access,
                    StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                ) {
                    return Err(self.foreign(
                        concerns,
                        "fxrstor64 requires a readable 512-byte array loan",
                    ));
                }
            }
            OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::IntegerBitOp { .. }
                if matches!(operation.result, terminal_psi::OperationResult::Scalar(_)) => {}
            OperationKind::ScalarRepresentationView {
                operand,
                landing_obligation,
            } if matches!(operation.result, terminal_psi::OperationResult::Scalar(_)) => {
                let Some(result) = operation.result.scalar() else {
                    return Err(
                        self.foreign(concerns, "scalar representation view has no scalar result")
                    );
                };
                let Some(&operand_type) = value_types.get(*operand) else {
                    return Err(
                        self.foreign(concerns, "scalar representation view operand has no type")
                    );
                };
                let Some(pair) = terminal_semantics::ScalarRepresentationViewPair::classify(
                    operand_type,
                    result.scalar_type,
                ) else {
                    return Err(self.foreign(concerns, "invalid scalar representation view pair"));
                };
                if pair.requires_landing() && landing_obligation.is_none() {
                    return Err(self.foreign(
                        concerns,
                        "scalar representation view missing landing obligation",
                    ));
                }
            }
            OperationKind::ReloadSegmentDescriptors { gdt, scratch, .. }
                if matches!(operation.result, terminal_psi::OperationResult::Scalar(_)) =>
            {
                let gdt_place = self.argument(gdt, concerns)?;
                let scratch_place = self.argument(scratch, concerns)?;
                if gdt.access != StructuralAccess::MutableBorrow
                    || scratch.access != StructuralAccess::MutableBorrow
                {
                    return Err(self.foreign(
                        concerns,
                        "selector reload requires mutable GDT and scratch loans",
                    ));
                }
                rows.push((gdt_place, Stored::Established));
                rows.push((scratch_place, Stored::Established));
            }
            OperationKind::ActivateTaskRegister {
                gdt,
                task_state,
                scratch,
                ..
            } if matches!(operation.result, terminal_psi::OperationResult::Scalar(_)) => {
                let gdt_place = self.argument(gdt, concerns)?;
                let _task_state_place = self.argument(task_state, concerns)?;
                let scratch_place = self.argument(scratch, concerns)?;
                if gdt.access != StructuralAccess::MutableBorrow
                    || scratch.access != StructuralAccess::MutableBorrow
                    || !matches!(
                        task_state.access,
                        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                    )
                {
                    return Err(self.foreign(
                        concerns,
                        "task activation requires mutable GDT, readable task state and mutable scratch loans",
                    ));
                }
                rows.push((gdt_place, Stored::Established));
                rows.push((scratch_place, Stored::Established));
            }
            // The operations that only observe storage.
            OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::CpuSupports { .. }
            | OperationKind::ReadScalarApplication { .. } => {}
            kind if kind.module_invocation().is_some()
                || kind.callable_invocation().is_some()
                || matches!(kind, OperationKind::BoundaryCall { .. }) =>
            {
                if let Some(produced) = produced {
                    rows.push((fresh()?, Stored::Established));
                    rows.extend(
                        self.call_identity_transfers(tables, operation, produced, concerns)?,
                    );
                }
                // Preserve how the callee can change each input. An atomic event
                // through a shared input remains compatible with other shared loans.
                if let Some(regions) =
                    terminal_semantics::borrowed_storage::precise_call_write_regions(
                        self.module,
                        self.lowered,
                        operation,
                        references,
                    )
                    .map_err(|detail| self.foreign(concerns, &detail))?
                {
                    let (upgrade, raw_write) = self.native_write_ceiling(operation, concerns)?;
                    for write in regions {
                        let path = write.written_storage_path();
                        let region = write.region;
                        let root = region.root.ok_or_else(|| {
                            self.foreign(concerns, "a known call write region has no root")
                        })?;
                        let stored = match region.projection.captured_at {
                            Some(at) => Stored::MayChange(MutationSource::NativeAddress(at)),
                            None if write.shared_atomic && !upgrade && !raw_write => {
                                Stored::MayChange(MutationSource::SharedAtomic)
                            }
                            None => Stored::Established,
                        };
                        rows.push((self.stored_at(root, &path, concerns)?, stored));
                    }
                    return Ok(());
                }
                let (upgrade, address) = self.native_write_ceiling(operation, concerns)?;
                if address {
                    let actuals = operation
                        .declared_invocation()
                        .map(|call| call.arguments)
                        .or_else(|| kind.callable_invocation().map(|call| call.arguments))
                        .ok_or_else(|| {
                            self.foreign(
                                concerns,
                                "native write permission has no evaluated call operands",
                            )
                        })?;
                    for &value in actuals {
                        let origin = terminal_semantics::storage::native_borrows::address_origin(
                            self.module,
                            self.lowered,
                            value,
                        );
                        for (at, source) in origin.observed_sources() {
                            rows.push((
                                self.argument(source, concerns)?,
                                Stored::MayChange(MutationSource::NativeAddress(at)),
                            ));
                        }
                    }
                }
                for argument in kind.structural_arguments() {
                    match argument.access {
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => {
                            let backed = self.argument(argument, concerns)?;
                            if !self.operation_preserves_borrowed_extent_descriptor(
                                operation,
                                (0..backed.address_count())
                                    .map(|address_index| backed.address(address_index).root),
                            ) {
                                rows.push((backed, Stored::Established));
                            }
                        }
                        StructuralAccess::SharedBorrow if upgrade => {
                            rows.push((
                                self.argument(argument, concerns)?,
                                Stored::MayChange(MutationSource::BorrowUpgrade),
                            ));
                        }
                        StructuralAccess::Owned | StructuralAccess::SharedBorrow => {}
                    }
                }
                // The callee can also store through the `@mutable` references
                // an argument carries. Each such referent is a write of the
                // call, after every argument's own row, in the order
                // lowering writes them (`publish_write_frames`).
                for argument in kind.structural_arguments() {
                    if !upgrade
                        && !matches!(
                            argument.access,
                            StructuralAccess::MutableBorrow | StructuralAccess::Owned
                        )
                    {
                        continue;
                    }
                    let lent = self.argument(argument, concerns)?;
                    if self.operation_preserves_borrowed_extent_descriptor(
                        operation,
                        (0..lent.address_count())
                            .map(|address_index| lent.address(address_index).root),
                    ) {
                        continue;
                    }
                    let Shape::Typed(structural_type) = self.shape(&lent, concerns)? else {
                        continue;
                    };
                    let referents = self
                        .carried_writable_referents(structural_type, argument.access, upgrade)
                    .ok_or_else(|| {
                        if self.type_index.find(structural_type).is_none() {
                            self.foreign(concerns, "call argument type is absent")
                        } else {
                            self.unsupported(
                                concerns,
                                "a call argument carries references whose referents have no exact paths",
                            )
                        }
                    })?;
                    for referent in referents.exact.iter() {
                        rows.push((beneath(&lent, referent)?, Stored::Established));
                    }
                }
            }
            // An operation over scalar values alone, by Terminal semantics'
            // own word. Anything else may store somewhere this derivation
            // does not know of.
            OperationKind::ActivateTaskRegister { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::MoveStructuralField { .. }
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::TransformContent { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. } => {
                if produced.is_some()
                    || !crate::validates_scalar_result_equation(
                        self.module,
                        self.lowered,
                        operation,
                        value_types,
                    )?
                {
                    return Err(self.foreign(concerns, "an operation whose stores are not derived"));
                }
            }
        }
        Ok(())
    }

    /// A retained exclusive/mutable loan (for example, a foreign registration
    /// returning a lifetime-carrying `Pending<'source>`) permits the holder to
    /// mutate the borrowed backing until the loan ends. Record a `MayChange`
    /// invalidation wherever such a loan leaves `live` so pre-completion value
    /// facts (such as a registration `ensures buffer.value == 41`) cannot
    /// survive past completion.
    pub(in crate::storage::places) fn record_retained_mutable_loan_writes(
        &mut self,
        references: &mut super::DescriptorAnalysis<'a>,
    ) -> Checked<()> {
        let mut candidates: Vec<(usize, usize)> = Vec::new();
        for (block_idx, block) in self.lowered.blocks.iter().enumerate() {
            for (reg_pos, operation) in block.operations.iter().enumerate() {
                if operation.kind.declared_invocation().is_none()
                    && operation.kind.callable_invocation().is_none()
                {
                    continue;
                }
                let arguments = operation.kind.structural_arguments();
                let has_mutable_argument = arguments.iter().any(|argument| {
                    matches!(
                        argument.access,
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    ) || (argument.access == StructuralAccess::SharedBorrow
                        && self
                            .native_write_ceiling(operation, Construct::Operation(operation.id))
                            .is_ok_and(|(upgrade, _)| upgrade))
                });
                if !has_mutable_argument {
                    continue;
                }
                let result_borrows =
                    operation
                        .result
                        .as_structural()
                        .is_some_and(|structural_result| {
                            self.type_index
                                .has_borrowed_storage(structural_result.structural_type)
                        });
                let qualifies = result_borrows
                    || (arguments.len() >= 2
                        && arguments.iter().any(|argument| {
                            self.root_type(argument.place, Construct::Operation(operation.id))
                                .is_ok_and(|ty| self.type_index.has_borrowed_storage(ty))
                        }));
                if qualifies {
                    candidates.push((block_idx, reg_pos));
                }
            }
        }
        if candidates.is_empty() {
            return Ok(());
        }
        let flow = references.flow_arc(self.machine).ok();
        let flow_predecessors = flow
            .as_deref()
            .map(terminal_semantics::descriptor_lifetimes::FlowPredecessors::new);
        let tail_cutoff =
            flow.as_deref()
                .zip(flow_predecessors.as_ref())
                .map(|(flow, predecessors)| {
                    terminal_semantics::reference_ends::dead_tail_cutoff(
                        self.module,
                        self.lowered,
                        flow,
                        predecessors,
                    )
                });
        let log_by_pos: std::cell::OnceCell<Vec<(BlockId, usize, usize)>> =
            std::cell::OnceCell::new();
        let mut writes = Vec::new();
        for (block_idx, register_position) in candidates {
            let block = &self.lowered.blocks[block_idx];
            let operation = &block.operations[register_position];
            let arguments = operation.kind.structural_arguments();
            if arguments.is_empty() {
                continue;
            }
            // A call that returns a transparent reference or view
            // (`@mutable T`, `@mutable [T]`, `@mutable [u8]`) has no hidden
            // completion hook: non-invocation uses (reads, case checks,
            // copies) cannot mutate the referent, and stores/calls through
            // the reference already record their own writes in `self.log`.
            let transparent_reference = operation
                .result
                .as_structural()
                .and_then(|result| self.type_index.find(result.structural_type))
                .is_some_and(|decl| {
                    matches!(
                        decl.shape,
                        StructuralTypeShape::Reference { .. }
                            | StructuralTypeShape::ByteSequence(
                                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                            )
                            | StructuralTypeShape::ElementView { .. }
                    )
                });
            let concerns = Construct::Operation(operation.id);
            let reg_pos_u32 = crate::position(register_position, self.machine)?;
            let retained = if let Some(predecessors) = flow_predecessors.as_ref() {
                terminal_semantics::reference_call_lifetimes_indexed(
                    self.module,
                    self.lowered,
                    operation,
                    references,
                    terminal_semantics::CallLifetimeIndex {
                        predecessors,
                        cutoff: tail_cutoff.as_ref(),
                        at: (block.id, reg_pos_u32),
                        include_surviving: false,
                    },
                )
            } else {
                terminal_semantics::reference_call_lifetimes(
                    self.module,
                    self.lowered,
                    operation,
                    references,
                )
            }
            .map_err(|error| {
                refusal(
                    crate::storage::owned_cleanup::descriptor_graph_refusal_reason(&error),
                    self.machine,
                    concerns,
                    &error.in_module(self.module),
                )
            })?;
            for loan in retained {
                let Some(argument) = arguments.get(loan.position) else {
                    continue;
                };
                if !loan.upgraded_mutability
                    && !matches!(
                        argument.access,
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    )
                {
                    continue;
                }
                let destination = self.stored_at(argument.place, &loan.path, concerns)?;
                let Some(backing) = self.optional_backing(
                    references,
                    &destination,
                    block.id,
                    register_position,
                    concerns,
                    true,
                )?
                else {
                    continue;
                };
                if self.operation_preserves_borrowed_extent_descriptor(
                    operation,
                    (0..backing.address_count())
                        .map(|address_index| backing.address(address_index).root),
                ) || self.result_preserves_borrowed_extent_descriptor(
                    operation,
                    (0..backing.address_count())
                        .map(|address_index| backing.address(address_index).root),
                ) {
                    continue;
                }
                let already_written_at = |block: BlockId, position: usize| {
                    if self.log.is_empty() || backing.address_count() == 0 {
                        return false;
                    }
                    let ordered = log_by_pos.get_or_init(|| {
                        let mut rows: Vec<(BlockId, usize, usize)> = self
                            .log
                            .iter()
                            .enumerate()
                            .map(|(row_index, row)| (row.block, row.position, row_index))
                            .collect();
                        if rows.len() > 1
                            && !rows.is_sorted_by_key(|&(block, position, _)| (block, position))
                        {
                            rows.sort_unstable_by_key(|&(block, position, _)| (block, position));
                        }
                        rows
                    });
                    let start = ordered.partition_point(|&(row_block, row_position, _)| {
                        (row_block, row_position) < (block, position)
                    });
                    if !ordered
                        .get(start)
                        .is_some_and(|&(row_block, row_position, _)| {
                            (row_block, row_position) == (block, position)
                        })
                    {
                        return false;
                    }
                    let end = start
                        + 1
                        + ordered[start + 1..].partition_point(|&(row_block, row_position, _)| {
                            (row_block, row_position) == (block, position)
                        });
                    ordered[start..end].iter().any(|&(_, _, row_idx)| {
                        let row = &self.log[row_idx];
                        (0..backing.address_count()).all(|bi| {
                            let target = backing.address(bi);
                            (0..row.backing.address_count()).any(|wi| {
                                let written = row.backing.address(wi);
                                written.root == target.root
                                    && target.segments.starts_with(&written.segments)
                            })
                        })
                    })
                };
                for &(live_block, live_pos) in &loan.lifetime.live {
                    if (live_block, live_pos) == (block.id, reg_pos_u32) {
                        continue;
                    }
                    let Some(target_block) = self.lowered.blocks.get(index(live_block.get()))
                    else {
                        continue;
                    };
                    let live_index = live_pos as usize;
                    if live_index < target_block.operations.len() {
                        if !loan.lifetime.live.contains(&(live_block, live_pos + 1))
                            && !already_written_at(live_block, live_index + 1)
                        {
                            let op_at = &target_block.operations[live_index];
                            if transparent_reference
                                && op_at.kind.declared_invocation().is_none()
                                && op_at.kind.callable_invocation().is_none()
                            {
                                continue;
                            }
                            writes.push(Logged {
                                destination: destination.clone(),
                                backing: backing.clone(),
                                block: live_block,
                                position: live_index + 1,
                                operation: op_at.id,
                                stored: Stored::MayChange(MutationSource::RetainedMutableLoan),
                            });
                        }
                    } else if !transparent_reference
                        && live_index == target_block.operations.len()
                        && !already_written_at(live_block, target_block.operations.len())
                        && flow
                            .as_ref()
                            .and_then(|flow| flow.get(&(live_block, live_pos)))
                            .is_some_and(|step| {
                                step.successors
                                    .iter()
                                    .any(|edge| !loan.lifetime.live.contains(&edge.target))
                            })
                        && let Some(op_last) = target_block.operations.last()
                    {
                        writes.push(Logged {
                            destination: destination.clone(),
                            backing: backing.clone(),
                            block: live_block,
                            position: target_block.operations.len(),
                            operation: op_last.id,
                            stored: Stored::MayChange(MutationSource::RetainedMutableLoan),
                        });
                    }
                }
            }
        }
        if !writes.is_empty() {
            let log = &mut self.forming().log;
            log.extend(writes);
            if log.len() > 1 && !log.is_sorted_by_key(|row| (row.block, row.position)) {
                log.sort_by_key(|row| (row.block, row.position));
            }
        }
        Ok(())
    }

    fn is_borrowed_descriptor_root(&self, root: semantic_vocabulary::PlaceId) -> bool {
        let Some(mut ty) = self.lowered.structural_place_type(root) else {
            return false;
        };
        for _ in 0..8 {
            let Some(decl) = self.type_index.find(ty) else {
                return false;
            };
            if let StructuralTypeShape::Reference { referent, .. } = decl.shape {
                ty = referent;
                continue;
            }
            let ident = self.module.identities.text(decl.declaration_identity);
            return ident == Some("toolchain::BackedRange");
        }
        false
    }

    fn operation_preserves_borrowed_extent_descriptor(
        &self,
        operation: &Operation,
        roots: impl ExactSizeIterator<Item = semantic_vocabulary::PlaceId>,
    ) -> bool {
        let OperationKind::BoundaryCall { boundary, .. } = &operation.kind else {
            return false;
        };
        let (preserves_extent_descriptor, is_core_resident_view) = self
            .module
            .boundary_machine(*boundary)
            .and_then(|decl| decl.declaration.as_ref())
            .map_or((false, false), |decl| {
                let core_resident_view = matches!(
                    decl.execution,
                    terminal_psi::CheckedBoundaryExecution::CoreResident(
                        language_core::sealed_intrinsics::CoreResidentOperation::BorrowShared
                            | language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
                            | language_core::sealed_intrinsics::CoreResidentOperation::BorrowPinnedMut
                            | language_core::sealed_intrinsics::CoreResidentOperation::PinnedAsRef
                            | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSlice
                            | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSliceMut
                    ) | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                    | terminal_psi::CheckedBoundaryExecution::CoreEach(
                        language_core::sealed_intrinsics::CoreEachOperation::BorrowOne
                            | language_core::sealed_intrinsics::CoreEachOperation::BorrowOneMut
                            | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOne
                            | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOneMut
                    )
                );
                (
                    matches!(
                        decl.execution,
                        terminal_psi::CheckedBoundaryExecution::AccessView
                    ) || core_resident_view,
                    core_resident_view,
                )
            });
        if !preserves_extent_descriptor || roots.len() == 0 {
            return false;
        }
        if is_core_resident_view {
            return true;
        }
        let mut roots = roots;
        roots.all(|root| self.is_borrowed_descriptor_root(root))
    }

    /// A returned value whose only mutable borrows are `AccessView` references
    /// (such as `view_backing_mut_from_profile`'s `AccessOutcome<@mutable View,
    /// AccessBorrowReturn, ...>`) writes only the external backing memory
    /// described by a `BackedRange`, never the descriptor's own `base` or
    /// `length` fields after the call returns.
    fn result_preserves_borrowed_extent_descriptor(
        &self,
        operation: &Operation,
        roots: impl ExactSizeIterator<Item = semantic_vocabulary::PlaceId>,
    ) -> bool {
        if roots.len() == 0 {
            return false;
        }
        let Some(result) = operation.result.as_structural() else {
            return false;
        };
        let mut roots = roots;
        if !roots.all(|root| self.is_borrowed_descriptor_root(root)) {
            return false;
        }
        let mut visited = Vec::new();
        self.type_cannot_mutate_extent_descriptor(result.structural_type, &mut visited)
    }

    fn type_cannot_mutate_extent_descriptor(
        &self,
        type_id: semantic_vocabulary::StructuralTypeId,
        visited: &mut Vec<semantic_vocabulary::StructuralTypeId>,
    ) -> bool {
        if visited.contains(&type_id) {
            return true;
        }
        visited.push(type_id);
        let Some(decl) = self.type_index.find(type_id) else {
            return false;
        };
        match &decl.shape {
            StructuralTypeShape::PrimitiveScalar(_) => true,
            StructuralTypeShape::Reference { referent, access } => match access {
                StructuralAccess::SharedBorrow => true,
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => {
                    self.type_index.find(*referent).is_some_and(|ref_decl| {
                        matches!(
                            ref_decl.shape,
                            StructuralTypeShape::Record {
                                storage: terminal_psi::StructuralRecordStorage::AccessView(_),
                                ..
                            }
                        )
                    })
                }
                StructuralAccess::Owned => false,
            },
            StructuralTypeShape::FixedArray { element, .. } => {
                self.type_cannot_mutate_extent_descriptor(*element, visited)
            }
            StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => {
                decl.shape.fields().all(|field| match field.field_type {
                    terminal_psi::StructuralFieldType::Scalar(_)
                    | terminal_psi::StructuralFieldType::BoundedInteger(_)
                    | terminal_psi::StructuralFieldType::RefinedScalar(_)
                    | terminal_psi::StructuralFieldType::IeeeFloat(_)
                    | terminal_psi::StructuralFieldType::Erased { .. } => true,
                    terminal_psi::StructuralFieldType::Structural(field_ty) => {
                        self.type_cannot_mutate_extent_descriptor(field_ty, visited)
                    }
                    terminal_psi::StructuralFieldType::Atomic(_)
                    | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                    | terminal_psi::StructuralFieldType::ByteSequence(_)
                    | terminal_psi::StructuralFieldType::PredicateByteSequence { .. } => false,
                })
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => false,
        }
    }
}

/// Flat two-level CSR mapping `(block_slot, root_place) -> &[log_index]` in
/// ascending authored log order. Replaces `Vec<Vec<(PlaceId, Vec<usize>)>>`
/// so building avoids per-block/per-root heap `Vec` allocations and O(R^2)
/// `Vec::insert` shifts, and `reaching_writes_rev` probes contiguous slices.
#[derive(Default)]
pub(super) struct BlockWriteIndex {
    block_root_offsets: Vec<u32>, // Length `block_count + 1`; slices `roots` per block slot.
    roots: Vec<PlaceId>, // Sorted strictly ascending within each block's slice for binary search.
    root_write_offsets: Vec<u32>, // Length `roots.len() + 1`; slices `writes` per `(block, root)`.
    writes: Vec<usize>,  // Ascending indices into `StoragePlan::log`.
}

impl BlockWriteIndex {
    fn build(block_count: usize, mut raw_entries: Vec<(usize, PlaceId, usize)>) -> Self {
        if raw_entries.is_empty() {
            return Self::default();
        }
        if raw_entries.len() > 1 && !raw_entries.is_sorted() {
            raw_entries.sort_unstable();
        }
        raw_entries.dedup();
        let mut block_root_offsets = Vec::with_capacity(block_count + 1);
        let mut roots = Vec::new();
        let mut root_write_offsets = Vec::new();
        let mut writes = Vec::with_capacity(raw_entries.len());
        let mut current_block = 0usize;
        let mut entry_cursor = 0usize;
        while current_block < block_count {
            block_root_offsets.push(roots.len() as u32);
            while entry_cursor < raw_entries.len() && raw_entries[entry_cursor].0 == current_block {
                let root = raw_entries[entry_cursor].1;
                roots.push(root);
                root_write_offsets.push(writes.len() as u32);
                while entry_cursor < raw_entries.len()
                    && raw_entries[entry_cursor].0 == current_block
                    && raw_entries[entry_cursor].1 == root
                {
                    writes.push(raw_entries[entry_cursor].2);
                    entry_cursor += 1;
                }
            }
            current_block += 1;
        }
        block_root_offsets.push(roots.len() as u32);
        root_write_offsets.push(writes.len() as u32);
        Self {
            block_root_offsets,
            roots,
            root_write_offsets,
            writes,
        }
    }

    fn writes_for(&self, block_slot: usize, root: PlaceId) -> &[usize] {
        if block_slot + 1 >= self.block_root_offsets.len() {
            return &[];
        }
        let root_start = self.block_root_offsets[block_slot] as usize;
        let root_end = self.block_root_offsets[block_slot + 1] as usize;
        let block_roots = &self.roots[root_start..root_end];
        let local_pos = if block_roots.len() <= 8 {
            block_roots.iter().position(|&id| id == root)
        } else {
            block_roots.binary_search(&root).ok()
        };
        let Some(local_pos) = local_pos else {
            return &[];
        };
        let global_root = root_start + local_pos;
        let write_start = self.root_write_offsets[global_root] as usize;
        let write_end = self.root_write_offsets[global_root + 1] as usize;
        &self.writes[write_start..write_end]
    }
}

impl Storage<'_> {
    /// The authenticated store log is immutable once captured addresses and
    /// byte-payload effects have been installed. Preserve the log's order,
    /// including multiple writes at the same point.
    pub(super) fn index_reaching_writes(&mut self) {
        let block_count = self.graph.block_count();
        let plan = self.forming();
        plan.last_root_writes = Some(std::sync::OnceLock::new());
        plan.written_roots = super::InlineBitset::new();
        plan.block_log_ranges.clear();
        plan.block_log_ranges.resize(block_count, 0..0);
        let mut raw_entries: Vec<(usize, PlaceId, usize)> = Vec::with_capacity(plan.log.len());
        for (log_index, row) in plan.log.iter().enumerate() {
            let slot = index(row.block.get());
            if let Some(range) = plan.block_log_ranges.get_mut(slot) {
                if range.start == range.end {
                    *range = log_index..(log_index + 1);
                } else {
                    range.end = log_index + 1;
                }
            } else {
                continue;
            }
            let mut previous = None;
            for address in 0..row.backing.address_count() {
                let root = row.backing.address(address).root;
                if previous.replace(root) != Some(root) {
                    plan.written_roots.insert(index(root.get()));
                    raw_entries.push((slot, root, log_index));
                }
            }
        }
        plan.writes_by_block = BlockWriteIndex::build(block_count, raw_entries);
    }

    /// Each operation has a unique normal continuation. The completed log
    /// groups all its writes there, including view and loan effects, in order.
    pub(super) fn operation_writes(&self, operation: OperationId) -> Checked<&[Logged]> {
        let (block, after) = self
            .graph
            .locate(super::ProgramPoint::AfterOperation(operation))?;
        let rows = self
            .block_log_ranges
            .get(index(block.get()))
            .and_then(|range| self.log.get(range.clone()))
            .ok_or_else(|| {
                self.foreign(Construct::Operation(operation), "missing block write range")
            })?;
        let start = rows.partition_point(|row| row.position < after);
        let remaining = &rows[start..];
        let writes = &remaining[..remaining.partition_point(|row| row.position == after)];
        if writes.iter().any(|row| row.operation != operation) {
            return Err(self.foreign(
                Construct::Operation(operation),
                "write at a foreign operation",
            ));
        }
        Ok(writes)
    }

    /// Writes in `block` at or before `up_to` that share a physical root with
    /// `watched`, yielded in reverse authored order (latest position and latest
    /// log entry first).
    pub(super) fn reaching_writes_rev(
        &self,
        block: BlockId,
        up_to: usize,
        watched: &Backing,
    ) -> impl Iterator<Item = (usize, &Logged)> {
        let slot = index(block.get());
        let root = watched.address(0).root;
        let (selected, all) = if watched.address(watched.address_count() - 1).root == root {
            let rows = self.writes_by_block.writes_for(slot, root);
            let end = if up_to == usize::MAX {
                rows.len()
            } else {
                rows.partition_point(|&log_index| self.log[log_index].position <= up_to)
            };
            (&rows[..end], 0..0)
        } else {
            // A query with several possible roots still considers every write
            // in the block, once, in reverse authored order.
            let range = self.block_log_ranges.get(slot).cloned().unwrap_or(0..0);
            let end = if up_to == usize::MAX {
                range.end
            } else {
                range.start + self.log[range.clone()].partition_point(|row| row.position <= up_to)
            };
            (&[][..], range.start..end)
        };
        selected
            .iter()
            .rev()
            .copied()
            .chain(all.rev())
            .map(|log_index| (log_index, &self.log[log_index]))
    }

    /// Checked call `ensures` clauses stating `|proof|::Identity::<T>(result[.rpath], formal[.fpath])`
    /// where `formal` is an owned or shared structural input establish typed value identity between
    /// the projected result and the argument's pre-call value.
    fn call_identity_transfers(
        &self,
        tables: &MachineTables,
        operation: &Operation,
        produced: &terminal_psi::StructuralOperationResult,
        concerns: Construct,
    ) -> Checked<Vec<(Lineage, Stored)>> {
        use semantic_vocabulary::{
            CanonicalStructuralPathSegment, ClauseOperand, Proposition, TargetMachineCallable,
        };
        use terminal_check_tables::edges::Callee;

        let Some(inputs) = crate::calls::call_contracts::operation_inputs(operation) else {
            return Ok(Vec::new());
        };
        let (clauses, formals, result_formal): (
            Vec<&Proposition>,
            &[terminal_psi::StructuralParameterDeclaration],
            Option<(
                semantic_vocabulary::PlaceId,
                semantic_vocabulary::StructuralTypeId,
            )>,
        ) = match inputs.callee {
            Callee::Declared(TargetMachineCallable::Machine(callee)) => {
                let Some(contract) = self
                    .module
                    .invocation_machine_contract(callee, inputs.required_contract)
                else {
                    return Ok(Vec::new());
                };
                (
                    contract
                        .ensures
                        .iter()
                        .map(|clause| &clause.proposition)
                        .collect(),
                    &contract.structural_parameters,
                    contract.result.structural().map(|structural_result| {
                        (structural_result.place, structural_result.structural_type)
                    }),
                )
            }
            Callee::Selected { callable } => {
                let Ok(contract) = inputs.selected_contract(self.module, tables, callable) else {
                    return Ok(Vec::new());
                };
                (
                    contract
                        .proof
                        .ensures
                        .iter()
                        .map(|clause| &clause.proposition)
                        .collect(),
                    &contract.structural_parameters,
                    contract.proof_result.structural().map(|structural_result| {
                        (structural_result.place, structural_result.structural_type)
                    }),
                )
            }
            Callee::Declared(TargetMachineCallable::Boundary(boundary)) => {
                let Some(boundary) = self.module.boundary_machine(boundary) else {
                    return Ok(Vec::new());
                };
                (
                    boundary.scalar_ensures.iter().collect(),
                    &boundary.structural_parameters,
                    boundary.structural_contract_result(),
                )
            }
        };
        let Some((result_formal_place, result_formal_type)) = result_formal else {
            return Ok(Vec::new());
        };
        let mut flat = Vec::new();
        let mut pending = clauses;
        while let Some(clause) = pending.pop() {
            if let Proposition::Conjunction(parts) = clause {
                pending.extend(parts.iter().rev());
            } else {
                flat.push(clause);
            }
        }
        let to_segments = |path: &[CanonicalStructuralPathSegment]| -> Option<Vec<Segment>> {
            path.iter()
                .map(|step| match step {
                    CanonicalStructuralPathSegment::Field(field) => Some(Segment::Field(*field)),
                    CanonicalStructuralPathSegment::Case(case) => Some(Segment::Case(*case)),
                    CanonicalStructuralPathSegment::FixedIndex(index) => {
                        Some(Segment::FixedIndex(*index))
                    }
                    CanonicalStructuralPathSegment::Referent => None,
                })
                .collect()
        };
        let mut transfers = Vec::new();
        let produced_root = Lineage {
            root: produced.place,
            segments: Vec::new(),
        };
        for clause in flat {
            let Proposition::DeclarationIdentity(identity) = clause else {
                continue;
            };
            if identity.is_float_meaning()
                || identity.is_byte_contents()
                || identity.validate().is_err()
            {
                continue;
            }
            let left = &identity.values[identity.left as usize];
            let right = &identity.values[identity.right as usize];
            let (ClauseOperand::Input(left_operand), ClauseOperand::Input(right_operand)) =
                (&left.operand, &right.operand)
            else {
                continue;
            };
            let (res_subj, argument_subj) = if left_operand.root() == result_formal_place
                && right_operand.root() != result_formal_place
            {
                (left_operand, right_operand)
            } else if right_operand.root() == result_formal_place
                && left_operand.root() != result_formal_place
            {
                (right_operand, left_operand)
            } else {
                continue;
            };
            let Some((position, formal)) = formals
                .iter()
                .enumerate()
                .find(|(_, formal)| formal.place == argument_subj.root())
            else {
                continue;
            };
            if !matches!(
                formal.access,
                StructuralAccess::Owned | StructuralAccess::SharedBorrow
            ) {
                continue;
            }
            let Some(actual_arg) = inputs.structural_arguments.get(position) else {
                continue;
            };
            let res_path =
                if res_subj.path().is_empty() || result_formal_type == produced.structural_type {
                    res_subj.path().to_vec()
                } else {
                    let Some(translated) = terminal_semantics::call_projection::translate(
                        self.types,
                        result_formal_type,
                        produced.structural_type,
                        res_subj.path(),
                    ) else {
                        continue;
                    };
                    translated
                };
            let Some(dest_segments) = to_segments(&res_path) else {
                continue;
            };
            let destination = produced_root.beneath(&dest_segments);
            let actual = self.argument(actual_arg, concerns)?;
            let argument_path = if argument_subj.path().is_empty() {
                Vec::new()
            } else {
                let Some(actual_type) = self.projection_type(&actual, concerns) else {
                    continue;
                };
                if formal.structural_type == actual_type {
                    argument_subj.path().to_vec()
                } else {
                    let Some(translated) = terminal_semantics::call_projection::translate(
                        self.types,
                        formal.structural_type,
                        actual_type,
                        argument_subj.path(),
                    ) else {
                        continue;
                    };
                    translated
                }
            };
            let Some(src_segments) = to_segments(&argument_path) else {
                continue;
            };
            let source = actual.beneath(&src_segments);
            if self.shape(&destination, concerns).is_err()
                || self.shape(&source, concerns).is_err()
                || !self.is_pure_value_projection(&produced_root, &dest_segments, concerns)?
                || !self.is_pure_value_projection(&actual, &src_segments, concerns)?
            {
                continue;
            }
            transfers.push((destination, Stored::IdentityTransfer(source)));
        }
        Ok(transfers)
    }

    /// Whether projecting `suffix` beneath `base` observes only components of
    /// the value itself (fields, sum cases, fixed-array elements, and embedded
    /// descriptor extents), never dereferencing a borrow (`Referent`) or
    /// reading referenced storage behind a view (`contracts.md`: descriptor
    /// identity proves nothing about referenced storage contents).
    pub(in crate::storage::places) fn is_pure_value_projection(
        &self,
        base: &Lineage,
        suffix: &[Segment],
        concerns: Construct,
    ) -> Checked<bool> {
        let mut current = base.clone();
        for (step_index, &step) in suffix.iter().enumerate() {
            match step {
                Segment::Field(_) | Segment::Case(_) => {
                    current.segments.push(step);
                }
                Segment::Extent => {
                    return Ok(step_index + 1 == suffix.len());
                }
                Segment::FixedIndex(_) | Segment::RuntimeIndex { .. } => {
                    let Shape::Typed(ty) = self.shape(&current, concerns)? else {
                        return Ok(false);
                    };
                    if !matches!(
                        self.declaration(ty, concerns)?.shape,
                        StructuralTypeShape::FixedArray { .. }
                    ) {
                        return Ok(false);
                    }
                    current.segments.push(step);
                }
                Segment::Referent
                | Segment::FixedRange { .. }
                | Segment::RepresentationView { .. }
                | Segment::AnyElement
                | Segment::UnknownContents => {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod block_write_csr_tests {
    use super::BlockWriteIndex;
    use semantic_vocabulary::PlaceId;

    fn place(raw: u64) -> PlaceId {
        PlaceId::new(raw).expect("non-zero place id")
    }

    #[test]
    fn block_write_index_csr_groups_blocks_and_roots_in_ascending_log_order() {
        let empty = BlockWriteIndex::build(3, Vec::new());
        assert!(empty.writes_for(0, place(1)).is_empty());

        // Block 0 has 10 distinct roots (exercises binary search > 8 path),
        // Block 1 is empty, Block 2 has out-of-order roots & duplicate entry.
        let mut raw = Vec::new();
        for root_raw in (1u64..=10).rev() {
            raw.push((0, place(root_raw), (root_raw as usize) * 2));
        }
        raw.push((0, place(5), 100));
        raw.push((2, place(4), 12));
        raw.push((2, place(2), 10));
        raw.push((2, place(4), 12)); // duplicate
        raw.push((2, place(4), 15));

        let index = BlockWriteIndex::build(3, raw);
        assert_eq!(index.writes_for(0, place(5)), &[10, 100]);
        assert_eq!(index.writes_for(0, place(1)), &[2]);
        assert!(index.writes_for(0, place(99)).is_empty());
        assert!(index.writes_for(1, place(1)).is_empty());
        assert_eq!(index.writes_for(2, place(2)), &[10]);
        assert_eq!(index.writes_for(2, place(4)), &[12, 15]);
        assert!(index.writes_for(9, place(1)).is_empty());
    }
}
