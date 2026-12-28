//! CSR storage for the variable-width columns of executable machines.
//!
//! A builder owns its unfinished rows. At the module boundary, move each
//! column into one allocation in machine/block order. Clones of a finished
//! program share those columns. An optimizer editing one range detaches just
//! its rows, including when the original program is still being checked.

use crate::{Block, TerminalModule};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

pub struct ModuleSlab<T> {
    rows: Vec<T>,
}

#[derive(Clone)]
pub struct SlabRange<T>(Storage<T>);

enum Storage<T> {
    Building(Vec<T>),
    Sealed {
        slab: Arc<ModuleSlab<T>>,
        start: u32,
        len: u32,
    },
}

impl<T: Clone> Clone for Storage<T> {
    fn clone(&self) -> Self {
        match self {
            Self::Building(rows) => Self::Building(rows.clone()),
            Self::Sealed { slab, start, len } => Self::Sealed {
                slab: Arc::clone(slab),
                start: *start,
                len: *len,
            },
        }
    }
}

impl<T> Default for SlabRange<T> {
    fn default() -> Self {
        Vec::new().into()
    }
}

impl<T> From<Vec<T>> for SlabRange<T> {
    fn from(rows: Vec<T>) -> Self {
        Self(Storage::Building(rows))
    }
}

impl<T> FromIterator<T> for SlabRange<T> {
    fn from_iter<I: IntoIterator<Item = T>>(rows: I) -> Self {
        Vec::from_iter(rows).into()
    }
}

impl<T> Deref for SlabRange<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        match &self.0 {
            Storage::Building(rows) => rows,
            Storage::Sealed { slab, start, len } => {
                let start = *start as usize;
                &slab.rows[start..start + *len as usize]
            }
        }
    }
}

impl<T: Clone> DerefMut for SlabRange<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.edit()
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for SlabRange<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_slice().fmt(formatter)
    }
}

impl<T: PartialEq> PartialEq for SlabRange<T> {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<T: Eq> Eq for SlabRange<T> {}

impl<T> SlabRange<T> {
    pub fn as_slice(&self) -> &[T] {
        self
    }

    pub fn len(&self) -> usize {
        match &self.0 {
            Storage::Building(rows) => rows.len(),
            Storage::Sealed { len, .. } => *len as usize,
        }
    }

    /// True when this range owns a non-empty `Building` vector (e.g. after an
    /// optimizer edit detached it from a shared `ModuleSlab`).
    pub fn is_building_non_empty(&self) -> bool {
        matches!(&self.0, Storage::Building(rows) if !rows.is_empty())
    }

    /// Mutable access to an owned `Building` vector without detaching a sealed slab.
    fn building_mut(&mut self) -> Option<&mut [T]> {
        match &mut self.0 {
            Storage::Building(rows) => Some(rows.as_mut_slice()),
            Storage::Sealed { .. } => None,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl<T: Clone> SlabRange<T> {
    fn edit(&mut self) -> &mut Vec<T> {
        match &mut self.0 {
            Storage::Building(_) => {}
            Storage::Sealed { slab, start, len } => {
                let start = *start as usize;
                let rows = slab.rows[start..start + *len as usize].to_vec();
                self.0 = Storage::Building(rows);
            }
        }
        let Storage::Building(rows) = &mut self.0 else {
            unreachable!("detached range")
        };
        rows
    }

    pub fn push(&mut self, row: T) {
        self.edit().push(row);
    }

    pub fn truncate(&mut self, len: usize) {
        if self.len() > len {
            self.edit().truncate(len);
        }
    }

    pub fn clear(&mut self) {
        *self = Self::default();
    }

    pub fn retain(&mut self, keep: impl FnMut(&T) -> bool) {
        self.edit().retain(keep);
    }

    pub fn pop(&mut self) -> Option<T> {
        self.edit().pop()
    }

    pub fn drain(&mut self, range: impl std::ops::RangeBounds<usize>) -> std::vec::Drain<'_, T> {
        self.edit().drain(range)
    }

    pub fn splice<I: IntoIterator<Item = T>>(
        &mut self,
        range: impl std::ops::RangeBounds<usize>,
        replace: I,
    ) -> std::vec::Splice<'_, I::IntoIter> {
        self.edit().splice(range, replace)
    }

    pub fn remove(&mut self, index: usize) -> T {
        self.edit().remove(index)
    }

    pub fn insert(&mut self, index: usize, row: T) {
        self.edit().insert(index, row);
    }
}

impl<T: Clone> Extend<T> for SlabRange<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, rows: I) {
        self.edit().extend(rows);
    }
}

impl<'rows, T> IntoIterator for &'rows SlabRange<T> {
    type Item = &'rows T;
    type IntoIter = std::slice::Iter<'rows, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'rows, T: Clone> IntoIterator for &'rows mut SlabRange<T> {
    type Item = &'rows mut T;
    type IntoIter = std::slice::IterMut<'rows, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl<T: Clone> IntoIterator for SlabRange<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.into_vec().into_iter()
    }
}

impl<T: Clone> SlabRange<T> {
    pub fn into_vec(self) -> Vec<T> {
        match self.0 {
            Storage::Building(rows) => rows,
            Storage::Sealed { .. } => self.to_vec(),
        }
    }
}

impl<T: Clone> ModuleSlab<T> {
    fn pack<'rows>(ranges: impl Iterator<Item = &'rows mut SlabRange<T>>)
    where
        T: 'rows,
    {
        let mut ranges: Vec<_> = ranges.filter(|range| !range.is_empty()).collect();
        if ranges.is_empty() {
            return;
        }
        let mut rows = Vec::with_capacity(ranges.iter().map(|range| range.len()).sum());
        let mut ends = Vec::with_capacity(ranges.len());
        for range in &mut ranges {
            rows.extend(std::mem::take(*range));
            ends.push(rows.len());
        }
        let slab = Arc::new(Self { rows });
        let mut start = 0;
        for (range, end) in ranges.into_iter().zip(ends) {
            range.0 = Storage::Sealed {
                slab: Arc::clone(&slab),
                start: u32::try_from(start).expect("module slab offset fits in u32"),
                len: u32::try_from(end - start).expect("module slab length fits in u32"),
            };
            start = end;
        }
    }
}

/// Per-wave O(1) pointer-keyed open-addressed table for re-homing shared
/// `Arc<[StructuralPathSegment]>` slices onto fresh coordinator pages without
/// un-deduplicating intra-wave sharing or creating cross-wave refcount sharing.
struct PathArcRehomer {
    keys: Vec<usize>,
    values: Vec<Option<Arc<[crate::StructuralPathSegment]>>>,
    len: usize,
}

impl PathArcRehomer {
    fn enabled() -> Self {
        let capacity = 256;
        Self {
            keys: vec![0; capacity],
            values: vec![None; capacity],
            len: 0,
        }
    }

    #[inline]
    fn hash_ptr(address: usize) -> usize {
        (address.wrapping_mul(0x9E37_79B9_7F4A_7C15_u64 as usize)) >> 16
    }

    fn grow(&mut self) {
        let new_capacity = (self.keys.len() * 2).max(256);
        let mask = new_capacity - 1;
        let mut new_keys = vec![0usize; new_capacity];
        let mut new_values: Vec<Option<Arc<[crate::StructuralPathSegment]>>> =
            vec![None; new_capacity];
        for (old_key, old_value) in self.keys.iter().copied().zip(self.values.drain(..)) {
            if let Some(entry) = old_value {
                let mut slot = Self::hash_ptr(old_key) & mask;
                while new_values[slot].is_some() {
                    slot = (slot + 1) & mask;
                }
                new_keys[slot] = old_key;
                new_values[slot] = Some(entry);
            }
        }
        self.keys = new_keys;
        self.values = new_values;
    }

    fn rehome(&mut self, path: &mut Arc<[crate::StructuralPathSegment]>) {
        let old_ptr = path.as_ptr() as usize;
        if self.len * 2 >= self.keys.len() {
            self.grow();
        }
        let mask = self.keys.len() - 1;
        let mut slot = Self::hash_ptr(old_ptr) & mask;
        loop {
            match &self.values[slot] {
                Some(fresh) if self.keys[slot] == old_ptr => {
                    *path = Arc::clone(fresh);
                    return;
                }
                Some(_) => {
                    slot = (slot + 1) & mask;
                }
                None => {
                    let fresh: Arc<[crate::StructuralPathSegment]> = Arc::from(path.as_ref());
                    self.keys[slot] = old_ptr;
                    self.values[slot] = Some(Arc::clone(&fresh));
                    self.len += 1;
                    *path = fresh;
                    return;
                }
            }
        }
    }
}

fn trim_vec_mode<T>(items: &mut Vec<T>, rehome: bool) {
    if items.is_empty() {
        if items.capacity() > 0 {
            *items = Vec::new();
        }
        return;
    }
    if rehome {
        let mut fresh = Vec::with_capacity(items.len());
        fresh.append(items);
        *items = fresh;
    } else {
        let count = items.len();
        let capacity = items.capacity();
        if capacity > count && capacity >= 4 {
            items.shrink_to_fit();
        }
    }
}

fn trim_vec<T>(items: &mut Vec<T>) {
    trim_vec_mode(items, true);
}

fn rehome_cloned_vec<T: Clone>(items: &mut Vec<T>) {
    if items.is_empty() {
        if items.capacity() > 0 {
            *items = Vec::new();
        }
        return;
    }
    *items = items.clone();
}

fn rehome_cloned_option<T: Clone>(slot: &mut Option<T>) {
    if let Some(inner) = slot.as_mut() {
        *inner = inner.clone();
    }
}

fn rehome_path_qualifications(
    items: &mut Vec<crate::StructuralPathQualification>,
    rehomer: &mut PathArcRehomer,
) {
    trim_vec(items);
    for item in items.iter_mut() {
        rehomer.rehome(&mut item.path);
    }
}

fn rehome_claim_bindings(
    items: &mut Vec<crate::StructuralResultClaimBinding>,
    rehomer: &mut PathArcRehomer,
) {
    trim_vec(items);
    for item in items.iter_mut() {
        rehomer.rehome(&mut item.path);
    }
}

fn trim_structural_argument(argument: &mut crate::StructuralArgument) {
    trim_vec(&mut argument.path);
}

fn trim_structural_arguments(arguments: &mut Vec<crate::StructuralArgument>) {
    trim_vec(arguments);
    for argument in arguments.iter_mut() {
        trim_structural_argument(argument);
    }
}

fn trim_claim_transfers(transfers: &mut Vec<crate::ClaimTransfer>) {
    trim_vec(transfers);
    for transfer in transfers.iter_mut() {
        trim_vec(&mut transfer.path);
    }
}

fn trim_crash_routes(routes: &mut Vec<crate::CrashRouteBucket>) {
    trim_vec(routes);
    for route in routes.iter_mut() {
        trim_vec(&mut route.alternatives);
    }
}

fn trim_cleanup_actions(actions: &mut Vec<crate::TerminalAffineCleanupAction>) {
    trim_vec(actions);
    for action in actions.iter_mut() {
        match action {
            crate::TerminalAffineCleanupAction::DiscardRoot(_)
            | crate::TerminalAffineCleanupAction::RetireHome(_) => {}
            crate::TerminalAffineCleanupAction::DiscardResidual(discard) => {
                trim_vec(&mut discard.path);
            }
            crate::TerminalAffineCleanupAction::InvokeOwned(cleanup) => {
                trim_structural_argument(&mut cleanup.subject);
                trim_claim_transfers(&mut cleanup.claim_transfers);
                trim_vec(&mut cleanup.requirement_obligations);
            }
        }
    }
}

fn trim_successor_edge(edge: &mut crate::SuccessorEdge) {
    trim_vec(&mut edge.arguments);
    trim_vec(&mut edge.erased_arguments);
    trim_vec(&mut edge.erased_proof_arguments);
    trim_structural_arguments(&mut edge.structural_arguments);
    trim_cleanup_actions(&mut edge.cleanup_actions);
}

fn trim_operation(operation: &mut crate::Operation, rehomer: &mut PathArcRehomer) {
    if matches!(operation.result, crate::OperationResult::Structural(_)) {
        let taken = std::mem::replace(&mut operation.result, crate::OperationResult::Unit);
        if let crate::OperationResult::Structural(arc) = taken {
            let rehomed = match Arc::try_unwrap(arc) {
                Ok(mut structural) => {
                    trim_vec(&mut structural.qualifications);
                    rehome_path_qualifications(&mut structural.projected_qualifications, rehomer);
                    rehome_path_qualifications(
                        &mut structural.additional_input_qualifications,
                        rehomer,
                    );
                    trim_vec(&mut structural.qualification_establishments);
                    rehome_claim_bindings(&mut structural.claims, rehomer);
                    Arc::new(structural)
                }
                Err(shared) => shared,
            };
            operation.result = crate::OperationResult::Structural(rehomed);
        }
    }
    match &mut operation.kind {
        crate::OperationKind::CallStructuralWithScalarArguments {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            selected_evidence,
            ..
        } => {
            trim_vec(arguments);
            trim_vec(erased_arguments);
            trim_vec(erased_proof_arguments);
            trim_structural_arguments(structural_arguments);
            trim_claim_transfers(claim_transfers);
            trim_vec(requirement_obligations);
            trim_crash_routes(crash_continuations);
            trim_vec(selected_evidence);
        }
        crate::OperationKind::CallStructural {
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            selected_evidence,
            ..
        } => {
            trim_structural_arguments(structural_arguments);
            trim_claim_transfers(claim_transfers);
            trim_vec(requirement_obligations);
            trim_crash_routes(crash_continuations);
            trim_vec(selected_evidence);
        }
        crate::OperationKind::CallUnit {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        }
        | crate::OperationKind::CallStructuralScalar {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        }
        | crate::OperationKind::CallMachine {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        } => {
            trim_vec(arguments);
            trim_vec(erased_arguments);
            trim_vec(erased_proof_arguments);
            trim_structural_arguments(structural_arguments);
            trim_claim_transfers(claim_transfers);
            trim_vec(requirement_obligations);
            trim_crash_routes(crash_continuations);
        }
        crate::OperationKind::Call {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            requirement_obligations,
            crash_continuations,
            ..
        } => {
            trim_vec(arguments);
            trim_vec(erased_arguments);
            trim_vec(erased_proof_arguments);
            trim_vec(requirement_obligations);
            trim_crash_routes(crash_continuations);
        }
        crate::OperationKind::BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            requirement_obligations,
            ..
        } => {
            trim_vec(arguments);
            trim_structural_arguments(structural_arguments);
            trim_vec(completion_receipts);
            for receipt in completion_receipts.iter_mut() {
                trim_vec(&mut receipt.path);
            }
            trim_vec(requirement_obligations);
        }
        crate::OperationKind::EstablishRecord { fields }
        | crate::OperationKind::EstablishStructuralCase { fields, .. } => {
            trim_vec(fields);
        }
        crate::OperationKind::EstablishScalarCase { fields, .. } => {
            trim_vec(fields);
        }
        crate::OperationKind::EstablishByteSequenceLiteral {
            bytes,
            qualifications,
            ..
        } => {
            trim_vec(bytes);
            trim_vec(qualifications);
        }
        crate::OperationKind::EstablishScalarArray { elements } => {
            trim_vec(elements);
        }
        crate::OperationKind::EstablishStructuralArray { elements } => {
            trim_structural_arguments(elements);
        }
        crate::OperationKind::StoreStructuralField { path, value, .. } => {
            trim_vec(path);
            trim_structural_argument(value);
        }
        crate::OperationKind::PrimitiveScalarRead { path, .. }
        | crate::OperationKind::StructuralByteSequenceFieldLength { path, .. }
        | crate::OperationKind::StructuralByteSequenceFieldByteStore { path, .. }
        | crate::OperationKind::WriteOnlyPrimitiveStore { path, .. }
        | crate::OperationKind::StructuralByteSequenceFieldStore { path, .. }
        | crate::OperationKind::StructuralByteViewFieldStore { path, .. }
        | crate::OperationKind::StructuralByteSequenceFieldRead { path, .. }
        | crate::OperationKind::StructuralScalarFieldStore { path, .. }
        | crate::OperationKind::MoveStructuralField { path, .. }
        | crate::OperationKind::StructuralLeafCopy { path, .. }
        | crate::OperationKind::ReleaseReference { path, .. }
        | crate::OperationKind::StructuralCaseMembership { path, .. }
        | crate::OperationKind::AtomicAccess { path, .. } => {
            trim_vec(path);
        }
        crate::OperationKind::BooleanStructuralField { path, .. }
        | crate::OperationKind::ScalarStructuralField { path, .. }
        | crate::OperationKind::StructuralCaseLeafCopy { path, .. } => {
            trim_vec(path);
        }
        crate::OperationKind::EstablishReference { source, .. }
        | crate::OperationKind::EstablishAccessReference { source, .. }
        | crate::OperationKind::MoveStructuralValue { source }
        | crate::OperationKind::UpgradeMutability { source }
        | crate::OperationKind::StorageAddress { source }
        | crate::OperationKind::StorageAlignment { source }
        | crate::OperationKind::FixedArrayLength { source }
        | crate::OperationKind::ByteSequenceLength { source }
        | crate::OperationKind::ByteSequenceRead { source, .. }
        | crate::OperationKind::ByteSequenceSubslice { source, .. }
        | crate::OperationKind::EstablishElementView { source, .. }
        | crate::OperationKind::EstablishMutableElementView { source, .. }
        | crate::OperationKind::ElementViewLength { source }
        | crate::OperationKind::ElementViewSubslice { source, .. }
        | crate::OperationKind::ElementViewFixedArray { source, .. } => {
            trim_structural_argument(source);
        }
        crate::OperationKind::ElementViewRead { source, path, .. } => {
            trim_structural_argument(source);
            trim_vec(path);
        }
        crate::OperationKind::ElementViewWrite {
            destination, path, ..
        } => {
            trim_structural_argument(destination);
            trim_vec(path);
        }
        crate::OperationKind::ByteSequenceWrite { destination, .. } => {
            trim_structural_argument(destination);
        }
        crate::OperationKind::DecomposeStructuralValue { subject } => {
            trim_structural_argument(subject);
        }
        crate::OperationKind::TransformContent {
            source,
            parents,
            derivations,
        } => {
            trim_structural_argument(source);
            trim_structural_arguments(parents);
            trim_vec(derivations);
        }
        crate::OperationKind::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            ..
        } => {
            trim_structural_argument(gdt);
            trim_structural_argument(task_state);
            trim_structural_argument(scratch);
        }
        crate::OperationKind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
            trim_structural_argument(gdt);
            trim_structural_argument(scratch);
        }
        crate::OperationKind::PackedIntegerUnary { source, .. }
        | crate::OperationKind::PackedFloatUnary { source, .. }
        | crate::OperationKind::GlobalDescriptorTable { source, .. }
        | crate::OperationKind::FxState { source, .. }
        | crate::OperationKind::ReleaseActivationClaim { source, .. }
        | crate::OperationKind::SplitActivationClaim { source, .. } => {
            trim_structural_argument(source);
        }
        crate::OperationKind::PackedIntegerBinary { left, right, .. }
        | crate::OperationKind::PackedFloatBinary { left, right, .. } => {
            trim_structural_argument(left);
            trim_structural_argument(right);
        }
        crate::OperationKind::PackedIntegerTernary { a, b, c, .. }
        | crate::OperationKind::PackedFloatTernary { a, b, c, .. } => {
            trim_structural_argument(a);
            trim_structural_argument(b);
            trim_structural_argument(c);
        }
        crate::OperationKind::MergeActivationClaim { lower, upper, .. } => {
            trim_structural_argument(lower);
            trim_structural_argument(upper);
        }
        crate::OperationKind::CpuSupports { .. }
        | crate::OperationKind::ReadTaskRegister { .. }
        | crate::OperationKind::ReadSegmentSelector { .. }
        | crate::OperationKind::ReadScalarApplication { .. }
        | crate::OperationKind::EstablishNativeCodeLayout { .. }
        | crate::OperationKind::MachineAddress { .. }
        | crate::OperationKind::BorrowAt { .. }
        | crate::OperationKind::EstablishActivationClaim { .. }
        | crate::OperationKind::EstablishZeroedStructural {}
        | crate::OperationKind::EstablishStructuralLocal {}
        | crate::OperationKind::EstablishPrimitiveLocal { .. }
        | crate::OperationKind::EstablishTrivialAffineLocal { .. }
        | crate::OperationKind::ByteSequenceStore { .. }
        | crate::OperationKind::EstablishByteSequenceConcatenation { .. }
        | crate::OperationKind::ByteSequencePredicate { .. }
        | crate::OperationKind::ByteSequenceEqual { .. }
        | crate::OperationKind::SelectMachine { .. }
        | crate::OperationKind::PortWrite { .. }
        | crate::OperationKind::RegisterAccess { .. }
        | crate::OperationKind::IntegerConstant { .. }
        | crate::OperationKind::BooleanConstant { .. }
        | crate::OperationKind::IeeeFloatConstant { .. }
        | crate::OperationKind::FloatResultPolicy { .. }
        | crate::OperationKind::IeeeFloatCompare { .. }
        | crate::OperationKind::ScalarRepresentationView { .. }
        | crate::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | crate::OperationKind::BooleanNot { .. }
        | crate::OperationKind::BooleanEqual { .. }
        | crate::OperationKind::IntegerEqual { .. }
        | crate::OperationKind::IntegerLessThan { .. }
        | crate::OperationKind::IntegerLessOrEqual { .. }
        | crate::OperationKind::IntegerBitwiseNot { .. }
        | crate::OperationKind::IntegerBitOp { .. }
        | crate::OperationKind::IntegerWiden { .. }
        | crate::OperationKind::IntegerExactCast { .. }
        | crate::OperationKind::IntegerBitwiseAnd { .. }
        | crate::OperationKind::IntegerBitwiseOr { .. }
        | crate::OperationKind::IntegerBitwiseXor { .. }
        | crate::OperationKind::WrappingIntegerShiftLeft { .. }
        | crate::OperationKind::WrappingIntegerShiftRight { .. }
        | crate::OperationKind::ExactIntegerShiftLeft { .. }
        | crate::OperationKind::ExactIntegerShiftRight { .. }
        | crate::OperationKind::ExactIntegerAdd { .. }
        | crate::OperationKind::ExactIntegerSubtract { .. }
        | crate::OperationKind::ExactIntegerMultiply { .. }
        | crate::OperationKind::ExactIntegerDivide { .. }
        | crate::OperationKind::ExactIntegerRemainder { .. }
        | crate::OperationKind::WrappingIntegerDivide { .. }
        | crate::OperationKind::WrappingIntegerRemainder { .. }
        | crate::OperationKind::SaturatingIntegerDivide { .. }
        | crate::OperationKind::SaturatingIntegerRemainder { .. }
        | crate::OperationKind::WrappingIntegerAdd { .. }
        | crate::OperationKind::SaturatingIntegerAdd { .. }
        | crate::OperationKind::WrappingIntegerSubtract { .. }
        | crate::OperationKind::SaturatingIntegerSubtract { .. }
        | crate::OperationKind::WrappingIntegerMultiply { .. }
        | crate::OperationKind::SaturatingIntegerMultiply { .. }
        | crate::OperationKind::TrappingInteger { .. }
        | crate::OperationKind::AtomicFence { .. } => {}
    }
}

fn trim_terminator(terminator: &mut crate::Terminator, rehomer: &mut PathArcRehomer) {
    match terminator {
        crate::Terminator::EliminateEmpty { path, .. } => {
            trim_vec(path);
        }
        crate::Terminator::InvokeNoNormal {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        } => {
            trim_vec(arguments);
            trim_vec(erased_arguments);
            trim_vec(erased_proof_arguments);
            trim_structural_arguments(structural_arguments);
            trim_claim_transfers(claim_transfers);
            trim_vec(requirement_obligations);
            trim_crash_routes(crash_continuations);
        }
        crate::Terminator::ExternalCompletion {
            arguments,
            structural_arguments,
            requirement_obligations,
            frontier_lower_bound,
            ..
        } => {
            trim_vec(arguments);
            trim_structural_arguments(structural_arguments);
            trim_vec(requirement_obligations);
            trim_vec(frontier_lower_bound);
        }
        crate::Terminator::Jump {
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            cleanup_actions,
            ..
        } => {
            trim_vec(arguments);
            trim_vec(erased_arguments);
            trim_vec(erased_proof_arguments);
            trim_structural_arguments(structural_arguments);
            trim_cleanup_actions(cleanup_actions);
        }
        crate::Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            trim_successor_edge(when_true);
            trim_successor_edge(when_false);
        }
        crate::Terminator::StructuralCase { path, cases, .. } => {
            trim_vec(path);
            trim_vec(cases);
            for case in cases.iter_mut() {
                trim_vec(&mut case.payload_fields);
                trim_structural_arguments(&mut case.structural_arguments);
                trim_cleanup_actions(&mut case.cleanup_actions);
            }
        }
        crate::Terminator::Return {
            cleanup_actions, ..
        }
        | crate::Terminator::ReturnUnit {
            cleanup_actions, ..
        } => {
            trim_cleanup_actions(cleanup_actions);
        }
        crate::Terminator::ReturnStructural {
            returned_claims,
            cleanup_actions,
            ..
        } => {
            rehome_claim_bindings(returned_claims, rehomer);
            trim_cleanup_actions(cleanup_actions);
        }
        crate::Terminator::Crash {
            site_guard,
            frontier_lower_bound,
            ..
        } => {
            trim_vec(site_guard);
            trim_vec(frontier_lower_bound);
        }
        crate::Terminator::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            trim_vec(operands);
            if let Some(registers) = restored_registers {
                trim_structural_argument(registers);
            }
        }
    }
}

fn trim_structural_parameter(
    parameter: &mut crate::StructuralParameterDeclaration,
    rehomer: &mut PathArcRehomer,
) {
    trim_vec(&mut parameter.qualifications);
    rehome_path_qualifications(&mut parameter.projected_qualifications, rehomer);
    rehome_path_qualifications(&mut parameter.additional_input_qualifications, rehomer);
}

fn trim_contract(contract: &mut crate::MachineContract, rehomer: &mut PathArcRehomer) {
    if let Some(declaration) = &mut contract.declaration {
        trim_vec(&mut declaration.parameter_types);
    }
    trim_vec(&mut contract.parameters);
    trim_vec(&mut contract.parameter_order);
    trim_vec(&mut contract.structural_parameters);
    for parameter in &mut contract.structural_parameters {
        trim_structural_parameter(parameter, rehomer);
    }
    if let crate::TerminalMachineResult::Structural(result) = &mut contract.result {
        trim_vec(&mut result.qualifications);
        rehome_path_qualifications(&mut result.projected_qualifications, rehomer);
        rehome_cloned_vec(&mut result.reference_sources);
    }
    if let Some(lifetimes) = &mut contract.result_lifetimes {
        trim_vec(lifetimes);
    }
    trim_vec(&mut contract.entry_claims);
    for claim in &mut contract.entry_claims {
        trim_vec(&mut claim.path);
    }
    if let Some(reach) = &mut contract.declared_service_reach {
        trim_vec(reach);
    }
    if let Some(entries) = &mut contract.declared_synchronous_entries {
        trim_vec(entries);
    }
    if let Some(routes) = &mut contract.declared_crash_routes {
        trim_crash_routes(routes);
    }
    trim_vec(&mut contract.published_service_ceiling);
    trim_vec(&mut contract.published_synchronous_entries);
    if let Some(writes) = &mut contract.published_writes {
        trim_vec(writes);
        for (_, fields) in writes.iter_mut() {
            trim_vec(fields);
        }
    }
    rehome_cloned_option(&mut contract.closed_reach_application);
    rehome_cloned_vec(&mut contract.content_entry_claims);
    trim_crash_routes(&mut contract.crash_routes);
    trim_vec(&mut contract.erased_scalar_formals);
    trim_vec(&mut contract.erased_proof_formals);
    rehome_cloned_vec(&mut contract.membership_requires);
    rehome_cloned_vec(&mut contract.membership_ensures);
    rehome_cloned_vec(&mut contract.termination_premises);
    rehome_cloned_vec(&mut contract.requires);
    rehome_cloned_vec(&mut contract.source_checked_requires);
    rehome_cloned_vec(&mut contract.ensures);
    rehome_cloned_vec(&mut contract.outcome_specific_ensures);
}

fn compact_machine_inner_vecs(machine: &mut crate::TerminalMachine, rehomer: &mut PathArcRehomer) {
    trim_contract(&mut machine.contract, rehomer);
    if let Some(blocks) = machine.blocks.building_mut() {
        for block in blocks {
            trim_vec(&mut block.erased_scalar_formals);
            trim_vec(&mut block.erased_proof_formals);
            if let Some(parameters) = block.structural_parameters.building_mut() {
                for parameter in parameters {
                    trim_structural_parameter(parameter, rehomer);
                }
            }
            if let Some(operations) = block.operations.building_mut() {
                for operation in operations {
                    trim_operation(operation, rehomer);
                }
            }
            trim_terminator(&mut block.terminator, rehomer);
        }
    }
    if let Some(claims) = machine.block_entry_claims.building_mut() {
        for claim in claims {
            trim_vec(&mut claim.path);
        }
    }
    if let Some(completions) = machine.loan_completions.building_mut() {
        for completion in completions {
            trim_vec(&mut completion.path);
            rehome_claim_bindings(&mut completion.claims, rehomer);
        }
    }
    rehome_cloned_option(&mut machine.ranked_scc);
    if let Some(reshuffles) = machine.content_identity_reshuffles.building_mut() {
        for reshuffle in reshuffles {
            *reshuffle = reshuffle.clone();
        }
    }
    if let Some(compositions) = machine.content_partition_compositions.building_mut() {
        for composition in compositions {
            *composition = composition.clone();
        }
    }
}

impl TerminalModule {
    /// Trims excess vector capacity inside every machine's contracts, blocks,
    /// operations, and terminators in place without sealing slabs yet.
    pub fn compact_machine_vecs(&mut self) {
        for machine in &mut self.machines {
            if let Some(blocks) = machine.blocks.building_mut() {
                for block in blocks {
                    trim_vec_mode(&mut block.erased_scalar_formals, false);
                    trim_vec_mode(&mut block.erased_proof_formals, false);
                }
            }
        }
        trim_vec_mode(&mut self.machines, false);
    }

    /// Pack one contiguous slice of machines into dedicated wave slabs so
    /// worker-allocated vectors are consolidated immediately and can be
    /// released per wave during Format 330 streaming publication.
    pub fn pack_machines_slice(machines: &mut [crate::TerminalMachine]) {
        if machines.is_empty() {
            return;
        }
        let mut rehomer = PathArcRehomer::enabled();
        for machine in machines.iter_mut() {
            compact_machine_inner_vecs(machine, &mut rehomer);
        }
        ModuleSlab::pack(
            machines
                .iter_mut()
                .flat_map(|machine| &mut machine.blocks)
                .map(|block: &mut Block| &mut block.operations),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .flat_map(|machine| &mut machine.blocks)
                .map(|block| &mut block.parameters),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .flat_map(|machine| &mut machine.blocks)
                .map(|block| &mut block.structural_parameters),
        );
        ModuleSlab::pack(machines.iter_mut().map(|machine| &mut machine.blocks));
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.structural_places),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.call_formations),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.block_entry_claims),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.loan_completions),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.content_identity_reshuffles),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.content_partition_compositions),
        );
    }

    /// Freeze block children before moving the blocks themselves, partitioned
    /// into independent wave-sized slabs so Stage 07 streaming drops each wave
    /// immediately as its Format 330 bytes are emitted.
    /// Re-homes module-level declaration tables onto fresh coordinator pages so
    /// Stage 05a/05b worker and scratch allocator pages can be purged back to the OS.
    pub fn rehome_declarations(&mut self) {
        self.access = self.access.clone();
        self.execution = self.execution.clone();
        self.proofs = self.proofs.clone();
        self.interfaces = self.interfaces.clone();
        self.layouts = self.layouts.clone();
        self.types = self.types.clone();
        rehome_cloned_vec(&mut self.scalars.float_meaning_projections);
        rehome_cloned_vec(&mut self.scalars.float_meaning_equalities);
        rehome_cloned_vec(&mut self.scalars.scalar_predicate_definitions);
        self.scalars.folded_constants = self.scalars.folded_constants.clone();
    }

    /// Re-homes Stage 05a immutable ranking witnesses and module declarations onto
    /// coordinator pages before Stage 05b begins so Stage 04/05a scratch pages can
    /// be returned to the OS ahead of storage analysis.
    pub fn rehome_stage05a_immutable(&mut self) {
        for machine in &mut self.machines {
            rehome_cloned_option(&mut machine.ranked_scc);
        }
        self.rehome_declarations();
    }

    pub fn pack_machine_columns_in_waves(&mut self, wave_size: usize) {
        let chunk = wave_size.max(1);
        for wave in self.machines.chunks_mut(chunk) {
            Self::pack_machines_slice(wave);
        }
        trim_vec(&mut self.machines);
        self.rehome_declarations();
    }

    /// Re-packs only wave slices containing at least one detached `Building`
    /// range (such as waves touched by Stage 06 `apply_closure`) so untouched
    /// sealed waves stay zero-cost while mutated waves release old pinned slabs.
    pub fn pack_mutated_machine_waves(&mut self, wave_size: usize) {
        let chunk = wave_size.max(1);
        for wave in self.machines.chunks_mut(chunk) {
            let needs_repack = wave.iter().any(|machine| {
                machine.blocks.is_building_non_empty()
                    || machine.structural_places.is_building_non_empty()
                    || machine.call_formations.is_building_non_empty()
                    || machine.block_entry_claims.is_building_non_empty()
                    || machine.loan_completions.is_building_non_empty()
                    || machine.content_identity_reshuffles.is_building_non_empty()
                    || machine
                        .content_partition_compositions
                        .is_building_non_empty()
                    || machine.blocks.iter().any(|block| {
                        block.operations.is_building_non_empty()
                            || block.parameters.is_building_non_empty()
                            || block.structural_parameters.is_building_non_empty()
                    })
            });
            if needs_repack {
                Self::pack_machines_slice(wave);
            }
        }
    }

    /// Freeze block children before moving the blocks themselves. Machine,
    /// block and operation IDs remain local to their original owner.
    pub fn pack_machine_columns(&mut self) {
        self.pack_machine_columns_in_waves(256);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sharing_and_edits_preserve_empty_and_adjacent_ranges() {
        let mut ranges = [vec![10, 11].into(), SlabRange::default(), vec![12].into()];
        ModuleSlab::pack(ranges.iter_mut());
        let [left, empty, right] = &ranges;
        assert!(empty.is_empty());
        assert_eq!(left.as_ptr().wrapping_add(left.len()), right.as_ptr());
        let snapshot = ranges.clone();
        ranges[0][0] = 100;
        ranges[1].push(90);
        ranges[2].push(13);
        assert_eq!(snapshot[0].as_slice(), &[10, 11]);
        assert!(snapshot[1].is_empty());
        assert_eq!(snapshot[2].as_slice(), &[12]);
        assert_eq!(ranges[2].as_slice(), &[12, 13]);
    }
}
