// Whole-module constant-codec specialization for `LoadEncodedScalar` and
// `StoreEncodedScalar`: we prove immutable local descriptor slots and uniform
// interprocedural parameter codecs via a bounded fail-closed fixpoint so
// constant-width/endian codecs lower directly to native scalar loads/stores
// and byte-swaps.

use super::*;
use register_model::RegisterViewId;
use selected_instructions::scratch::StampMap;
use semantic_vocabulary::MachineId;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ConstLattice {
    Bottom,
    Const(u64),
    Top,
}

impl ConstLattice {
    #[inline]
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bottom, other) | (other, Self::Bottom) => other,
            (Self::Const(left), Self::Const(right)) if left == right => Self::Const(left),
            _ => Self::Top,
        }
    }

    #[inline]
    fn as_const(self) -> Option<u64> {
        match self {
            Self::Const(value) => Some(value),
            Self::Bottom | Self::Top => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PtrOriginKind {
    Local {
        slot: LocalStorageSlotId,
        offset: u32,
    },
    EntryView {
        view: RegisterViewId,
        offset: u32,
    },
    Incoming {
        parameter_index: u32,
        offset: u32,
    },
    /// Pointer loaded from `Incoming { parameter_index }` at offset 0 (stack-passed descriptor pointer).
    IncomingDeref {
        parameter_index: u32,
        offset: u32,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum QwordSource {
    Const(u64),
    EntryDirect(RegisterViewId),
    EntryDeref8(RegisterViewId),
    IncomingDirect8(u32),
    IncomingDeref8(u32),
    LocalSlot(LocalStorageSlotId, u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum QwordLattice {
    Bottom,
    Known(QwordSource),
    Top,
}

impl QwordLattice {
    #[inline]
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bottom, other) | (other, Self::Bottom) => other,
            (Self::Known(left), Self::Known(right)) if left == right => Self::Known(left),
            _ => Self::Top,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum ParamPtrNode {
    EntryView(RegisterViewId),
    IncomingDirect(u32),
    IncomingDeref(u32),
}

struct DirectCallInfo {
    callee_idx: usize,
    reg_args: Vec<(RegisterViewId, VirtualRegisterId)>,
    invocation_sites: Vec<semantic_vocabulary::InvocationSite>,
}

#[derive(Default)]
struct FuncAnalysis {
    const_gpr: VregMap<u64>,
    ptr_origin: VregMap<PtrOriginKind>,
    /// For SSA vregs loaded via `Load64`, records the symbolic source of the qword.
    vreg_qword: VregMap<QwordSource>,
    /// Uniform qword value written to `(LocalStorageSlotId, offset)` across the function,
    /// before checking whether callees could overwrite it.
    local_qwords: FlatMap<(LocalStorageSlotId, u32), QwordLattice>,
    /// Local slots passed by pointer (at offset 0) to direct callees `(callee_idx, callee_node)`.
    local_passed_to_call: FlatMap<LocalStorageSlotId, Vec<(usize, ParamPtrNode)>>,
    /// Local slots whose address escaped to an unknown/non-direct consumer or was stored to memory.
    local_escaped_mutably: FlatSet<LocalStorageSlotId>,
    /// Outgoing argument slot qwords written before calls: `(invocation_site, argument_index, byte_offset)`.
    outgoing_qwords: FlatMap<(semantic_vocabulary::InvocationSite, u32, u32), QwordLattice>,
    /// Outgoing argument slot pointers written at offset 0: `(invocation_site, argument_index)`.
    outgoing_ptrs: FlatMap<(semantic_vocabulary::InvocationSite, u32), Option<PtrOriginKind>>,
    /// Parameter pointer origins written at an offset overlapping `[8, 16)` or escaped to an unknown consumer.
    param_mutated_at_8: FlatSet<ParamPtrNode>,
    /// Direct calls where a parameter pointer (at offset 0) is forwarded to `(callee_idx, callee_node)`.
    param_forwarded: FlatMap<ParamPtrNode, Vec<(usize, ParamPtrNode)>>,
    /// All direct internal calls in this function.
    direct_calls: Vec<DirectCallInfo>,
    /// Internal callees reached by call forms not modeled in `direct_calls`
    /// (e.g. `CallAggregate` or `TailCall` / `InvokeNoNormal` terminators),
    /// which must be treated as externally callable so their parameter lattices
    /// never specialize to a partial subset of callers.
    untracked_direct_callees: Vec<usize>,
    has_encoded_scalar: bool,
}

#[path = "encoded_scalar_specialization/analysis.rs"]
mod analysis;
#[path = "encoded_scalar_specialization/interprocedural.rs"]
mod interprocedural;
#[path = "encoded_scalar_specialization/specialize.rs"]
mod specialize;
#[cfg(test)]
#[path = "encoded_scalar_specialization/tests.rs"]
mod view_mutation_worklist_tests;

#[cfg(test)]
use analysis::{analyze_function, record_local_store_into, store_overlaps_entry_view_offset_8};
#[cfg(test)]
use interprocedural::{
    propagate_interprocedural_const_lattices, propagate_param_mutated_worklist, resolve_ptr_deref8,
    resolve_qword,
};
#[cfg(test)]
pub(super) use specialize::specialize_encoded_scalar_codecs;
pub(crate) use specialize::{
    EncodedScalarAnalyzeScratch, EncodedScalarObservation, EncodedScalarPlan,
    observe_encoded_scalar_function, solve_encoded_scalar_plan,
};

#[derive(Default)]
struct AnalyzeScratch {
    def_count: StampMap<u32>,
    prop_edges: Vec<(VirtualRegisterId, VirtualRegisterId, Option<u32>)>,
    load64_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)>,
    outgoing_addr_taken: FlatSet<(semantic_vocabulary::InvocationSite, u32)>,
}

const MAX_INTERPROCEDURAL_WORKLIST_POPS: u8 = 8;

const LATTICE_BUCKET_EMPTY: u32 = u32::MAX;

/// Lazy flat intrusive `u32` bucket chain indexed by function ordinal,
/// backing both `FunctionSetBuckets<K>` (`V = usize`, storing the owning
/// function ordinal) and `FunctionLatticeBuckets<K>` (`V = ConstLattice`)
/// with at most two contiguous allocations (and zero allocations when empty).
struct FunctionBuckets<K, V> {
    function_count: usize,
    heads: Vec<u32>,
    nodes: Vec<(V, K, u32)>,
}

type FunctionSetBuckets<K> = FunctionBuckets<K, usize>;
type FunctionLatticeBuckets<K> = FunctionBuckets<K, ConstLattice>;

impl<K, V> FunctionBuckets<K, V> {
    fn new(function_count: usize) -> Self {
        Self {
            function_count,
            heads: Vec::new(),
            nodes: Vec::new(),
        }
    }
}

impl<K: Copy + Eq> FunctionSetBuckets<K> {
    #[inline]
    fn contains(&self, function_index: usize, key: K) -> bool {
        let Some(&head) = self.heads.get(function_index) else {
            return false;
        };
        let mut cursor = head;
        while cursor != LATTICE_BUCKET_EMPTY {
            let (_, node_key, next) = self.nodes[cursor as usize];
            if node_key == key {
                return true;
            }
            cursor = next;
        }
        false
    }

    fn insert(&mut self, function_index: usize, key: K) -> bool {
        if function_index >= self.function_count {
            return false;
        }
        if self.heads.is_empty() {
            self.heads.resize(self.function_count, LATTICE_BUCKET_EMPTY);
        }
        let mut cursor = self.heads[function_index];
        while cursor != LATTICE_BUCKET_EMPTY {
            let (_, node_key, next) = self.nodes[cursor as usize];
            if node_key == key {
                return false;
            }
            cursor = next;
        }
        let node_id = u32::try_from(self.nodes.len()).expect("function set bucket fits in u32");
        assert!(
            node_id != LATTICE_BUCKET_EMPTY,
            "function set bucket sentinel overflow"
        );
        let prev_head = self.heads[function_index];
        self.nodes.push((function_index, key, prev_head));
        self.heads[function_index] = node_id;
        true
    }
}

impl<K: Copy + Eq> FunctionLatticeBuckets<K> {
    #[inline]
    fn get(&self, function_index: usize, key: K) -> ConstLattice {
        let Some(&head) = self.heads.get(function_index) else {
            return ConstLattice::Bottom;
        };
        let mut cursor = head;
        while cursor != LATTICE_BUCKET_EMPTY {
            let (node_value, node_key, next) = self.nodes[cursor as usize];
            if node_key == key {
                return node_value;
            }
            cursor = next;
        }
        ConstLattice::Bottom
    }

    /// Joins `incoming` into `(func_idx, key)` and returns `true` iff the
    /// stored lattice value changed.
    fn join(&mut self, function_index: usize, key: K, incoming: ConstLattice) -> bool {
        if incoming == ConstLattice::Bottom || function_index >= self.function_count {
            return false;
        }
        if self.heads.is_empty() {
            self.heads.resize(self.function_count, LATTICE_BUCKET_EMPTY);
        }
        let mut cursor = self.heads[function_index];
        while cursor != LATTICE_BUCKET_EMPTY {
            let (node_value, node_key, next) = self.nodes[cursor as usize];
            if node_key == key {
                let next_val = node_value.join(incoming);
                if next_val != node_value {
                    self.nodes[cursor as usize].0 = next_val;
                    return true;
                }
                return false;
            }
            cursor = next;
        }
        let node_id =
            u32::try_from(self.nodes.len()).expect("codec lattice bucket count fits in u32");
        assert!(
            node_id != LATTICE_BUCKET_EMPTY,
            "codec lattice bucket sentinel overflow"
        );
        let prev_head = self.heads[function_index];
        self.nodes.push((incoming, key, prev_head));
        self.heads[function_index] = node_id;
        true
    }

    fn poison_all(&mut self) {
        for (node_value, _, _) in &mut self.nodes {
            *node_value = ConstLattice::Top;
        }
    }
}

struct InterproceduralCodecLattices {
    param_direct: FunctionLatticeBuckets<RegisterViewId>,
    param_deref8: FunctionLatticeBuckets<RegisterViewId>,
    incoming_direct8: FunctionLatticeBuckets<u32>,
    incoming_deref8: FunctionLatticeBuckets<u32>,
    failed_closed: bool,
}

impl InterproceduralCodecLattices {
    fn new(function_count: usize, allocate_tables: bool) -> Self {
        let count = if allocate_tables { function_count } else { 0 };
        Self {
            param_direct: FunctionLatticeBuckets::new(count),
            param_deref8: FunctionLatticeBuckets::new(count),
            incoming_direct8: FunctionLatticeBuckets::new(count),
            incoming_deref8: FunctionLatticeBuckets::new(count),
            failed_closed: false,
        }
    }

    fn poison_all(&mut self) {
        self.failed_closed = true;
        self.param_direct.poison_all();
        self.param_deref8.poison_all();
        self.incoming_direct8.poison_all();
        self.incoming_deref8.poison_all();
    }
}
