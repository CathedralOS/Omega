// Iterative DFS call-graph stack composition, hosted-obligation propagation, and `StackDemand` construction.

use function_identity::MachineFunctionIdentity;
use semantic_vocabulary::MachineId;
use target::NativeTarget;
use target_vocabulary::CallSiteOwner;
use terminal_psi::TerminalPsiIdentity;

use super::{ForeignStackExtent, LocalStackExtent, PhysicalStackFunction, PhysicalStackProgram};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StackDemandError {
    DifferentEntry {
        measured: MachineId,
        requested: MachineId,
    },
    EntryFunctionMissing(MachineId),
    UnknownInternalCallTarget {
        caller: MachineId,
        target: MachineId,
    },
    TerminalStackCycle(MachineId),
    ConflictingTerminalStackEvidence(MachineId),
    UnaccountedTerminalStack(MachineId),
    TerminalStackCompositionOverflow {
        caller: MachineId,
        owner: CallSiteOwner,
    },
    InvalidPrivateFunctionIdentity,
}

type Error = StackDemandError;

#[derive(Clone, Copy)]
enum VisitState {
    Unvisited,
    Active,
    Done {
        peak: u64,
        peak_callee: Option<usize>,
    },
}

struct DfsFrame {
    index: usize,               // Index into `FunctionOrder`, not `MachineId`.
    next_call: usize, // Cursor into `function.calls` so we resume after returning from a callee.
    peak: u64,        // Best known stack ceiling in bytes for this function so far.
    peak_callee: Option<usize>, // Internal callee that achieved `peak`; cleared when a foreign call wins.
}

struct Composition {
    states: Vec<VisitState>,
    visited_count: usize,
    reports: Vec<provider_stack_contribution::AdmittedStackContributionReportId>,
    commitments: Vec<provider_stack_contribution::SameStackContributionCommitment>,
    hosted: Vec<[u8; 32]>,
    compiler_imports: Vec<target_vocabulary::CompilerImport>,
    hosted_instruction: bool,
}

/// The compiled primary must match the retained graph even when a shared
/// test image starts at another member.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StackEntry {
    Primary(MachineId),
    Cohort {
        primary: MachineId,
        member: MachineId,
    },
}

// Avoid allocating and sorting a pointer table when the input slice is already
// ordered by `MachineId`, which is the common case from upstream lowering.
enum FunctionOrder<'a> {
    Direct(&'a [PhysicalStackFunction]),
    Sorted(Vec<&'a PhysicalStackFunction>),
}

impl<'a> FunctionOrder<'a> {
    fn from_slice(slice: &'a [PhysicalStackFunction]) -> Self {
        if slice.is_sorted_by_key(|function| function.machine) {
            return Self::Direct(slice);
        }
        let mut sorted: Vec<_> = slice.iter().collect();
        sorted.sort_unstable_by_key(|function| function.machine);
        Self::Sorted(sorted)
    }

    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::Direct(slice) => slice.len(),
            Self::Sorted(sorted) => sorted.len(),
        }
    }

    #[inline]
    fn get(&self, index: usize) -> &'a PhysicalStackFunction {
        match self {
            Self::Direct(slice) => &slice[index],
            Self::Sorted(sorted) => sorted[index],
        }
    }

    fn first_duplicate_machine(&self) -> Option<MachineId> {
        match self {
            Self::Direct(slice) => slice
                .windows(2)
                .find(|pair| pair[0].machine == pair[1].machine)
                .map(|pair| pair[0].machine),
            Self::Sorted(sorted) => sorted
                .windows(2)
                .find(|pair| pair[0].machine == pair[1].machine)
                .map(|pair| pair[0].machine),
        }
    }

    #[inline]
    fn binary_search(&self, target: MachineId) -> Result<usize, usize> {
        match self {
            Self::Direct(slice) => slice.binary_search_by_key(&target, |function| function.machine),
            Self::Sorted(sorted) => {
                sorted.binary_search_by_key(&target, |function| function.machine)
            }
        }
    }
}

pub fn derive_physical_stack_demand(
    program: &PhysicalStackProgram,
    root: StackEntry,
    private_demands: Vec<(MachineFunctionIdentity, StackDemand)>,
) -> Result<StackDemand, Error> {
    let (primary, entry) = match root {
        StackEntry::Primary(primary) => (primary, primary),
        StackEntry::Cohort { primary, member } => (primary, member),
    };
    if primary != program.entry {
        return Err(Error::DifferentEntry {
            measured: program.entry,
            requested: primary,
        });
    }
    let functions = FunctionOrder::from_slice(&program.functions);
    if let Some(duplicate) = functions.first_duplicate_machine() {
        return Err(Error::ConflictingTerminalStackEvidence(duplicate));
    }
    let root_index = functions
        .binary_search(entry)
        .map_err(|_| Error::EntryFunctionMissing(entry))?;
    let mut composition = Composition {
        states: vec![VisitState::Unvisited; functions.len()],
        visited_count: 0,
        reports: Vec::new(),
        commitments: Vec::new(),
        hosted: Vec::new(),
        compiler_imports: Vec::new(),
        hosted_instruction: false,
    };
    // Linear scan beats building a sorted index for small callback tables (<= 8 entries).
    let private_index: Option<Vec<([u8; function_identity::ENCODED_LEN], usize)>> =
        if private_demands.len() > 8 {
            let mut index: Vec<([u8; function_identity::ENCODED_LEN], usize)> = private_demands
                .iter()
                .enumerate()
                .map(|(demand_index, (identity, _))| (identity.to_bytes(), demand_index))
                .collect();
            if !index.is_sorted() {
                index.sort_unstable();
            }
            index.dedup_by_key(|(key, _)| *key);
            Some(index)
        } else {
            None
        };
    let ceiling_bytes = visit_iterative(
        root_index,
        &functions,
        &private_demands,
        private_index.as_deref(),
        &mut composition,
    )?;
    let mut peak_path = vec![functions.get(root_index).machine];
    let mut current = root_index;
    while let VisitState::Done {
        peak_callee: Some(callee),
        ..
    } = composition.states[current]
    {
        if peak_path.len() > functions.len() {
            return Err(Error::TerminalStackCycle(functions.get(callee).machine));
        }
        peak_path.push(functions.get(callee).machine);
        current = callee;
    }
    if composition
        .compiler_imports
        .iter()
        .any(|import| import.locator().target().native_target() != program.target)
    {
        return Err(Error::ConflictingTerminalStackEvidence(entry));
    }
    let mut contributing_machines = Vec::with_capacity(composition.visited_count);
    for (index, state) in composition.states.iter().enumerate() {
        if !matches!(state, VisitState::Unvisited) {
            contributing_machines.push(functions.get(index).machine);
        }
    }
    if composition.reports.len() > 1 {
        if !composition.reports.is_sorted() {
            composition.reports.sort_unstable();
        }
        composition.reports.dedup();
    }
    if composition.commitments.len() > 1 {
        if !composition.commitments.is_sorted() {
            composition.commitments.sort_unstable();
        }
        composition.commitments.dedup();
    }
    if composition.hosted.len() > 1 {
        if !composition.hosted.is_sorted() {
            composition.hosted.sort_unstable();
        }
        composition.hosted.dedup();
    }
    if composition.compiler_imports.len() > 1 {
        if !composition.compiler_imports.is_sorted() {
            composition.compiler_imports.sort_unstable();
        }
        composition.compiler_imports.dedup();
    }
    Ok(StackDemand {
        psi: program.psi,
        target: program.target,
        root,
        ceiling_bytes,
        stack_alignment: 16,
        contributing_machines,
        admitted_contribution_report_identities: composition.reports,
        admitted_contribution_commitments: composition.commitments,
        hosted_native_bindings: composition.hosted,
        compiler_imports: composition.compiler_imports,
        hosted_instruction: composition.hosted_instruction,
        peak_path,
        private_demands,
    })
}

fn lookup_private_demand<'a>(
    private_demands: &'a [(MachineFunctionIdentity, StackDemand)],
    private_index: Option<&[([u8; function_identity::ENCODED_LEN], usize)]>,
    callback: &MachineFunctionIdentity,
) -> Option<&'a StackDemand> {
    if let Some(index) = private_index {
        let key = callback.to_bytes();
        index
            .binary_search_by_key(&key, |(entry_key, _)| *entry_key)
            .ok()
            .map(|entry_position| &private_demands[index[entry_position].1].1)
    } else {
        private_demands
            .iter()
            .find(|(identity, _)| identity == callback)
            .map(|(_, demand)| demand)
    }
}

fn push_unvisited(
    index: usize,
    functions: &FunctionOrder<'_>,
    composition: &mut Composition,
    stack: &mut Vec<DfsFrame>,
) -> Result<(), Error> {
    let function = functions.get(index);
    let machine = function.machine;
    composition.states[index] = VisitState::Active;
    composition.visited_count += 1;
    let local_peak = match function.local {
        LocalStackExtent::Finite(bytes) => bytes,
        LocalStackExtent::HostedInstruction { known_bytes } => {
            composition.hosted_instruction = true;
            known_bytes
        }
        LocalStackExtent::Conflicting => {
            return Err(Error::ConflictingTerminalStackEvidence(machine));
        }
        LocalStackExtent::Unaccounted => return Err(Error::UnaccountedTerminalStack(machine)),
    };
    stack.push(DfsFrame {
        index,
        next_call: 0,
        peak: local_peak,
        peak_callee: None,
    });
    Ok(())
}

// Iterative post-order DFS avoids overflowing the compiler host stack on deep
// call chains (tested at 1,500+ frames) while memoizing diamond subgraphs in `VisitState::Done`.
fn visit_iterative(
    root: usize,
    functions: &FunctionOrder<'_>,
    private_demands: &[(MachineFunctionIdentity, StackDemand)],
    private_index: Option<&[([u8; function_identity::ENCODED_LEN], usize)]>,
    composition: &mut Composition,
) -> Result<u64, Error> {
    let mut stack = Vec::with_capacity(functions.len().min(64));
    push_unvisited(root, functions, composition, &mut stack)?;

    while let Some(frame) = stack.last_mut() {
        let index = frame.index;
        let function = functions.get(index);
        let machine = function.machine;
        if let Some(call) = function.calls.get(frame.next_call) {
            let callee = functions.binary_search(call.target).map_err(|_| {
                Error::UnknownInternalCallTarget {
                    caller: machine,
                    target: call.target,
                }
            })?;
            match composition.states[callee] {
                VisitState::Done {
                    peak: callee_peak, ..
                } => {
                    let composed = u64::from(call.caller_live_bytes)
                        .checked_add(callee_peak)
                        .ok_or(Error::TerminalStackCompositionOverflow {
                            caller: machine,
                            owner: call.owner,
                        })?;
                    if composed > frame.peak {
                        frame.peak = composed;
                        frame.peak_callee = Some(callee);
                    }
                    frame.next_call += 1;
                }
                VisitState::Active => {
                    return Err(Error::TerminalStackCycle(functions.get(callee).machine));
                }
                VisitState::Unvisited => {
                    push_unvisited(callee, functions, composition, &mut stack)?;
                }
            }
            continue;
        }

        let mut frame = stack.pop().expect("active frame");
        for call in &function.foreign_calls {
            let foreign_bytes = match &call.extent {
                ForeignStackExtent::FixedActivation { caller_bytes } => {
                    caller_bytes.ok_or(Error::UnaccountedTerminalStack(machine))?
                }
                ForeignStackExtent::Admitted(contribution) => {
                    composition.reports.push(contribution.report_identity());
                    composition.commitments.push(contribution.commitment());
                    composition
                        .hosted
                        .extend_from_slice(contribution.hosted_foreign_frames());
                    contribution.bytes()
                }
                ForeignStackExtent::NativeBinding { bytes, commitment } => {
                    composition.commitments.push(*commitment);
                    bytes.get()
                }
                ForeignStackExtent::CompilerImport(import) => {
                    composition.compiler_imports.push(*import);
                    if u64::from(call.caller_live_bytes) > frame.peak {
                        frame.peak = u64::from(call.caller_live_bytes);
                        frame.peak_callee = None;
                    }
                    continue;
                }
                ForeignStackExtent::Hosted { receipt } => {
                    composition
                        .hosted
                        .push(receipt.ok_or(Error::InvalidPrivateFunctionIdentity)?);
                    if u64::from(call.caller_live_bytes) > frame.peak {
                        frame.peak = u64::from(call.caller_live_bytes);
                        frame.peak_callee = None;
                    }
                    continue;
                }
                ForeignStackExtent::None => {
                    if u64::from(call.caller_live_bytes) > frame.peak {
                        frame.peak = u64::from(call.caller_live_bytes);
                        frame.peak_callee = None;
                    }
                    continue;
                }
            };
            let mut callback_peak = 0;
            for callback in &call.invoked_callbacks {
                let demand = lookup_private_demand(private_demands, private_index, callback)
                    .ok_or(Error::InvalidPrivateFunctionIdentity)?;
                composition
                    .reports
                    .extend_from_slice(&demand.admitted_contribution_report_identities);
                composition
                    .commitments
                    .extend_from_slice(&demand.admitted_contribution_commitments);
                composition
                    .hosted
                    .extend_from_slice(&demand.hosted_native_bindings);
                composition
                    .compiler_imports
                    .extend_from_slice(&demand.compiler_imports);
                composition.hosted_instruction |= demand.hosted_instruction;
                callback_peak = callback_peak.max(demand.ceiling_bytes);
            }
            let composed = u64::from(call.caller_live_bytes)
                .checked_add(foreign_bytes)
                .and_then(|bytes| bytes.checked_add(callback_peak))
                .ok_or(Error::TerminalStackCompositionOverflow {
                    caller: machine,
                    owner: call.owner,
                })?;
            if composed > frame.peak {
                frame.peak = composed;
                frame.peak_callee = None;
            }
        }
        composition.states[index] = VisitState::Done {
            peak: frame.peak,
            peak_callee: frame.peak_callee,
        };
    }

    match composition.states[root] {
        VisitState::Done { peak, .. } => Ok(peak),
        VisitState::Unvisited | VisitState::Active => {
            unreachable!("root frame completed before DFS exited")
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StackDemand {
    psi: TerminalPsiIdentity,
    target: NativeTarget,
    root: StackEntry,
    ceiling_bytes: u64, // Known checked/admitted ceiling in bytes; exposed as `ceiling_bytes()` only when `!requires_host_stack()`.
    stack_alignment: u32, // Minimum required stack alignment in bytes (defaults to 16).
    contributing_machines: Vec<MachineId>, // Every machine reachable from `entry` during composition.
    admitted_contribution_report_identities:
        Vec<provider_stack_contribution::AdmittedStackContributionReportId>,
    admitted_contribution_commitments:
        Vec<provider_stack_contribution::SameStackContributionCommitment>,
    hosted_native_bindings: Vec<[u8; 32]>, // Receipts for unbounded hosted frames that propagate to callers.
    compiler_imports: Vec<target_vocabulary::CompilerImport>, // Non-transferable host imports; suppress `same_stack_supply()`.
    hosted_instruction: bool, // True when any reachable function executes a hosted instruction.
    peak_path: Vec<MachineId>, // Internal call chain from `entry` achieving `ceiling_bytes`.
    private_demands: Vec<(function_identity::MachineFunctionIdentity, StackDemand)>,
}

impl StackDemand {
    /// Account for a preplanned entry frame without changing the body's call graph.
    pub fn with_entry_cost(mut self, bytes: u64, alignment: u32) -> Option<Self> {
        self.ceiling_bytes = self.ceiling_bytes.checked_add(bytes)?;
        self.stack_alignment = self.stack_alignment.max(alignment);
        Some(self)
    }

    pub const fn psi(&self) -> TerminalPsiIdentity {
        self.psi
    }

    pub const fn target(&self) -> NativeTarget {
        self.target
    }

    /// Preserve the compiled primary even when a cohort starts elsewhere.
    pub const fn root(&self) -> StackEntry {
        self.root
    }

    pub const fn entry(&self) -> MachineId {
        match self.root {
            StackEntry::Primary(primary) => primary,
            StackEntry::Cohort { member, .. } => member,
        }
    }

    pub fn ceiling_bytes(&self) -> Option<u64> {
        (!self.requires_host_stack()).then_some(self.ceiling_bytes)
    }

    /// Known checked frames and admitted finite contributions, excluding
    /// the unbounded foreign frames of a hosted import.
    pub const fn known_stack_bytes(&self) -> u64 {
        self.ceiling_bytes
    }

    /// The bytes an opaque same-stack caller provisions for this entry, with
    /// the hosted bindings whose unbounded frames run above them. Hosted
    /// frames pass to the caller, which must run on a hosted loader stack;
    /// compiler imports and hosted instructions lack transferable receipts.
    pub fn same_stack_supply(&self) -> Option<(u64, &[[u8; 32]])> {
        (self.compiler_imports.is_empty() && !self.hosted_instruction)
            .then_some((self.ceiling_bytes, &self.hosted_native_bindings))
    }

    pub fn requires_host_stack(&self) -> bool {
        self.hosted_instruction
            || !self.hosted_native_bindings.is_empty()
            || !self.compiler_imports.is_empty()
    }

    pub fn hosted_native_bindings(&self) -> &[[u8; 32]] {
        &self.hosted_native_bindings
    }

    pub const fn stack_alignment(&self) -> u32 {
        self.stack_alignment
    }

    /// The internal call path, from the entry, whose frames compose the
    /// known ceiling. A foreign call or the last frame ends it.
    pub fn peak_path(&self) -> &[MachineId] {
        &self.peak_path
    }

    pub fn contributing_machines(&self) -> &[MachineId] {
        &self.contributing_machines
    }

    pub fn admitted_contribution_report_identities(
        &self,
    ) -> &[provider_stack_contribution::AdmittedStackContributionReportId] {
        &self.admitted_contribution_report_identities
    }

    pub fn admitted_contribution_commitments(
        &self,
    ) -> &[provider_stack_contribution::SameStackContributionCommitment] {
        &self.admitted_contribution_commitments
    }
}
