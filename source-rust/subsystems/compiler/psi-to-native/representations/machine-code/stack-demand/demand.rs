//! Stack composition over physical facts. No instruction bytes, object layout,
//! or earlier executable representation is needed to measure a call graph.

use function_identity::MachineFunctionIdentity;
use semantic_vocabulary::MachineId;
use std::collections::BTreeSet;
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

struct Composition {
    active: Vec<bool>,
    visited: Vec<bool>,
    peaks: Vec<Option<u64>>,
    /// The internal callee whose composed demand set each function's peak.
    peak_callees: Vec<Option<usize>>,
    reports: BTreeSet<provider_stack_contribution::AdmittedStackContributionReportId>,
    commitments: BTreeSet<provider_stack_contribution::SameStackContributionCommitment>,
    hosted: BTreeSet<[u8; 32]>,
    compiler_imports: BTreeSet<target_vocabulary::CompilerImport>,
}

pub fn derive_physical_stack_demand(
    program: &PhysicalStackProgram,
    entry: MachineId,
    private_demands: Vec<(MachineFunctionIdentity, StackDemand)>,
) -> Result<StackDemand, Error> {
    if entry != program.entry {
        return Err(Error::DifferentEntry {
            measured: program.entry,
            requested: entry,
        });
    }
    derive_physical_stack_demand_unchecked_entry(program, entry, private_demands)
}

/// Derive physical stack demand for an alternate entry inside a shared cohort
/// `PhysicalStackProgram` whose call graph was analyzed across all cohort roots.
pub fn derive_cohort_physical_stack_demand(
    program: &PhysicalStackProgram,
    entry: MachineId,
    private_demands: Vec<(MachineFunctionIdentity, StackDemand)>,
) -> Result<StackDemand, Error> {
    derive_physical_stack_demand_unchecked_entry(program, entry, private_demands)
}

fn derive_physical_stack_demand_unchecked_entry(
    program: &PhysicalStackProgram,
    entry: MachineId,
    private_demands: Vec<(MachineFunctionIdentity, StackDemand)>,
) -> Result<StackDemand, Error> {
    let mut functions: Vec<_> = program.functions.iter().collect();
    functions.sort_unstable_by_key(|function| function.machine);
    if let Some(pair) = functions
        .windows(2)
        .find(|pair| pair[0].machine == pair[1].machine)
    {
        return Err(Error::ConflictingTerminalStackEvidence(pair[0].machine));
    }
    let root = functions
        .binary_search_by_key(&entry, |function| function.machine)
        .map_err(|_| Error::EntryFunctionMissing(entry))?;
    let mut composition = Composition {
        active: vec![false; functions.len()],
        visited: vec![false; functions.len()],
        peaks: vec![None; functions.len()],
        peak_callees: vec![None; functions.len()],
        reports: BTreeSet::new(),
        commitments: BTreeSet::new(),
        hosted: BTreeSet::new(),
        compiler_imports: BTreeSet::new(),
    };
    let ceiling_bytes = visit(root, &functions, &private_demands, &mut composition)?;
    let mut peak_path = vec![functions[root].machine];
    let mut current = root;
    while let Some(callee) = composition.peak_callees[current] {
        if peak_path.len() > functions.len() {
            return Err(Error::TerminalStackCycle(functions[callee].machine));
        }
        peak_path.push(functions[callee].machine);
        current = callee;
    }
    if composition
        .compiler_imports
        .iter()
        .any(|import| import.locator().target().native_target() != program.target)
    {
        return Err(Error::ConflictingTerminalStackEvidence(entry));
    }
    let contributing_machines = functions
        .iter()
        .enumerate()
        .filter_map(|(index, function)| composition.visited[index].then_some(function.machine))
        .collect();
    Ok(StackDemand {
        psi: program.psi,
        target: program.target,
        entry,
        ceiling_bytes,
        stack_alignment: 16,
        contributing_machines,
        admitted_contribution_report_identities: composition.reports,
        admitted_contribution_commitments: composition.commitments,
        hosted_native_bindings: composition.hosted,
        compiler_imports: composition.compiler_imports,
        peak_path,
        private_demands,
    })
}

fn visit(
    index: usize,
    functions: &[&PhysicalStackFunction],
    private_demands: &[(MachineFunctionIdentity, StackDemand)],
    composition: &mut Composition,
) -> Result<u64, Error> {
    let function = functions[index];
    let machine = function.machine;
    composition.visited[index] = true;
    if let Some(peak) = composition.peaks[index] {
        return Ok(peak);
    }
    if std::mem::replace(&mut composition.active[index], true) {
        return Err(Error::TerminalStackCycle(machine));
    }
    let mut peak = match function.local {
        LocalStackExtent::Finite(bytes) => bytes,
        LocalStackExtent::Conflicting => {
            return Err(Error::ConflictingTerminalStackEvidence(machine));
        }
        LocalStackExtent::Unaccounted => return Err(Error::UnaccountedTerminalStack(machine)),
    };
    for call in &function.calls {
        let callee = functions
            .binary_search_by_key(&call.target, |function| function.machine)
            .map_err(|_| Error::UnknownInternalCallTarget {
                caller: machine,
                target: call.target,
            })?;
        let callee_peak = visit(callee, functions, private_demands, composition)?;
        let composed = u64::from(call.caller_live_bytes)
            .checked_add(callee_peak)
            .ok_or(Error::TerminalStackCompositionOverflow {
                caller: machine,
                owner: call.owner,
            })?;
        if composed > peak {
            peak = composed;
            composition.peak_callees[index] = Some(callee);
        }
    }
    for call in &function.foreign_calls {
        let foreign_bytes = match &call.extent {
            ForeignStackExtent::FixedActivation { caller_bytes } => {
                caller_bytes.ok_or(Error::UnaccountedTerminalStack(machine))?
            }
            ForeignStackExtent::Admitted(contribution) => {
                composition.reports.insert(contribution.report_identity());
                composition.commitments.insert(contribution.commitment());
                composition
                    .hosted
                    .extend(contribution.hosted_foreign_frames());
                contribution.bytes()
            }
            ForeignStackExtent::NativeBinding { bytes, commitment } => {
                composition.commitments.insert(*commitment);
                bytes.get()
            }
            extent => {
                if let ForeignStackExtent::CompilerImport(import) = extent {
                    composition.compiler_imports.insert(*import);
                }
                if let ForeignStackExtent::Hosted { receipt } = extent {
                    composition
                        .hosted
                        .insert(receipt.ok_or(Error::InvalidPrivateFunctionIdentity)?);
                }
                if u64::from(call.caller_live_bytes) > peak {
                    peak = u64::from(call.caller_live_bytes);
                    composition.peak_callees[index] = None;
                }
                continue;
            }
        };
        let mut callback_peak = 0;
        for callback in &call.invoked_callbacks {
            let (_, demand) = private_demands
                .iter()
                .find(|(identity, _)| identity == callback)
                .ok_or(Error::InvalidPrivateFunctionIdentity)?;
            composition
                .reports
                .extend(&demand.admitted_contribution_report_identities);
            composition
                .commitments
                .extend(&demand.admitted_contribution_commitments);
            composition.hosted.extend(&demand.hosted_native_bindings);
            composition
                .compiler_imports
                .extend(&demand.compiler_imports);
            callback_peak = callback_peak.max(demand.ceiling_bytes);
        }
        let composed = u64::from(call.caller_live_bytes)
            .checked_add(foreign_bytes)
            .and_then(|bytes| bytes.checked_add(callback_peak))
            .ok_or(Error::TerminalStackCompositionOverflow {
                caller: machine,
                owner: call.owner,
            })?;
        if composed > peak {
            peak = composed;
            composition.peak_callees[index] = None;
        }
    }
    composition.active[index] = false;
    composition.peaks[index] = Some(peak);
    Ok(peak)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StackDemand {
    psi: TerminalPsiIdentity,
    target: NativeTarget,
    entry: MachineId,
    ceiling_bytes: u64,
    stack_alignment: u32,
    contributing_machines: Vec<MachineId>,
    admitted_contribution_report_identities:
        std::collections::BTreeSet<provider_stack_contribution::AdmittedStackContributionReportId>,
    admitted_contribution_commitments:
        std::collections::BTreeSet<provider_stack_contribution::SameStackContributionCommitment>,
    hosted_native_bindings: std::collections::BTreeSet<[u8; 32]>,
    compiler_imports: BTreeSet<target_vocabulary::CompilerImport>,
    peak_path: Vec<MachineId>,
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

    pub const fn entry(&self) -> MachineId {
        self.entry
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
    /// a compiler import has no published receipt to pass, so it still refuses.
    pub fn same_stack_supply(&self) -> Option<(u64, &BTreeSet<[u8; 32]>)> {
        self.compiler_imports
            .is_empty()
            .then_some((self.ceiling_bytes, &self.hosted_native_bindings))
    }

    pub fn requires_host_stack(&self) -> bool {
        !self.hosted_native_bindings.is_empty() || !self.compiler_imports.is_empty()
    }

    pub fn hosted_native_bindings(&self) -> &std::collections::BTreeSet<[u8; 32]> {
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

    pub const fn admitted_contribution_report_identities(
        &self,
    ) -> &std::collections::BTreeSet<provider_stack_contribution::AdmittedStackContributionReportId>
    {
        &self.admitted_contribution_report_identities
    }

    pub const fn admitted_contribution_commitments(
        &self,
    ) -> &std::collections::BTreeSet<provider_stack_contribution::SameStackContributionCommitment>
    {
        &self.admitted_contribution_commitments
    }
}
