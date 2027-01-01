// Support module for `tables`: defines the closed `ObligationKind` enum for
// both conserved resources (claims, loans, restoration windows, domain and
// establishment debts — each accounted for once per CFG edge) and single-site
// proof questions, plus the dependent const-input inventory walk for integer
// widths and array extents.

use language_core::{Multiplicity, ReferenceAccess};
use semantic_vocabulary::{
    ClaimId, CrashCause, CycleComponentId, DomainSemanticId, EdgeId, ObligationId, OperationId,
    StructuralCaseId, ValueId,
};

use crate::{CollectionContractId, ExactPlaceId, InvocationId, ProgramPoint};

/// One requirement or tracked resource, indexed by `ObligationId`.
/// Elaboration allocates an `ObligationId` for each entry of either kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ObligationRow {
    pub kind: ObligationKind,
    pub created_at: ProgramPoint, // Occurrence point where this resource or proof question is minted.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ObligationKind {
    // Conserved resources.
    /// Owned claim (`wiki/spec/terminal-psi/ownership.md`: "Structural
    /// ownership is an exact live set of roots, projected claims, and
    /// remaining subtrees"). `established_at` records where it was created
    /// ("A claim declaration's path describes its establishment, not its
    /// permanent location."); `frontier` is its lowered claim ID.
    Claim {
        established_at: ExactPlaceId,
        multiplicity: Multiplicity,
        frontier: ClaimId,
    },
    /// Active borrow (`wiki/spec/terminal-psi/loans.md`: "Loan resource | Exact
    /// occurrence, owner lineage, captured place, access, parent lifetime,
    /// and restoration obligation."). Its occurrence is `created_at`.
    Loan {
        captured: ExactPlaceId,
        access: ReferenceAccess,
        lender: Lender,
    },
    /// Hole in borrowed storage that must be restored before the loan ends.
    /// `wiki/spec/language/ownership.md`: "The move transfers the removed
    /// value's exact custody to its destination and records a restoration
    /// obligation on the original place and loan."
    RestorationWindow {
        hole: ExactPlaceId,
        loan: ObligationId,
    },
    /// Domain broken by a write that must be re-proved before consumption.
    /// `wiki/spec/language/dependent_values.md`: "Otherwise the write opens a
    /// window on the place, whose actual new contents remain available to
    /// ordinary flow reasoning. The domain must be proved again at the next
    /// consumption point". Separate from `RestorationWindow`: "Ownership
    /// restoration and domain restoration are separate obligations;
    /// satisfying one cannot discharge the other."
    DomainDebt {
        place: ExactPlaceId,
        domain: DomainSemanticId,
    },
    /// Storage that must hold a valid value before typed use.
    /// dependent_values.md: "Exclusive storage recasts may open initial
    /// target-establishment debt before a valid target value exists."
    EstablishmentDebt { place: ExactPlaceId },

    // Proof checks.
    /// Executable test of a routed domain (`domains.md#refinement-and-tests`):
    /// requires authorized origin for this operand and grants no new qualification.
    ExecutableMembership { subject: MembershipSubject },
    /// Case-headed `let` pattern (`wiki/spec/language/patterns.md#irrefutable-data-bindings`:
    /// "The subject's checked type and live facts must prove the pattern
    /// irrefutable: every admitted value reaches that binding."). Must prove
    /// `place` holds `case` at the binding without a runtime branch.
    IrrefutableCase {
        place: ExactPlaceId,
        case: StructuralCaseId,
    },
    /// Proves a static integer width is positive at its owning entry
    /// (`wiki/spec/language/numeric_values.md`, "Width-indexed integers":
    /// "Generic formation proves positivity under the declaration's static
    /// requirements."). Subject is the const `u64` parameter, not a runtime formal.
    IntegerWidthPositive { parameter: ValueId },
    /// Proves two index terms equal for same-family record transport
    /// (`wiki/spec/proofs/contracts.md#exact-matching-and-evidence-transport`).
    RecordIndexCompatibility { index: u32 },
    /// Proves a logical machine's substituted premises before using its
    /// conclusions (`wiki/spec/proofs/mathematical_bindings.md`, "Logical
    /// hypotheses and machine use": "application supplies their proof at the
    /// exact substitution.").
    TheoremRequirement { edge: EdgeId, clause: u32 },
    /// One callee `requires` clause at a call site, by position
    /// (`wiki/spec/terminal-psi/fact_validity.md`: "Call coverage reconstructs
    /// one exact obligation for every callee `requires` clause.").
    CallRequirement {
        invocation: InvocationId,
        clause: u32,
    },
    /// One `requires` clause of a core collection operation, by position
    /// (`wiki/spec/language/expressions.md#contract-gated-core-operations`).
    /// Proved against the site's actual arguments; when this matches the
    /// contract's `terminal_obligation`, publication derives the Terminal Psi
    /// bound seal directly from its proof.
    CollectionRequirement {
        contract: CollectionContractId,
        clause: u32,
    },
    /// Safety precondition of a partial operation, proved before execution
    /// (`wiki/spec/terminal-psi/control_flow.md`: "Each partial operation still
    /// proves its own safety from facts available before it executes").
    OperationSafety { site: ExecutionSite },
    /// Checked-assembly architectural obligation on a privilege, trap-frame,
    /// control-register, or FPU/SSE instruction
    /// (`wiki/spec/language/assembly.md#privilege-and-trap-frame-instructions`).
    AssemblyInstructionContract {
        site: ExecutionSite,
        check: AssemblyInstructionCheck,
    },
    /// Type-default or declared domain clause checked when constructing,
    /// zero-initializing, or storing into a field of a place of that type
    /// (`wiki/spec/language/data_and_literals.md`: "Construction and every
    /// restoring write prove the owning default-domain clauses."). Substitutes
    /// `self` with post-operation values (`wiki/spec/terminal-psi/structural_access.md`:
    /// "The obligation binds the initializer or replacement SSA value, never
    /// the old field contents.").
    ///
    /// One operation can check several types (e.g. storing `l.from.x` checks
    /// `Point` for `l.from`, then `Line` for `l`). `clause` indexes the full
    /// ordered list built by `DefaultRequirements`: innermost-outward for
    /// writes or parent-first for zero-init; authored type clauses first, then
    /// predicate-bearing named domains and their required-membership closure in
    /// canonical domain-ID order.
    DataDomain { operation: OperationId, clause: u32 },
    /// Block invariant on one incoming edge (control_flow.md: "A scalar block
    /// invariant is a semantic row identifying a machine, destination block,
    /// scalar predicate, and one obligation for every actual incoming edge.").
    ArrivalInvariant { edge: EdgeId },
    /// Published guarantee checked on one normal exit edge (control_flow.md:
    /// "All normal returns, including returns after a cycle, must establish the
    /// published guarantees."). `published` links to the clause's
    /// `PublishedGuarantee` carried by `ContractClause`.
    NormalGuarantee {
        exit: EdgeId,
        clause: u32,
        published: ObligationId,
    },
    /// Published `ensures` clause carried by Terminal Psi's `ContractClause`.
    /// Holds when every normal return edge's `NormalGuarantee` holds (vacuously
    /// when there are no normal returns: "All normal returns ... must establish
    /// the published guarantees"); derived from those rows, never proved alone.
    PublishedGuarantee { clause: u32 },
    /// Crash site guard and same-cause route coverage, one per site and cause
    /// (`wiki/spec/terminal-psi/calls_and_outcomes.md`: "The verifier proves
    /// every site guard from independent entry/CFG facts and checks same-cause
    /// coverage").
    CrashCoverage { site: CrashSite, cause: CrashCause },
    /// Well-foundedness of a recursive component's rank relation
    /// (control_flow.md: "One grouped control judgment covers each
    /// reconstructed component, with a shared well-foundedness question and
    /// comparison obligations for every internal edge.").
    WellFoundedness { component: CycleComponentId },
    /// Rank decrease comparison on one internal edge of that component.
    RankComparison {
        component: CycleComponentId,
        edge: EdgeId,
    },
}

pub use terminal_psi::ExecutionSite;

/// Exact architectural obligation checked for a checked-assembly instruction
/// (`wiki/spec/language/assembly.md#privilege-and-trap-frame-instructions`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AssemblyInstructionCheck {
    /// `mov cr3, reg` / `write_cr3`: page-aligned canonical physical page-table root address.
    Cr3RootAddress,
    /// `iretq`: canonical `RIP`.
    IretCanonicalRip,
    /// `iretq`: canonical `RSP`.
    IretCanonicalRsp,
    /// `iretq`: valid Ring-0 or Ring-3 GDT segment selectors (`CS` and `SS`), with
    /// lower-half user `RIP`/`RSP` when returning to Ring 3.
    IretSelectors,
    /// `iretq` / `sysret`: safe `RFLAGS` mask (bit 1 set, no IOPL/NT/VM/TF/reserved bits).
    TrapSafeRflags,
    /// `sysret` / `sysretq`: canonical user (lower-half) `RCX` (`RIP`).
    SysretCanonicalUserRip,
    /// `sysret` / `sysretq` full-context exit: canonical user (lower-half) `RSP`.
    SysretCanonicalUserRsp,
    /// `sysret` / `sysretq`: valid `IA32_STAR` privilege-transition MSR configuration.
    SysretStarConfiguration,
    /// `sysret` / `sysretq`: valid canonical `IA32_LSTAR` entry MSR configuration.
    SysretLstarConfiguration,
    /// `wrmsr` with a compiler-sealed entry-stub identity must target `IA32_LSTAR` (`0xC000_0082`).
    MsrSealedEntryIndex,
    /// `fxsave64` / `fxrstor64`: 16-byte-aligned 512-byte buffer.
    FxStateBufferAlignment,
}

/// Crash coverage uses the same instruction and terminator coordinates.
pub type CrashSite = ExecutionSite;

/// Source of a loan's authority (loans.md: "A direct reborrow names its
/// immediate parent resource, exact formation event, and projection. A
/// multihop chain cannot skip intermediate parents.").
///
/// For a loop reborrow of its own previous iteration's result, this field names
/// the initial arrival's source; the checker reconstructs the recurrence from
/// the operation and its flow.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Lender {
    /// Raw-address loan; the checker still resolves any known backing and
    /// checks conflicts over its lifetime.
    NativeAddress,
    /// Borrowed directly from owned storage at the captured place's root.
    Owner,
    /// Reborrowed from this immediate parent loan.
    Loan(ObligationId),
    /// Checker selects the immediate lender per incoming edge (e.g., an input
    /// on first loop entry and a local loan on back-edges).
    Selected,
    /// Reborrowed from a borrowed formal passed into this call. Because the
    /// parent loan lives in the caller, this machine names it by root place
    /// with the formal's declared access (loans.md: "A direct reborrow names
    /// its immediate parent resource, exact formation event, and projection.").
    Incoming,
    /// Provider-established view permission at the captured descriptor, owning
    /// neither payload nor input storage. The checker reconstructs its exact
    /// provider call and dependencies.
    Provider,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MembershipSubject {
    Scalar {
        value: ValueId,
        domain: semantic_vocabulary::ScalarDomainId,
    },
    Structural {
        place: ExactPlaceId,
        domain: semantic_vocabulary::StructuralDomainId,
    },
}

impl ObligationKind {
    /// These rows describe a question/resource immediately before execution,
    /// not an establishment snapshot or an entry/edge contract. Inserting a
    /// disposition before that execution must carry its precondition forward.
    pub const fn precedes_execution(self) -> bool {
        match self {
            Self::Loan { .. }
            | Self::OperationSafety { .. }
            | Self::AssemblyInstructionContract { .. }
            | Self::CallRequirement { .. }
            | Self::CollectionRequirement { .. }
            | Self::DataDomain { .. }
            | Self::CrashCoverage { .. } => true,
            Self::Claim { .. }
            | Self::RestorationWindow { .. }
            | Self::DomainDebt { .. }
            | Self::EstablishmentDebt { .. }
            | Self::IntegerWidthPositive { .. }
            | Self::RecordIndexCompatibility { .. }
            | Self::ExecutableMembership { .. }
            | Self::IrrefutableCase { .. }
            | Self::TheoremRequirement { .. }
            | Self::ArrivalInvariant { .. }
            | Self::NormalGuarantee { .. }
            | Self::PublishedGuarantee { .. }
            | Self::WellFoundedness { .. }
            | Self::RankComparison { .. } => false,
        }
    }

    /// True for the family every edge must account for exactly once.
    pub const fn is_conserved(&self) -> bool {
        matches!(
            self,
            Self::Claim { .. }
                | Self::Loan { .. }
                | Self::RestorationWindow { .. }
                | Self::DomainDebt { .. }
                | Self::EstablishmentDebt { .. }
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::NumericId;

    #[test]
    fn resources_are_conserved_and_questions_are_not() {
        let place = ExactPlaceId::new(1).unwrap();
        let edge = EdgeId::new(1).unwrap();
        let loan = ObligationKind::Loan {
            captured: place,
            access: ReferenceAccess::Mutable,
            lender: Lender::Owner,
        };
        let window = ObligationKind::RestorationWindow {
            hole: place,
            loan: ObligationId::new(1).unwrap(),
        };
        assert!(loan.is_conserved() && window.is_conserved());
        assert!(!ObligationKind::ArrivalInvariant { edge }.is_conserved());
        assert!(
            !ObligationKind::DataDomain {
                operation: OperationId::new(1).unwrap(),
                clause: 0,
            }
            .is_conserved()
        );
        assert!(
            !ObligationKind::NormalGuarantee {
                exit: edge,
                clause: 0,
                published: ObligationId::new(1).unwrap(),
            }
            .is_conserved()
        );
    }
}

/// Rigid const inputs used by array extents, including dormant nested storage.
/// Validates IDs and types; does not prove `N > 0`.
pub fn array_extent_parameters(
    module: &terminal_psi::TerminalModule,
) -> Result<
    Vec<(semantic_vocabulary::MachineId, Vec<ValueId>)>,
    (semantic_vocabulary::MachineId, &'static str),
> {
    parameter_inputs(module, true)
}

/// Width inputs used by each machine's declared types, in machine order
/// (including empty rows). Follows header storage even when unread or behind a
/// zero-sized array; does not prove positivity.
pub fn integer_width_parameters(
    module: &terminal_psi::TerminalModule,
) -> Result<
    Vec<(semantic_vocabulary::MachineId, Vec<ValueId>)>,
    (semantic_vocabulary::MachineId, &'static str),
> {
    parameter_inputs(module, false)
}

fn parameter_inputs(
    module: &terminal_psi::TerminalModule,
    extents: bool,
) -> Result<
    Vec<(semantic_vocabulary::MachineId, Vec<ValueId>)>,
    (semantic_vocabulary::MachineId, &'static str),
> {
    use semantic_vocabulary::StructuralPlaceKind;
    use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ScalarType};
    use terminal_psi::TerminalMachineResult;

    let diagnostic = module
        .machines
        .first()
        .map(|machine| machine.id)
        .unwrap_or_else(|| MachineId::new(1).expect("one is an identity"));
    let mut catalog = module.types.structural_types.iter().collect::<Vec<_>>();
    if !catalog.windows(2).all(|pair| pair[0].id < pair[1].id) {
        catalog.sort_unstable_by_key(|declaration| declaration.id);
        if catalog.windows(2).any(|pair| pair[0].id == pair[1].id) {
            return Err((
                diagnostic,
                "dependent const input inventory has duplicate structural types",
            ));
        }
    }
    let mut referents = module
        .types
        .structural_referents
        .iter()
        .map(|row| row.id)
        .collect::<Vec<_>>();
    if !referents.windows(2).all(|pair| pair[0] < pair[1]) {
        referents.sort_unstable();
        if referents.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err((
                diagnostic,
                "dependent const input inventory has duplicate referent identities",
            ));
        }
    }

    // Resolve the graph once, including dormant references. Closed branches
    // can then be skipped without concealing a missing declaration. Flat
    // edge/seed ranges are indexed by this actual catalog, never by raw IDs.
    let mut children = Vec::new();
    let mut child_ranges = Vec::with_capacity(catalog.len());
    let mut seeds = Vec::new();
    let mut seed_ranges = Vec::with_capacity(catalog.len());
    let mut roots = Vec::new();
    for declaration in &catalog {
        roots.clear();
        let seed_start = seeds.len();
        width_type_parts(declaration, &mut roots, &mut seeds, extents);
        seed_ranges.push(seed_start..seeds.len());
        let child_start = children.len();
        for child in &roots {
            if let Some(index) = width_type_index(*child, &catalog, &referents, diagnostic)? {
                children.push(index);
            }
        }
        child_ranges.push(child_start..children.len());
    }
    let mut symbolic = Vec::new();
    if !seeds.is_empty() {
        // Ordinary closed modules need neither reverse adjacency, epoch
        // tracking, nor a per-machine graph walk after reference validation.
        symbolic = seed_ranges.iter().map(|range| !range.is_empty()).collect();
        let mut reverse = Vec::with_capacity(children.len());
        for (parent, range) in child_ranges.iter().enumerate() {
            reverse.extend(children[range.clone()].iter().map(|child| (*child, parent)));
        }
        if reverse.len() > 1 {
            reverse.sort_unstable();
        }
        let mut reverse_ranges = Vec::with_capacity(catalog.len());
        let mut cursor = 0;
        for child in 0..catalog.len() {
            let start = cursor;
            while reverse.get(cursor).is_some_and(|(at, _)| *at == child) {
                cursor += 1;
            }
            reverse_ranges.push(start..cursor);
        }
        let mut pending: Vec<usize> = symbolic
            .iter()
            .enumerate()
            .filter_map(|(index, present)| present.then_some(index))
            .collect();
        while let Some(child) = pending.pop() {
            for (_, parent) in &reverse[reverse_ranges[child].clone()] {
                if !symbolic[*parent] {
                    symbolic[*parent] = true;
                    pending.push(*parent);
                }
            }
        }
    }
    let catalog_is_dense = catalog
        .iter()
        .enumerate()
        .all(|(index, declaration)| declaration.id.get() == index as u64 + 1);
    let applications = &module.scalars.scalar_applications;
    let has_dependent_layouts = !seeds.is_empty()
        && applications.declarations().iter().any(|row| {
            matches!(
                row,
                terminal_psi::ScalarApplication::LayoutObservation { .. }
            )
        });
    let process_chunk = |machines: &[terminal_psi::TerminalMachine]| -> Result<
        Vec<(MachineId, Vec<ValueId>)>,
        (MachineId, &'static str),
    > {
        let mut chunk_output = Vec::with_capacity(machines.len());
        let mut chunk_roots = Vec::new();
        let mut chunk_pending = Vec::new();
        let mut chunk_visited = if symbolic.is_empty() {
            Vec::new()
        } else {
            vec![0usize; catalog.len()]
        };
        let mut chunk_inputs = Vec::new();
        for (local_position, machine) in machines.iter().enumerate() {
            let epoch = local_position + 1;
            let mut widths = Vec::new();
            if symbolic.is_empty() {
                // Closed modules (no symbolic width/extent seeds) validate
                // structural type IDs inline without materializing a `roots`
                // buffer, using an O(1) dense range check when `catalog` is 1..=N.
                let mut last_root = None;
                let mut validate_root =
                    |root: semantic_vocabulary::StructuralTypeId| -> Result<(), (MachineId, &'static str)> {
                        if last_root == Some(root) {
                            return Ok(());
                        }
                        last_root = Some(root);
                        if catalog_is_dense {
                            if (root.get() as usize) <= catalog.len() {
                                return Ok(());
                            }
                            if referents.binary_search(&root).is_ok() {
                                return Ok(());
                            }
                            return Err((
                                machine.id,
                                "integer width inventory has a missing structural type",
                            ));
                        }
                        width_type_index(root, &catalog, &referents, machine.id)?;
                        Ok(())
                    };
                if !extents {
                    for formal in machine
                        .parameters
                        .iter()
                        .chain(&machine.erased_scalar_formals)
                    {
                        width_scalar(machine.id, formal.scalar_type, &mut widths)?;
                    }
                }
                if let Some(attachment) = machine.attachment {
                    validate_root(attachment)?;
                }
                for formal in &machine.structural_parameters {
                    validate_root(formal.structural_type)?;
                }
                for place in &machine.structural_places {
                    if let Some(produced) = place.kind.produced_structural_type() {
                        validate_root(produced)?;
                    }
                    match place.kind {
                        StructuralPlaceKind::ProviderAttachment { attachment, .. } => {
                            validate_root(attachment)?;
                        }
                        StructuralPlaceKind::TrivialAffineLocal {
                            construction: Some(construction),
                            ..
                        } => validate_root(construction.root_structural_type)?,
                        StructuralPlaceKind::Parameter { .. }
                        | StructuralPlaceKind::BlockParameter { .. }
                        | StructuralPlaceKind::Result
                        | StructuralPlaceKind::OperationResult { .. }
                        | StructuralPlaceKind::ByteSequenceLiteral { .. }
                        | StructuralPlaceKind::TrivialAffineLocal { .. } => {}
                    }
                }
                match &machine.result {
                    TerminalMachineResult::Unit => {}
                    TerminalMachineResult::Scalar(result) => {
                        if !extents {
                            width_scalar(machine.id, result.scalar_type, &mut widths)?;
                        }
                    }
                    TerminalMachineResult::Structural(result) => {
                        validate_root(result.structural_type)?;
                    }
                }
                for block in &machine.blocks {
                    if !extents {
                        for value in block.parameters.iter().chain(&block.erased_scalar_formals) {
                            width_scalar(machine.id, value.scalar_type, &mut widths)?;
                        }
                    }
                    for formal in &block.structural_parameters {
                        validate_root(formal.structural_type)?;
                    }
                    for operation in &block.operations {
                        if !extents
                            && let Some(value) = operation.result.as_scalar()
                        {
                            width_scalar(machine.id, value.scalar_type, &mut widths)?;
                        }
                        if let Some(result) = operation.result.as_structural() {
                            validate_root(result.structural_type)?;
                        }
                    }
                }
            } else {
                chunk_roots.clear();
                if has_dependent_layouts {
                    extend_layout_query_subjects(machine, applications, &mut chunk_roots);
                }
                for formal in machine
                    .parameters
                    .iter()
                    .chain(&machine.erased_scalar_formals)
                {
                    if !extents {
                        width_scalar(machine.id, formal.scalar_type, &mut widths)?;
                    }
                }
                chunk_roots.extend(machine.attachment);
                chunk_roots.extend(
                    machine
                        .structural_parameters
                        .iter()
                        .map(|formal| formal.structural_type),
                );
                for place in &machine.structural_places {
                    chunk_roots.extend(place.kind.produced_structural_type());
                    match place.kind {
                        StructuralPlaceKind::ProviderAttachment { attachment, .. } => {
                            chunk_roots.push(attachment)
                        }
                        StructuralPlaceKind::TrivialAffineLocal {
                            construction: Some(construction),
                            ..
                        } => chunk_roots.push(construction.root_structural_type),
                        StructuralPlaceKind::Parameter { .. }
                        | StructuralPlaceKind::BlockParameter { .. }
                        | StructuralPlaceKind::Result
                        | StructuralPlaceKind::OperationResult { .. }
                        | StructuralPlaceKind::ByteSequenceLiteral { .. }
                        | StructuralPlaceKind::TrivialAffineLocal { .. } => {}
                    }
                }
                match &machine.result {
                    TerminalMachineResult::Unit => {}
                    TerminalMachineResult::Scalar(result) => {
                        if !extents {
                            width_scalar(machine.id, result.scalar_type, &mut widths)?;
                        }
                    }
                    TerminalMachineResult::Structural(result) => {
                        chunk_roots.push(result.structural_type)
                    }
                }
                for block in &machine.blocks {
                    for value in block.parameters.iter().chain(&block.erased_scalar_formals) {
                        if !extents {
                            width_scalar(machine.id, value.scalar_type, &mut widths)?;
                        }
                    }
                    chunk_roots.extend(
                        block
                            .structural_parameters
                            .iter()
                            .map(|formal| formal.structural_type),
                    );
                    for operation in &block.operations {
                        if let Some(value) = operation.result.as_scalar()
                            && !extents
                        {
                            width_scalar(machine.id, value.scalar_type, &mut widths)?;
                        }
                        if let Some(result) = operation.result.as_structural() {
                            chunk_roots.push(result.structural_type);
                        }
                    }
                }
                chunk_pending.clear();
                let mut last_root = None;
                for &root in &chunk_roots {
                    if last_root == Some(root) {
                        continue;
                    }
                    last_root = Some(root);
                    if let Some(index) = width_type_index(root, &catalog, &referents, machine.id)?
                        && symbolic[index]
                    {
                        chunk_pending.push(index);
                    }
                }
                while let Some(index) = chunk_pending.pop() {
                    if chunk_visited[index] == epoch {
                        continue;
                    }
                    chunk_visited[index] = epoch;
                    for parameter in &seeds[seed_ranges[index].clone()] {
                        width_parameter(machine.id, *parameter, &mut widths)?;
                    }
                    chunk_pending.extend(
                        children[child_ranges[index].clone()]
                            .iter()
                            .copied()
                            .filter(|child| symbolic[*child] && chunk_visited[*child] != epoch),
                    );
                }
            }
            if !widths.is_empty() {
                if widths.len() > 1 {
                    widths.sort_unstable();
                    widths.dedup();
                }
                chunk_inputs.clear();
                chunk_inputs.extend(
                    machine
                        .parameters
                        .iter()
                        .map(|value| (value.id, value.scalar_type)),
                );
                if chunk_inputs.len() > 1
                    && !chunk_inputs.windows(2).all(|pair| pair[0].0 < pair[1].0)
                {
                    chunk_inputs.sort_unstable_by_key(|(value, _)| *value);
                }
                let carrier = ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is a carrier"),
                );
                for width in &widths {
                    let Ok(position) =
                        chunk_inputs.binary_search_by_key(width, |(value, _)| *value)
                    else {
                        return Err((
                            machine.id,
                            "dependent const input is not a declared scalar input",
                        ));
                    };
                    let valid = if extents {
                        chunk_inputs[position].1.as_integer().is_some_and(|integer| {
                            !integer.is_address()
                                && integer.sign() == IntegerSign::Unsigned
                                && integer.bits().is_some_and(|bits| bits <= 64)
                        })
                    } else {
                        chunk_inputs[position].1 == carrier
                    };
                    if !valid {
                        return Err((
                            machine.id,
                            if extents {
                                "array extent input needs an unsigned carrier of at most 64 bits"
                            } else {
                                "integer width input does not have the exact u64 carrier"
                            },
                        ));
                    }
                }
            }
            chunk_output.push((machine.id, widths));
        }
        Ok(chunk_output)
    };
    const MACHINE_CHUNK: usize = 256;
    if module.machines.len() >= MACHINE_CHUNK && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        let chunk_results: Vec<Result<Vec<(MachineId, Vec<ValueId>)>, (MachineId, &'static str)>> =
            module
                .machines
                .par_chunks(MACHINE_CHUNK)
                .map(process_chunk)
                .collect();
        let mut output = Vec::with_capacity(module.machines.len());
        for chunk in chunk_results {
            output.extend(chunk?);
        }
        Ok(output)
    } else {
        process_chunk(&module.machines)
    }
}

/// A query returns a u64, so its result type cannot identify the storage it
/// measures. Body reads and contract terms both name the scalar application.
fn extend_layout_query_subjects(
    machine: &terminal_psi::TerminalMachine,
    applications: &terminal_psi::ScalarApplications,
    roots: &mut Vec<semantic_vocabulary::StructuralTypeId>,
) {
    let mut include = |application| {
        if let Some(terminal_psi::ScalarApplication::LayoutObservation { subject, .. }) =
            applications.declaration(application)
        {
            roots.push(*subject);
        }
    };
    for operation in machine.operations() {
        if let terminal_psi::OperationKind::ReadScalarApplication { application } = operation.kind {
            include(application);
        }
    }
    for clause in machine
        .requires
        .iter()
        .chain(&machine.source_checked_requires)
        .chain(machine.ensures.iter().map(|clause| &clause.proposition))
        .chain(
            machine
                .outcome_specific_ensures
                .iter()
                .map(|clause| &clause.proposition),
        )
    {
        clause.visit_scalar_terms(|term| {
            if let semantic_vocabulary::ScalarTerm::Application { application, .. } = term {
                include(*application);
            }
        });
    }
}

fn width_type_index(
    identity: semantic_vocabulary::StructuralTypeId,
    catalog: &[&terminal_psi::StructuralTypeDeclaration],
    referents: &[semantic_vocabulary::StructuralTypeId],
    owner: semantic_vocabulary::MachineId,
) -> Result<Option<usize>, (semantic_vocabulary::MachineId, &'static str)> {
    if let Ok(direct) = usize::try_from(identity.get() - 1)
        && catalog
            .get(direct)
            .is_some_and(|declaration| declaration.id == identity)
    {
        return Ok(Some(direct));
    }
    match catalog.binary_search_by_key(&identity, |declaration| declaration.id) {
        Ok(index) => Ok(Some(index)),
        // Abstract referents have no numeric type.
        Err(_) if referents.binary_search(&identity).is_ok() => Ok(None),
        Err(_) => Err((
            owner,
            "integer width inventory has a missing structural type",
        )),
    }
}

fn scalar_width(
    scalar: semantic_vocabulary::ScalarType,
) -> Option<semantic_vocabulary::WidthParameter> {
    let semantic_vocabulary::ScalarType::Integer(integer) = scalar else {
        return None;
    };
    let Some(semantic_vocabulary::IntegerWidth::Parameter(parameter)) = integer.width() else {
        return None;
    };
    Some(parameter)
}

fn width_parameter(
    owner: semantic_vocabulary::MachineId,
    parameter: semantic_vocabulary::WidthParameter,
    widths: &mut Vec<ValueId>,
) -> Result<(), (semantic_vocabulary::MachineId, &'static str)> {
    if parameter.owner != owner {
        return Err((owner, "integer width belongs to another machine"));
    }
    widths.push(parameter.value);
    Ok(())
}

fn width_scalar(
    owner: semantic_vocabulary::MachineId,
    scalar: semantic_vocabulary::ScalarType,
    widths: &mut Vec<ValueId>,
) -> Result<(), (semantic_vocabulary::MachineId, &'static str)> {
    if let Some(parameter) = scalar_width(scalar) {
        width_parameter(owner, parameter, widths)?;
    }
    Ok(())
}

fn width_type_parts(
    declaration: &terminal_psi::StructuralTypeDeclaration,
    children: &mut Vec<semantic_vocabulary::StructuralTypeId>,
    widths: &mut Vec<semantic_vocabulary::WidthParameter>,
    extents: bool,
) {
    use terminal_psi::StructuralTypeShape;
    let collect_scalar_widths = !extents;
    children.extend(declaration.quotient_carrier);
    if let Some(restriction) = &declaration.scalar_restriction {
        if collect_scalar_widths {
            widths.extend(restriction.scalar_type().and_then(scalar_width));
        }
        children.extend(restriction.as_structural());
    }
    match &declaration.shape {
        StructuralTypeShape::PrimitiveScalar(scalar) => {
            if collect_scalar_widths {
                widths.extend(scalar_width(*scalar));
            }
        }
        StructuralTypeShape::AtomicCell(cell) => {
            if collect_scalar_widths {
                widths.extend(scalar_width(cell.scalar_type()));
            }
        }
        StructuralTypeShape::Reference { referent, .. } => children.push(*referent),
        StructuralTypeShape::FixedArray { element, length } => {
            children.push(*element);
            if extents && let terminal_psi::ArrayExtent::Parameter { owner, value } = *length {
                widths.push(semantic_vocabulary::WidthParameter { owner, value });
            }
        }
        StructuralTypeShape::ElementView { element, .. } => children.push(*element),
        StructuralTypeShape::Record { fields, .. } => {
            width_fields(fields, children, widths, collect_scalar_widths);
        }
        StructuralTypeShape::Sum { cases } => {
            for case in cases {
                width_fields(&case.fields, children, widths, collect_scalar_widths);
            }
        }
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            width_fields(fields, children, widths, collect_scalar_widths);
            for case in cases {
                width_fields(&case.fields, children, widths, collect_scalar_widths);
            }
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::TypeParameter
        | StructuralTypeShape::ByteSequence(_) => {}
    }
}

fn width_fields(
    fields: &[terminal_psi::StructuralFieldDeclaration],
    children: &mut Vec<semantic_vocabulary::StructuralTypeId>,
    widths: &mut Vec<semantic_vocabulary::WidthParameter>,
    collect_scalar_widths: bool,
) {
    for field in fields {
        if collect_scalar_widths {
            widths.extend(field.field_type.scalar_type().and_then(scalar_width));
        }
        children.extend(field.field_type.as_structural());
        children.extend(field.inline_carrier);
    }
}

#[cfg(test)]
mod width_inventory_tests {
    use super::*;
    use semantic_vocabulary::{
        BlockId, ContractId, EdgeId, IntegerSign, IntegerType, MachineId, PlaceId, ScalarType,
        StructuralPlaceKind, StructuralTypeId, WidthParameter,
    };
    use terminal_psi::{
        Block, BoundaryParameterKind, MachineContract, StructuralAccess, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalMachine, TerminalModule, Terminator, ValueDeclaration,
    };

    fn id(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).unwrap()
    }

    fn declaration(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: id(raw),
            identity: terminal_psi::TerminalIdentityIndex::ABSENT,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    fn machine(raw: u64, root: Option<StructuralTypeId>) -> TerminalMachine {
        let block = BlockId::new(1).unwrap();
        let mut contract = MachineContract::empty(ContractId::new(raw).unwrap());
        contract.parameters.push(ValueDeclaration {
            qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
            secrecy: Default::default(),
        });
        contract.parameter_order.push(BoundaryParameterKind::Scalar);
        if let Some(root) = root {
            contract
                .parameter_order
                .push(BoundaryParameterKind::Structural);
            contract
                .structural_parameters
                .push(StructuralParameterDeclaration {
                    place: PlaceId::new(1).unwrap(),
                    position: 1,
                    structural_type: root,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::SharedBorrow,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                });
        }
        TerminalMachine {
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(raw).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            call_formations: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block,
            blocks: vec![Block::plain(
                block,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            )]
            .into(),
            contract,
        }
    }

    fn symbolic() -> ScalarType {
        ScalarType::Integer(IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(1).unwrap(),
            },
        ))
    }

    #[test]
    fn an_unread_local_still_owes_its_width_formation() {
        let mut module = TerminalModule::declarations();
        module.types.structural_types.push(declaration(
            1_000_000,
            StructuralTypeShape::PrimitiveScalar(symbolic()),
        ));
        let mut machine = machine(1, None);
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: PlaceId::new(1).unwrap(),
            kind: StructuralPlaceKind::TrivialAffineLocal {
                declaration_ordinal: 0,
                structural_type: id(1_000_000),
                construction: None,
            },
        });
        module.machines.push(machine);
        assert_eq!(
            integer_width_parameters(&module).unwrap(),
            vec![(MachineId::new(1).unwrap(), vec![ValueId::new(1).unwrap()])]
        );
    }

    #[test]
    fn shared_closed_graphs_remain_empty_and_dangling_edges_are_not_pruned() {
        let mut module = TerminalModule::declarations();
        module.types.structural_types.push(declaration(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            )),
        ));
        for index in 2..=256 {
            module.types.structural_types.push(declaration(
                index,
                StructuralTypeShape::Reference {
                    referent: id(index - 1),
                    access: StructuralAccess::SharedBorrow,
                },
            ));
        }
        module
            .machines
            .extend((1..=512).map(|index| machine(index, Some(id(256)))));
        let result = integer_width_parameters(&module).unwrap();
        assert_eq!(result.len(), 512);
        assert!(result.iter().all(|(_, widths)| widths.is_empty()));
        module.types.structural_types.push(declaration(
            1_000_000,
            StructuralTypeShape::Reference {
                referent: id(2_000_000),
                access: StructuralAccess::SharedBorrow,
            },
        ));
        assert!(integer_width_parameters(&module).is_err());
    }

    #[test]
    fn zero_array_headers_retain_the_width_owner_through_shared_types() {
        let mut module = TerminalModule::declarations();
        module.types.structural_types.push(declaration(
            1_000_000,
            StructuralTypeShape::PrimitiveScalar(symbolic()),
        ));
        module.types.structural_types.push(declaration(
            2_000_000,
            StructuralTypeShape::FixedArray {
                element: id(1_000_000),
                length: terminal_psi::ArrayExtent::Literal(0),
            },
        ));
        module.types.structural_types.push(declaration(
            3_000_000,
            StructuralTypeShape::Reference {
                referent: id(2_000_000),
                access: StructuralAccess::SharedBorrow,
            },
        ));
        module.machines.push(machine(1, Some(id(3_000_000))));
        assert_eq!(
            integer_width_parameters(&module).unwrap()[0].1,
            vec![ValueId::new(1).unwrap()]
        );
        module.machines.push(machine(2, Some(id(3_000_000))));
        assert!(integer_width_parameters(&module).is_err());
    }
}
