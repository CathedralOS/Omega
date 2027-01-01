// Forms architectural proof goals for checked x86-64 CR3, MSR, FX state alignment, and privilege-exit instructions.

use super::refusal;
use crate::control_flow::graph::Graph;
use crate::storage::places;
use language_core::inline_assembly::{
    X86_CANONICAL_HIGH_MIN, X86_CANONICAL_LOW_MAX, X86_CR3_MAX_PHYSICAL_ADDRESS,
    X86_CR3_PAGE_ALIGNMENT_MASK, X86_MSR_IA32_LSTAR, X86_MSR_IA32_STAR, X86_SAFE_TRAP_RFLAGS_MASK,
};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, MachineId, ObligationId, Proposition, ScalarTerm,
    ScalarType, ValueId,
};
use terminal_check_tables::obligations::{AssemblyInstructionCheck, ExecutionSite};
use terminal_check_tables::{Checked, Construct, MachineTables, ProgramPoint, RefusalReason};
use terminal_psi::{
    ControlRegister, OperationKind, PrivilegeExitKind, RegisterAccessEvent, SystemRegister,
    TerminalMachine, Terminator,
};

fn u64_type() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is a supported carrier")
}

fn u32_type() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 32).expect("u32 is a supported carrier")
}

fn u64_lit(value: u64) -> ScalarTerm {
    ScalarTerm::integer(u64_type(), IntegerValue::Unsigned(u128::from(value)))
        .expect("u64 literal fits")
}

fn u32_lit(value: u32) -> ScalarTerm {
    ScalarTerm::integer(u32_type(), IntegerValue::Unsigned(u128::from(value)))
        .expect("u32 literal fits")
}

fn u64_val(id: ValueId) -> ScalarTerm {
    ScalarTerm::value(id, ScalarType::Integer(u64_type()))
}

fn bit_and_u64(left: ScalarTerm, mask: u64) -> ScalarTerm {
    ScalarTerm::IntegerBitwiseAnd {
        scalar_type: u64_type(),
        left: Box::new(left),
        right: Box::new(u64_lit(mask)),
    }
}

fn bit_and_eq(term: ScalarTerm, mask: u64, expected: u64) -> Proposition {
    Proposition::Equal(bit_and_u64(term, mask), u64_lit(expected))
}

fn canonical_lower(term: ScalarTerm) -> Proposition {
    Proposition::LessOrEqual(term, u64_lit(X86_CANONICAL_LOW_MAX))
}

fn canonical_upper(term: ScalarTerm) -> Proposition {
    Proposition::LessOrEqual(u64_lit(X86_CANONICAL_HIGH_MIN), term)
}

fn canonical_address(term: ScalarTerm) -> Proposition {
    Proposition::Disjunction(vec![canonical_lower(term.clone()), canonical_upper(term)])
}

/// Post-facts established by `read_cr3` / `mov reg, cr3`: the architectural CR3
/// value is page-aligned and within the 52-bit physical address space.
pub(crate) fn cr3_read_facts(result: ValueId) -> [Proposition; 2] {
    let term = u64_val(result);
    [
        bit_and_eq(term.clone(), X86_CR3_PAGE_ALIGNMENT_MASK, 0),
        Proposition::LessOrEqual(term, u64_lit(X86_CR3_MAX_PHYSICAL_ADDRESS)),
    ]
}

fn cr3_root_goal(value: ValueId) -> Proposition {
    let term = u64_val(value);
    Proposition::Conjunction(vec![
        bit_and_eq(term.clone(), X86_CR3_PAGE_ALIGNMENT_MASK, 0),
        Proposition::LessOrEqual(term, u64_lit(X86_CR3_MAX_PHYSICAL_ADDRESS)),
    ])
}

fn safe_trap_rflags_goal(rflags: ValueId) -> Proposition {
    let term = u64_val(rflags);
    Proposition::Conjunction(vec![
        bit_and_eq(term.clone(), 2, 2),
        bit_and_eq(term, !X86_SAFE_TRAP_RFLAGS_MASK, 0),
    ])
}

fn iret_selectors_goal(rip: ValueId, cs: ValueId, rsp: ValueId, ss: ValueId) -> Proposition {
    let cs_term = u64_val(cs);
    let ss_term = u64_val(ss);
    let ring0 = Proposition::Conjunction(vec![
        Proposition::LessOrEqual(cs_term.clone(), u64_lit(0xffff)),
        bit_and_eq(cs_term.clone(), 7, 0),
        Proposition::LessOrEqual(u64_lit(8), cs_term.clone()),
        Proposition::LessOrEqual(ss_term.clone(), u64_lit(0xffff)),
        bit_and_eq(ss_term.clone(), 7, 0),
    ]);
    let ring3 = Proposition::Conjunction(vec![
        Proposition::LessOrEqual(cs_term.clone(), u64_lit(0xffff)),
        bit_and_eq(cs_term.clone(), 7, 3),
        Proposition::LessOrEqual(u64_lit(11), cs_term),
        Proposition::LessOrEqual(ss_term.clone(), u64_lit(0xffff)),
        bit_and_eq(ss_term.clone(), 7, 3),
        Proposition::LessOrEqual(u64_lit(11), ss_term),
        canonical_lower(u64_val(rip)),
        canonical_lower(u64_val(rsp)),
    ]);
    Proposition::Disjunction(vec![ring0, ring3])
}

fn star_msr_value_goal(star: ScalarTerm) -> Proposition {
    // Kernel CS (bits 47..32): non-null Ring-0 GDT selector.
    // SYSRET base (bits 63..48): GDT selector base that does not wrap at +16.
    Proposition::Conjunction(vec![
        bit_and_eq(star.clone(), 0x0000_0007_0000_0000, 0),
        Proposition::LessOrEqual(
            u64_lit(0x0000_0008_0000_0000),
            bit_and_u64(star.clone(), 0x0000_fff8_0000_0000),
        ),
        bit_and_eq(star.clone(), 0x0004_0000_0000_0000, 0),
        Proposition::LessOrEqual(
            bit_and_u64(star, 0xffff_0000_0000_0000),
            u64_lit(0xffef_0000_0000_0000),
        ),
    ])
}

fn lstar_msr_value_goal(lstar: ScalarTerm) -> Proposition {
    Proposition::Conjunction(vec![
        Proposition::LessOrEqual(u64_lit(1), lstar.clone()),
        canonical_address(lstar),
    ])
}

/// Resolves a u32 constant value for an MSR index term if it is a literal or
/// equated to a literal by a chain of dominating equality facts.
fn known_u32_constant(
    term: &ScalarTerm,
    graph: &Graph,
    tables: &MachineTables,
    at: ProgramPoint,
) -> Option<u32> {
    fn collect_equalities(proposition: &Proposition, equalities: &mut Vec<(ValueId, ScalarTerm)>) {
        match proposition {
            Proposition::Equal(left, right) => {
                if let ScalarTerm::Value { id, .. } = left {
                    equalities.push((*id, right.clone()));
                }
                if let ScalarTerm::Value { id, .. } = right {
                    equalities.push((*id, left.clone()));
                }
            }
            Proposition::Conjunction(parts) => {
                for part in parts {
                    collect_equalities(part, equalities);
                }
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {}
        }
    }

    match term {
        ScalarTerm::Integer {
            value: IntegerValue::Unsigned(unsigned_value),
            ..
        } => u32::try_from(*unsigned_value).ok(),
        ScalarTerm::Value { id, .. } => {
            let mut equalities = Vec::new();
            for (_, row) in tables.knowledge.iter() {
                if !graph.dominates(row.available_from, at).unwrap_or(false) {
                    continue;
                }
                let Some(proposition) = tables.propositions.get(row.proposition) else {
                    continue;
                };
                collect_equalities(&proposition, &mut equalities);
            }
            let mut visited = vec![*id];
            let mut cursor = 0;
            while cursor < visited.len() {
                let current = visited[cursor];
                cursor += 1;
                for (lhs, rhs) in &equalities {
                    if *lhs != current {
                        continue;
                    }
                    match rhs {
                        ScalarTerm::Integer {
                            value: IntegerValue::Unsigned(unsigned_value),
                            ..
                        } => return u32::try_from(*unsigned_value).ok(),
                        ScalarTerm::Value { id: next, .. } if !visited.contains(next) => {
                            visited.push(*next);
                        }
                        ScalarTerm::DeclarationApplication { .. }
                        | ScalarTerm::Application { .. }
                        | ScalarTerm::StructuralRead { .. }
                        | ScalarTerm::IeeeFloatLiteral(_)
                        | ScalarTerm::Value { .. }
                        | ScalarTerm::BooleanField { .. }
                        | ScalarTerm::IntegerField { .. }
                        | ScalarTerm::IeeeFloatField { .. }
                        | ScalarTerm::ViewExtent { .. }
                        | ScalarTerm::Boolean(_)
                        | ScalarTerm::BooleanNot { .. }
                        | ScalarTerm::BooleanEqual { .. }
                        | ScalarTerm::IntegerEqual { .. }
                        | ScalarTerm::IntegerLessThan { .. }
                        | ScalarTerm::IntegerLessOrEqual { .. }
                        | ScalarTerm::IntegerBitwiseAnd { .. }
                        | ScalarTerm::IntegerBitwiseNot { .. }
                        | ScalarTerm::IntegerWiden { .. }
                        | ScalarTerm::IntegerExactCast { .. }
                        | ScalarTerm::IntegerBitwiseOr { .. }
                        | ScalarTerm::IntegerBitwiseXor { .. }
                        | ScalarTerm::WrappingIntegerShiftLeft { .. }
                        | ScalarTerm::WrappingIntegerShiftRight { .. }
                        | ScalarTerm::ExactIntegerShiftLeft { .. }
                        | ScalarTerm::ExactIntegerShiftRight { .. }
                        | ScalarTerm::ExactIntegerAdd { .. }
                        | ScalarTerm::ExactIntegerSubtract { .. }
                        | ScalarTerm::ExactIntegerMultiply { .. }
                        | ScalarTerm::ExactIntegerDivide { .. }
                        | ScalarTerm::ExactIntegerRemainder { .. }
                        | ScalarTerm::WrappingIntegerDivide { .. }
                        | ScalarTerm::WrappingIntegerRemainder { .. }
                        | ScalarTerm::SaturatingIntegerDivide { .. }
                        | ScalarTerm::SaturatingIntegerRemainder { .. }
                        | ScalarTerm::Integer { .. }
                        | ScalarTerm::WrappingIntegerAdd { .. }
                        | ScalarTerm::SaturatingIntegerAdd { .. }
                        | ScalarTerm::WrappingIntegerSubtract { .. }
                        | ScalarTerm::SaturatingIntegerSubtract { .. }
                        | ScalarTerm::WrappingIntegerMultiply { .. }
                        | ScalarTerm::SaturatingIntegerMultiply { .. }
                        | ScalarTerm::ByteSequencePredicate { .. }
                        | ScalarTerm::WideInteger { .. }
                        | ScalarTerm::IeeeFloatBits { .. } => {}
                    }
                }
            }
            None
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

fn collect_msr_writes(proposition: &Proposition, out: &mut Vec<(ScalarTerm, ScalarTerm)>) {
    match proposition {
        Proposition::ModelSpecificWritten { index, value } => {
            out.push((index.clone(), value.clone()));
        }
        Proposition::Conjunction(parts) => {
            for part in parts {
                collect_msr_writes(part, out);
            }
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. } => {}
    }
}

/// Finds the latest unshadowed dominating MSR write (`ModelSpecificWritten`
/// numeric fact or sealed `ModelSpecificEntryWrite` operation) for
/// `target_msr` at `at` and forms the goal proving both MSR index equality and
/// the architectural value invariant.
fn sysret_msr_goal(
    lowered: &TerminalMachine,
    graph: &Graph,
    tables: &MachineTables,
    at: ProgramPoint,
    target_msr: u32,
    value_goal: fn(ScalarTerm) -> Proposition,
) -> Proposition {
    enum MsrWriteValue {
        Numeric(ScalarTerm),
        SealedEntry,
    }

    // Collect all ModelSpecificWritten facts and sealed entry-stub MSR writes
    // with their program points.
    let mut writes: Vec<(ProgramPoint, ScalarTerm, MsrWriteValue)> = Vec::new();
    for (_, row) in tables.knowledge.iter() {
        let Some(proposition) = tables.propositions.get(row.proposition) else {
            continue;
        };
        let mut pairs = Vec::new();
        collect_msr_writes(&proposition, &mut pairs);
        for (index, value) in pairs {
            writes.push((row.available_from, index, MsrWriteValue::Numeric(value)));
        }
    }
    let u32_ty = u32_type();
    for operation in lowered.operations() {
        if let OperationKind::RegisterAccess {
            event: RegisterAccessEvent::ModelSpecificEntryWrite { index, .. },
            ..
        } = operation.kind
        {
            writes.push((
                ProgramPoint::AfterOperation(operation.id),
                ScalarTerm::value(index, ScalarType::Integer(u32_ty)),
                MsrWriteValue::SealedEntry,
            ));
        }
    }

    // Find dominating writes that could apply to `target_msr`, keeping only
    // those not shadowed by any strictly later write (either to `target_msr`
    // or to an unknown MSR index).
    let mut best: Option<(ProgramPoint, &ScalarTerm, &MsrWriteValue)> = None;
    for (point, index, value) in &writes {
        let point = *point;
        if !graph.dominates(point, at).unwrap_or(false) {
            continue;
        }
        let known_index = known_u32_constant(index, graph, tables, at);
        if known_index.is_some_and(|known| known != target_msr) {
            continue;
        }
        // Check whether any other write that can execute after `point` and
        // reach `at` may overwrite `target_msr`.
        let shadowed = writes.iter().any(|(other_point, other_index, _)| {
            let other_point = *other_point;
            if other_point == point {
                return false;
            }
            if known_u32_constant(other_index, graph, tables, at)
                .is_some_and(|known| known != target_msr)
            {
                return false;
            }
            // If `point` dominates `other_point`, `other_point` is strictly later.
            // If `other_point` does not dominate `point` and can reach `at`, it
            // could overwrite `target_msr` along some path after `point`.
            graph.dominates(point, other_point).unwrap_or(false)
                && graph.dominates(other_point, at).unwrap_or(false)
        });
        if shadowed {
            continue;
        }
        match best {
            None => best = Some((point, index, value)),
            Some((prev_point, _, _)) => {
                if graph.dominates(prev_point, point).unwrap_or(false) {
                    best = Some((point, index, value));
                }
            }
        }
    }

    // Also reject if any non-dominating write on a path to `at` could clobber
    // `target_msr` after `best`.
    let Some((best_point, index, value)) = best else {
        return Proposition::Equal(u32_lit(0), u32_lit(target_msr));
    };
    let clobbered_on_side_path = writes.iter().any(|(other_point, other_index, _)| {
        let other_point = *other_point;
        if other_point == best_point {
            return false;
        }
        if known_u32_constant(other_index, graph, tables, at)
            .is_some_and(|known| known != target_msr)
        {
            return false;
        }
        // Any write that is NOT dominating `best_point` and is NOT already
        // accounted for as `best_point` itself may execute after `best_point`.
        !graph.dominates(other_point, best_point).unwrap_or(false)
            && graph.dominates(best_point, other_point).unwrap_or(false)
    });
    if clobbered_on_side_path {
        return Proposition::Equal(u32_lit(0), u32_lit(target_msr));
    }

    match value {
        MsrWriteValue::Numeric(value) => Proposition::Conjunction(vec![
            Proposition::Equal(index.clone(), u32_lit(target_msr)),
            value_goal(value.clone()),
        ]),
        MsrWriteValue::SealedEntry => {
            if target_msr == X86_MSR_IA32_LSTAR {
                // A compiler-sealed entry-stub identity always materializes to
                // a non-zero canonical `.text` entry address in the image.
                Proposition::Equal(index.clone(), u32_lit(target_msr))
            } else {
                Proposition::Equal(u32_lit(0), u32_lit(target_msr))
            }
        }
    }
}

pub(crate) fn goal<'a>(
    lowered: &TerminalMachine,
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
    id: MachineId,
    obligation: ObligationId,
    site: ExecutionSite,
    check: AssemblyInstructionCheck,
    tables: &MachineTables,
) -> Checked<Proposition> {
    let concerns = Construct::Obligation(obligation);
    match (site, check) {
        (ExecutionSite::Operation(operation), AssemblyInstructionCheck::Cr3RootAddress) => {
            let Some(operation_row) = lowered.operation(operation) else {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "CR3 obligation names no operation",
                ));
            };
            let OperationKind::RegisterAccess {
                event:
                    RegisterAccessEvent::Write {
                        register: SystemRegister::Control(ControlRegister::Cr3),
                        value,
                    },
                ..
            } = operation_row.kind
            else {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "CR3 obligation does not name a CR3 write operation",
                ));
            };
            Ok(cr3_root_goal(value))
        }
        (ExecutionSite::Operation(operation), AssemblyInstructionCheck::MsrSealedEntryIndex) => {
            let Some(operation_row) = lowered.operation(operation) else {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "sealed MSR entry obligation names no operation",
                ));
            };
            let OperationKind::RegisterAccess {
                event: RegisterAccessEvent::ModelSpecificEntryWrite { index, .. },
                ..
            } = operation_row.kind
            else {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "sealed MSR entry obligation does not name a sealed MSR entry write operation",
                ));
            };
            Ok(Proposition::Equal(
                ScalarTerm::value(index, ScalarType::Integer(u32_type())),
                u32_lit(X86_MSR_IA32_LSTAR),
            ))
        }
        (ExecutionSite::Operation(operation), AssemblyInstructionCheck::FxStateBufferAlignment) => {
            storage.fx_state_buffer_alignment_goal(references, tables, operation, concerns)
        }
        (ExecutionSite::Block(block_id), check) => {
            let Some(block) = lowered.block(&block_id) else {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "privilege-exit obligation names no block",
                ));
            };
            let Terminator::PrivilegeExit { kind, operands, .. } = &block.terminator else {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "privilege-exit obligation does not name a privilege-exit terminator",
                ));
            };
            let at = tables
                .obligations
                .get(obligation)
                .map(|row| row.created_at)
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "privilege-exit obligation lost its creation point",
                    )
                })?;
            match (kind, check) {
                (
                    PrivilegeExitKind::InterruptReturn
                    | PrivilegeExitKind::InterruptReturnFullContext,
                    AssemblyInstructionCheck::IretCanonicalRip,
                ) if operands.len() == 5 => Ok(canonical_address(u64_val(operands[0]))),
                (
                    PrivilegeExitKind::InterruptReturn
                    | PrivilegeExitKind::InterruptReturnFullContext,
                    AssemblyInstructionCheck::IretCanonicalRsp,
                ) if operands.len() == 5 => Ok(canonical_address(u64_val(operands[3]))),
                (
                    PrivilegeExitKind::InterruptReturn
                    | PrivilegeExitKind::InterruptReturnFullContext,
                    AssemblyInstructionCheck::IretSelectors,
                ) if operands.len() == 5 => Ok(iret_selectors_goal(
                    operands[0],
                    operands[1],
                    operands[3],
                    operands[4],
                )),
                (
                    PrivilegeExitKind::InterruptReturn
                    | PrivilegeExitKind::InterruptReturnFullContext,
                    AssemblyInstructionCheck::TrapSafeRflags,
                ) if operands.len() == 5 => Ok(safe_trap_rflags_goal(operands[2])),
                (
                    PrivilegeExitKind::SystemReturn | PrivilegeExitKind::SystemReturnFullContext,
                    AssemblyInstructionCheck::SysretCanonicalUserRip,
                ) if operands.len() == kind.input_count() => {
                    Ok(canonical_lower(u64_val(operands[0])))
                }
                (
                    PrivilegeExitKind::SystemReturnFullContext,
                    AssemblyInstructionCheck::SysretCanonicalUserRsp,
                ) if operands.len() == 3 => Ok(canonical_lower(u64_val(operands[2]))),
                (
                    PrivilegeExitKind::SystemReturn | PrivilegeExitKind::SystemReturnFullContext,
                    AssemblyInstructionCheck::TrapSafeRflags,
                ) if operands.len() == kind.input_count() => Ok(safe_trap_rflags_goal(operands[1])),
                (
                    PrivilegeExitKind::SystemReturn | PrivilegeExitKind::SystemReturnFullContext,
                    AssemblyInstructionCheck::SysretStarConfiguration,
                ) if operands.len() == kind.input_count() => Ok(sysret_msr_goal(
                    lowered,
                    storage.graph(),
                    tables,
                    at,
                    X86_MSR_IA32_STAR,
                    star_msr_value_goal,
                )),
                (
                    PrivilegeExitKind::SystemReturn | PrivilegeExitKind::SystemReturnFullContext,
                    AssemblyInstructionCheck::SysretLstarConfiguration,
                ) if operands.len() == kind.input_count() => Ok(sysret_msr_goal(
                    lowered,
                    storage.graph(),
                    tables,
                    at,
                    X86_MSR_IA32_LSTAR,
                    lstar_msr_value_goal,
                )),
                _ => Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "privilege-exit obligation disagrees with its terminator kind or operand count",
                )),
            }
        }
        _ => Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "assembly instruction obligation disagrees with its site",
        )),
    }
}
