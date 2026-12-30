// Validates copy-and-materialize-only `aegraph` rewrites against the concrete
// register model in `byte_replay/correspondence/CopyKernel.lean` before committing.
use super::{
    EmitRows, RegisterOperandAccess, SelectedInstruction, SelectedInstructionKind,
    integer_value_to_u64,
};

const INLINE_DESTINATIONS: usize = 16;
const SOURCE_NONE: u8 = 0;
const SOURCE_INPUT: u8 = 1;
const SOURCE_LITERAL: u8 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
    Input(u32),
    Literal(u64),
}

// Keeps `Destination` at 32 bytes (asserted in tests) by packing `Option<Source>`
// into a u8 tag + u64 payload instead of two `Option<Source>` enums.
#[derive(Clone, Copy, Default)]
struct Destination {
    orig_value: u64, // Encoded `Source` payload from `before` (vreg ID or literal word).
    repl_value: u64, // Encoded `Source` payload from `after`.
    register: u32,   // Destination virtual register ID; table is sorted by this key.
    external_uses: u32, // Starts as `total_uses[register]`; decremented for each internal read in `before`.
    orig_kind: u8,      // `SOURCE_NONE` / `SOURCE_INPUT` / `SOURCE_LITERAL` for `orig_value`.
    repl_kind: u8,      // `SOURCE_NONE` / `SOURCE_INPUT` / `SOURCE_LITERAL` for `repl_value`.
}

impl Destination {
    #[inline]
    fn decode_source(kind: u8, value: u64) -> Option<Source> {
        match kind {
            SOURCE_INPUT => Some(Source::Input(value as u32)),
            SOURCE_LITERAL => Some(Source::Literal(value)),
            _ => None,
        }
    }

    #[inline]
    fn encode_source(source: Source) -> (u8, u64) {
        match source {
            Source::Input(register) => (SOURCE_INPUT, u64::from(register)),
            Source::Literal(word) => (SOURCE_LITERAL, word),
        }
    }

    #[inline]
    fn original(&self) -> Option<Source> {
        Self::decode_source(self.orig_kind, self.orig_value)
    }

    #[inline]
    fn replacement(&self) -> Option<Source> {
        Self::decode_source(self.repl_kind, self.repl_value)
    }

    #[inline]
    fn set_original(&mut self, source: Source) -> bool {
        if self.orig_kind != SOURCE_NONE {
            return false;
        }
        let (kind, value) = Self::encode_source(source);
        self.orig_kind = kind;
        self.orig_value = value;
        true
    }

    #[inline]
    fn set_replacement(&mut self, source: Source) -> bool {
        if self.repl_kind != SOURCE_NONE {
            return false;
        }
        let (kind, value) = Self::encode_source(source);
        self.repl_kind = kind;
        self.repl_value = value;
        true
    }
}

enum DestinationBuf {
    Inline {
        len: usize,
        slots: [Destination; INLINE_DESTINATIONS],
    },
    Heap(Vec<Destination>),
}

impl DestinationBuf {
    #[inline]
    fn with_capacity(count: usize) -> Self {
        if count <= INLINE_DESTINATIONS {
            Self::Inline {
                len: 0,
                slots: [Destination::default(); INLINE_DESTINATIONS],
            }
        } else {
            Self::Heap(Vec::with_capacity(count))
        }
    }

    #[inline]
    fn push(&mut self, entry: Destination) {
        match self {
            Self::Inline { len, slots } => {
                slots[*len] = entry;
                *len += 1;
            }
            Self::Heap(vec) => vec.push(entry),
        }
    }

    #[inline]
    fn as_mut_slice(&mut self) -> &mut [Destination] {
        match self {
            Self::Inline { len, slots } => &mut slots[..*len],
            Self::Heap(vec) => vec.as_mut_slice(),
        }
    }
}

fn decode(instruction: &SelectedInstruction, rows: &EmitRows<'_>) -> Option<(u32, Source)> {
    if !instruction.implicit_uses.is_empty()
        || !instruction.implicit_defs.is_empty()
        || !instruction.clobbers.is_empty()
        || !instruction.provenance.edges_slice().is_empty()
    {
        return None;
    }
    let (key, constraint, source) = match (&instruction.kind, instruction.operands.as_slice()) {
        (SelectedInstructionKind::CopyI64, [input, _]) => (
            rows.copy_key,
            rows.copy_row,
            Source::Input(input.virtual_register.0),
        ),
        (SelectedInstructionKind::MaterializeI64 { value }, [_]) => (
            rows.mat_key,
            rows.mat_row,
            Source::Literal(integer_value_to_u64(value.into_integer_value())?),
        ),
        _ => return None,
    };
    if instruction.constraint != key
        || !constraint.implicit_uses.is_empty()
        || !constraint.implicit_defs.is_empty()
        || !constraint.clobbers.is_empty()
        || instruction.operands.len() != constraint.operands.len()
    {
        return None;
    }
    for (position, (operand, spec)) in instruction
        .operands
        .iter()
        .zip(&constraint.operands)
        .enumerate()
    {
        let access = if position + 1 == instruction.operands.len() {
            RegisterOperandAccess::Def
        } else {
            RegisterOperandAccess::Use
        };
        if operand.operand != spec.operand
            || operand.access != access
            || spec.access != access
            || operand.class != spec.class
            || operand.fixed_view.is_some()
            || operand.tied_to.is_some()
            || operand.early_clobber != spec.early_clobber
        {
            return None;
        }
    }
    Some((instruction.operands.last()?.virtual_register.0, source))
}

#[inline]
fn index(destinations: &[Destination], register: u32) -> Option<usize> {
    destinations
        .binary_search_by_key(&register, |entry| entry.register)
        .ok()
}

/// A mixed region is outside this check. A copy-only input always goes
/// through it, including deletion, lookback trials and unexpected outputs.
pub(super) fn check(
    before: &[SelectedInstruction],
    after: &[SelectedInstruction],
    total_uses: &[u32],
    known_constants: &[Option<u64>],
    rows: &EmitRows<'_>,
) -> Option<()> {
    if !before.iter().all(|row| {
        matches!(
            row.kind,
            SelectedInstructionKind::CopyI64 | SelectedInstructionKind::MaterializeI64 { .. }
        )
    }) {
        return Some(());
    }

    // Size the index to this region, not the function's register space, keeping
    // small regions inline on the stack with zero heap allocations.
    let mut storage = DestinationBuf::with_capacity(before.len());
    let mut strictly_sorted = true;
    let mut prev_register = 0u32;
    for (instruction_index, instruction) in before.iter().enumerate() {
        let register = instruction.operands.last()?.virtual_register.0;
        let external_uses = *total_uses.get(register as usize)?;
        if external_uses == u32::MAX {
            return None;
        }
        if instruction_index > 0 && register <= prev_register {
            strictly_sorted = false;
        }
        prev_register = register;
        storage.push(Destination {
            orig_value: 0,
            repl_value: 0,
            register,
            external_uses,
            orig_kind: SOURCE_NONE,
            repl_kind: SOURCE_NONE,
        });
    }
    let destinations = storage.as_mut_slice();
    if !strictly_sorted {
        destinations.sort_unstable_by_key(|entry| entry.register);
        if destinations
            .windows(2)
            .any(|pair| pair[0].register == pair[1].register)
        {
            return None;
        }
    }

    // Evaluate forward in definition order. Each original register has a
    // unique definition by region admission. Reject forward references,
    // repeated writes and fresh destinations rather than assuming SSA.
    for (program, original) in [(before, true), (after, false)] {
        for instruction in program {
            let (register, mut source) = decode(instruction, rows)?;
            if let Source::Input(input) = source {
                total_uses.get(input as usize)?;
                if let Some(position) = index(destinations, input) {
                    let entry = &mut destinations[position];
                    source = if original {
                        entry.external_uses = entry.external_uses.checked_sub(1)?;
                        entry.original()?
                    } else {
                        entry.replacement()?
                    };
                }
            }
            let position = index(destinations, register)?;
            let entry = &mut destinations[position];
            let recorded = if original {
                entry.set_original(source)
            } else {
                entry.set_replacement(source)
            };
            if !recorded {
                return None;
            }
        }
    }
    // CopyKernel.minimal: every visible destination needs one write,
    // and no private destination may consume one.
    destinations
        .iter()
        .all(|entry| {
            let orig = entry.original();
            let repl = entry.replacement();
            orig.is_some()
                && if entry.external_uses == 0 {
                    repl.is_none()
                } else {
                    match (orig, repl) {
                        (Some(Source::Input(input)), Some(Source::Literal(word))) => {
                            known_constants.get(input as usize) == Some(&Some(word))
                        }
                        _ => orig == repl,
                    }
                }
        })
        .then_some(())
}

#[cfg(test)]
mod tests {
    use super::super::{
        ENode, IntegerValue, SelectedInstructionId, VirtualRegisterId, optimize_function_aegraph,
        tests::build_single_block_fn,
    };
    use super::{
        EmitRows, RegisterOperandAccess, SelectedInstruction, SelectedInstructionKind, decode,
    };
    use register_environment::baseline_target_register_environment;
    use std::fmt::Write as _;
    use target::NativeTarget;

    fn check(
        before: &[SelectedInstruction],
        after: &[SelectedInstruction],
        census: &[u32],
        rows: &EmitRows<'_>,
    ) -> Option<()> {
        super::check(before, after, census, &[], rows)
    }

    fn copy(rows: &EmitRows<'_>, input: u32, destination: u32) -> SelectedInstruction {
        rows.build_copy(
            VirtualRegisterId(input),
            VirtualRegisterId(destination),
            SelectedInstructionId(destination - 2),
            Default::default(),
        )
    }

    // Encode the actual operands independently of the production decoder.
    fn program(instructions: &[SelectedInstruction]) -> String {
        let mut terms = Vec::new();
        for instruction in instructions {
            let term = match (&instruction.kind, instruction.operands.as_slice()) {
                (SelectedInstructionKind::CopyI64, [input, output]) => format!(
                    "⟨{},.input {}⟩",
                    output.virtual_register.0, input.virtual_register.0
                ),
                (
                    SelectedInstructionKind::MaterializeI64 {
                        value: packed_value,
                    },
                    [output],
                ) if let IntegerValue::Unsigned(word) = packed_value.into_integer_value() => {
                    format!("⟨{},.literal {word}⟩", output.virtual_register.0)
                }
                _ => panic!("unexpected copy program"),
            };
            terms.push(term);
        }
        format!("[{}]", terms.join(","))
    }

    #[test]
    fn selected_copy_programs_match_the_kernel() {
        let mut certificates =
            String::from(include_str!("byte_replay/correspondence/CopyKernel.lean"));
        certificates.push_str("\nopen CopyKernel\n");
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let keys = environment.selected_keys();
            let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
            let literal = |word, destination| {
                rows.build_instruction(
                    ENode::Const(word),
                    VirtualRegisterId(destination),
                    SelectedInstructionId(destination - 2),
                    Default::default(),
                    |_| None,
                )
                .unwrap()
            };
            for first in [
                copy(&rows, 0, 2),
                copy(&rows, 1, 2),
                literal(0, 2),
                literal(u64::MAX, 2),
            ] {
                let before = vec![first, copy(&rows, 2, 3)];
                for live in [true, false] {
                    let result = if live { 3 } else { 0 };
                    let dead = if live { "[2]" } else { "[2,3]" };
                    let census = [1, 1, 1, u32::from(live)];
                    let (mut function, environment, keys, class) = build_single_block_fn(
                        target,
                        2,
                        2,
                        before.clone(),
                        VirtualRegisterId(result),
                    );
                    assert!(optimize_function_aegraph(
                        &mut function,
                        &environment,
                        &keys,
                        class,
                        None
                    ));
                    selected_instructions::verify_selected_function_invariants(&function).unwrap();
                    let after = &function.blocks[0].instructions;
                    assert_eq!(after.len(), usize::from(live));
                    check(&before, after, &census, &rows).unwrap();
                    if live {
                        assert_eq!(
                            decode(&before[0], &rows).unwrap().1,
                            decode(&after[0], &rows).unwrap().1
                        );
                        assert_eq!(
                            after[0].operands.last().unwrap().virtual_register,
                            VirtualRegisterId(3)
                        );
                    }
                    let original = program(&before);
                    writeln!(certificates, "example : Optimal {original} {} {dead} := optimal _ _ _ (by decide +kernel)", program(after)).unwrap();
                    for proposal in [
                        vec![],
                        vec![copy(&rows, 0, 3)],
                        vec![copy(&rows, 1, 3)],
                        vec![copy(&rows, 0, 2)],
                        vec![copy(&rows, 1, 3), copy(&rows, 0, 3)],
                        vec![literal(0, 3)],
                        vec![literal(u64::MAX, 3)],
                    ] {
                        let accepted = check(&before, &proposal, &census, &rows).is_some();
                        writeln!(certificates, "example : minimal {original} {} {dead} = {accepted} := by decide +kernel", program(&proposal)).unwrap();
                    }
                }
            }
        }
        if std::env::var_os("OMEGA_DAG_REQUIRE_LEAN").is_some() {
            use std::io::Write as _;
            use std::process::{Command, Stdio};
            let mut child = Command::new("lean")
                .args(["-j1", "-DwarningAsError=true", "--stdin"])
                .stdin(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(certificates.as_bytes())
                .unwrap();
            assert!(child.wait().unwrap().success());
        }
    }

    #[test]
    fn rejects_wrong_effects_and_unjustified_deletion() {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let before = [copy(&rows, 0, 2), copy(&rows, 2, 3)];
        let census = [1, 0, 1, 1, 0];
        let good = copy(&rows, 0, 3);
        for invalid in [
            vec![],
            vec![copy(&rows, 1, 3)],
            vec![copy(&rows, 2, 3)],
            vec![good.clone(), copy(&rows, 1, 4)],
            before.to_vec(),
        ] {
            assert!(check(&before, &invalid, &census, &rows).is_none());
        }
        for wrong in [[1, 0, 0, 1], [1, 0, 2, 1], [1, 0, u32::MAX, 1]] {
            assert!(check(&before, std::slice::from_ref(&good), &wrong, &rows).is_none());
        }
        // A malformed original row must prevent both nonempty and empty
        // installation through the real optimizer, even on a byte win.
        let mut malformed = before.clone();
        malformed[0].constraint = keys.materialize_i64;
        for result in [0, 3] {
            let (mut function, environment, keys, class) =
                build_single_block_fn(target, 2, 2, malformed.to_vec(), VirtualRegisterId(result));
            assert!(!optimize_function_aegraph(
                &mut function,
                &environment,
                &keys,
                class,
                None
            ));
            assert_eq!(function.blocks[0].instructions, malformed);
        }
        let constant = rows
            .build_instruction(
                ENode::Const(7),
                VirtualRegisterId(3),
                SelectedInstructionId(1),
                Default::default(),
                |_| None,
            )
            .unwrap();
        for fact in [None, Some(6), Some(7)] {
            assert_eq!(
                super::check(
                    &before,
                    std::slice::from_ref(&constant),
                    &census,
                    &[fact],
                    &rows
                )
                .is_some(),
                fact == Some(7)
            );
        }
        let mut invalid = good.clone();
        invalid.kind = SelectedInstructionKind::BitwiseNotI64;
        assert!(check(&before, &[invalid], &census, &rows).is_none());
        let mut invalid = good.clone();
        invalid.constraint = keys.materialize_i64;
        assert!(check(&before, &[invalid], &census, &rows).is_none());
        let mut invalid = good;
        invalid.operands[0].access = RegisterOperandAccess::Def;
        assert!(check(&before, &[invalid], &census, &rows).is_none());
        check(&before, &before, &[1, 0, 2, 1], &rows).unwrap();
    }

    #[test]
    fn compact_destination_layout_and_80_register_chain() {
        assert_eq!(std::mem::size_of::<super::Destination>(), 32);
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();

        // 80-register copy chain (> INLINE_DESTINATIONS = 16) in non-ascending register IDs:
        // r0 -> r81 -> r80 -> ... -> r2 (only r2 externally visible).
        let mut before = Vec::with_capacity(80);
        let mut census = vec![0u32; 82];
        census[0] = 1;
        before.push(copy(&rows, 0, 81));
        census[81] = 1;
        for register in (2u32..=80).rev() {
            before.push(copy(&rows, register + 1, register));
            census[register as usize] = 1;
        }
        let collapsed = [copy(&rows, 0, 2)];
        check(&before, &collapsed, &census, &rows).unwrap();

        // Extra dead private write must be rejected.
        let extra_dead = [copy(&rows, 0, 81), copy(&rows, 81, 2)];
        assert!(check(&before, &extra_dead, &census, &rows).is_none());

        // Duplicate destination register in `before` fails closed immediately after sorting.
        let mut dup_before = before.clone();
        dup_before[79] = copy(&rows, 0, 81);
        assert!(check(&dup_before, &collapsed, &census, &rows).is_none());
    }
}
