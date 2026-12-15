//! Check concrete selected rows before committing a proposed rewrite.
//! Keep symbolic inputs distinct even if saturation knows extra facts.
//! See byte_replay/correspondence/CopyKernel.lean for the register model.
use super::{
    EmitRows, RegisterOperandAccess, SelectedInstruction, SelectedInstructionKind,
    integer_value_to_u64,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
    Input(u32),
    Literal(u64),
}

struct Destination {
    register: u32,
    external_uses: u32,
    original: Option<Source>,
    replacement: Option<Source>,
}

#[allow(clippy::wildcard_enum_match_arm)]
fn decode(instruction: &SelectedInstruction, rows: &EmitRows<'_>) -> Option<(u32, Source)> {
    if !instruction.implicit_uses.is_empty()
        || !instruction.implicit_defs.is_empty()
        || !instruction.clobbers.is_empty()
        || !instruction.provenance.edges.is_empty()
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
            Source::Literal(integer_value_to_u64(*value)?),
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

    // Size the index to this region, not the function's register space.
    let mut destinations = Vec::with_capacity(before.len());
    for instruction in before {
        let register = instruction.operands.last()?.virtual_register.0;
        let external_uses = *total_uses.get(register as usize)?;
        if external_uses == u32::MAX {
            return None;
        }
        destinations.push(Destination {
            register,
            external_uses,
            original: None,
            replacement: None,
        });
    }
    destinations.sort_unstable_by_key(|entry| entry.register);

    // Evaluate forward in definition order. Each original register has a
    // unique definition by region admission. Reject forward references,
    // repeated writes and fresh destinations rather than assuming SSA.
    for (program, original) in [(before, true), (after, false)] {
        for instruction in program {
            let (register, mut source) = decode(instruction, rows)?;
            if let Source::Input(input) = source {
                total_uses.get(input as usize)?;
                if let Some(position) = index(&destinations, input) {
                    let entry = &mut destinations[position];
                    source = if original {
                        entry.external_uses = entry.external_uses.checked_sub(1)?;
                        entry.original?
                    } else {
                        entry.replacement?
                    };
                }
            }
            let position = index(&destinations, register)?;
            let entry = &mut destinations[position];
            let slot = if original {
                &mut entry.original
            } else {
                &mut entry.replacement
            };
            if slot.replace(source).is_some() {
                return None;
            }
        }
    }
    // CopyKernel.minimal: every visible destination needs one write,
    // and no private destination may consume one.
    destinations
        .iter()
        .all(|entry| {
            entry.original.is_some()
                && if entry.external_uses == 0 {
                    entry.replacement.is_none()
                } else {
                    match (entry.original, entry.replacement) {
                        (Some(Source::Input(input)), Some(Source::Literal(word))) => {
                            known_constants.get(input as usize) == Some(&Some(word))
                        }
                        _ => entry.original == entry.replacement,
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
                        value: IntegerValue::Unsigned(word),
                    },
                    [output],
                ) => format!("⟨{},.literal {word}⟩", output.virtual_register.0),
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
}
