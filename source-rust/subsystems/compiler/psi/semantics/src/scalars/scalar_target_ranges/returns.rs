//! Bind an integer return guarantee to the value produced on its own exit.

use super::*;

pub(super) fn collect<'a, 'machine: 'a, 'module: 'a>(
    machine: &'machine TerminalMachine,
    block: &'machine Block,
    owner: Option<ProofDeclarationId>,
    ground_range: &impl Fn() -> GroundRange<'a, 'machine, 'module>,
    ranges: &mut Vec<TargetScalarRange>,
) -> Result<(), &'static str> {
    let terminal_psi::Terminator::Return { edge, value, .. } = block.terminator else {
        return Ok(());
    };
    let terminal_psi::TerminalMachineResult::Scalar(result) = &machine.result else {
        return Ok(());
    };
    if !matches!(result.scalar_type, ScalarType::Integer(_)) {
        return Ok(());
    }
    let formal = ScalarTerm::value(result.id, result.scalar_type);
    let actual = ScalarTerm::value(value, result.scalar_type);
    let point = (block.id, block.operations.len());
    let guards = OnceCell::new();
    for clause in &machine.ensures {
        // The range checks a violation indicator against zero. Multiplying it
        // by the exit's necessary guard indicators excludes inactive exits.
        let (lhs, rhs, comparison, invert) = match &clause.proposition {
            Proposition::Equal(lhs, rhs) => (lhs, rhs, Step::Equal, true),
            Proposition::LessThan(lhs, rhs) => (lhs, rhs, Step::LessThan, true),
            Proposition::LessOrEqual(lhs, rhs) => (rhs, lhs, Step::LessThan, false),
            _ => continue,
        };
        if lhs == rhs || (lhs != &formal && rhs != &formal) {
            continue;
        }
        let mut ground = ground_range();
        // Preserve ordinary proof for results that depend on unknown runtime
        // inputs. Target selection can settle only their closed observations.
        ground.allow_interval_bounds = false;
        // A contract formal is in the entry namespace, so only rebind the
        // declared result. Other operands must already denote closed values.
        let operand = |term: &ScalarTerm, ground: &mut GroundRange<'_, '_, '_>| {
            if term == &formal {
                ground.term(&actual, point, 0)
            } else if matches!(
                term,
                ScalarTerm::Integer { .. } | ScalarTerm::Application { .. }
            ) {
                ground.term(term, point, 0)
            } else {
                None
            }
        };
        if invert {
            ground
                .steps
                .push(Step::Observation(ScalarRangeObservation::Literal(
                    BigInt::from_u64(1),
                )));
        }
        if operand(lhs, &mut ground).is_none() || operand(rhs, &mut ground).is_none() {
            continue;
        }
        if !ground.steps.iter().any(|step| {
            matches!(
                step,
                Step::Observation(ScalarRangeObservation::Application(_))
            )
        }) {
            continue;
        }
        ground.steps.push(comparison);
        if invert {
            ground.steps.push(Step::Subtract);
        }
        let guards = guards.get_or_init(|| {
            ground.guard_indicators(
                block.id,
                ground.branches.get_or_init(|| guards::branches(machine)),
            )
        });
        ground.steps.extend_from_slice(guards);
        ranges.push(TargetScalarRange {
            obligation: clause.obligation,
            return_edge: Some(edge),
            owner: owner.ok_or("target-dependent return has no exact declaration owner")?,
            requirement: ScalarRangeRequirement::Fixed {
                minimum: BigInt::from_u64(0),
                maximum: BigInt::from_u64(0),
            },
            steps: ground.steps,
        });
    }
    Ok(())
}
