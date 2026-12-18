// Support module for `literal_fold::compute`: filters enabled pair rules
// against the target's register constraints and machine effect declarations,
// building the `AdmittedPairs` lookup table used during action derivation.

use register_model::{
    PreparedRegisterConstraintCatalog, RegisterConstraintKey, RegisterInstructionConstraint,
    RegisterOperandAccess, TargetRegisterEnvironmentConstraintKeys,
};
use selected_instructions::{
    MachineEffectDeclaration, PreparedMachineEffectCatalog, SelectedInstructionKind,
};

use crate::selected_rewrites::rewrites::enabled_pair_rules_by_optimization;
use crate::selected_rewrites::rewrites::operand_probes::effect_declaration;
use crate::selected_rewrites::{
    LiteralFoldError, LiteralFoldPolicy, PairResultDisposition, SelectedInstructionPairRule,
};

pub(crate) struct AdmittedPair<'a> {
    pub(crate) rule: SelectedInstructionPairRule,
    pub(crate) row: &'a RegisterInstructionConstraint, // Validated immediate/rewritten constraint row for `rule.rewritten()`.
    pub(crate) declaration: &'a MachineEffectDeclaration, // Target effect declaration for `(rule.rewritten(), row.key)`.
}

pub(crate) struct AdmittedPairs<'a> {
    pairs: Vec<AdmittedPair<'a>>,
    pub(crate) catalog: &'a PreparedMachineEffectCatalog,
}

impl<'a> AdmittedPairs<'a> {
    pub(crate) fn for_consumer(
        &self,
        kind: SelectedInstructionKind,
        victim_operand: u16,
        literal: u64,
    ) -> Option<&AdmittedPair<'a>> {
        let mut matches = self.pairs.iter().filter(|pair| {
            pair.rule.matches_consumer(kind)
                && pair.rule.victim_operand() == victim_operand
                && pair.rule.admits_immediate(literal)
        });
        let pair = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        Some(pair)
    }

    pub(crate) fn for_position(
        &self,
        kind: SelectedInstructionKind,
        victim_operand: u16,
    ) -> Option<&AdmittedPair<'a>> {
        self.pairs.iter().find(|pair| {
            pair.rule.matches_consumer(kind) && pair.rule.victim_operand() == victim_operand
        })
    }

    pub(crate) fn for_consumer_row(
        &self,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
    ) -> Option<&AdmittedPair<'a>> {
        self.pairs
            .iter()
            .find(|pair| pair.rule.matches_consumer(kind) && pair.row.key == key)
    }
}

pub(crate) fn select_admitted_pairs<'a>(
    constraints: &'a PreparedRegisterConstraintCatalog,
    keys: &TargetRegisterEnvironmentConstraintKeys,
    policy: LiteralFoldPolicy,
    catalog: &'a PreparedMachineEffectCatalog,
) -> Result<AdmittedPairs<'a>, LiteralFoldError> {
    let mut pairs = Vec::new();
    for (optimization, rule) in enabled_pair_rules_by_optimization(policy) {
        // A target whose constraint rows or effect declarations lack the
        // rewritten form, or give its baseline encoding effects the rule cannot
        // carry, has no implementation of this optimization.
        let unsupported = || LiteralFoldError::UnsupportedTarget { optimization };
        let key = rule
            .immediate_constraint_key(keys)
            .ok_or_else(unsupported)?;
        let row = register_model::find_register_constraint(&constraints.catalog().constraints, key)
            .ok_or_else(unsupported)?;
        validate_immediate_row(rule, row)?;
        let declaration =
            effect_declaration(catalog, rule.rewritten(), row.key).ok_or_else(unsupported)?;
        if !rule.machine_effects().admits_rewritten(declaration) {
            return Err(unsupported());
        }
        pairs.push(AdmittedPair {
            rule,
            row,
            declaration,
        });
    }
    Ok(AdmittedPairs { pairs, catalog })
}

fn validate_immediate_row(
    rule: SelectedInstructionPairRule,
    row: &RegisterInstructionConstraint,
) -> Result<(), LiteralFoldError> {
    let unit_effects = rule.unit_effects();
    let scalar_result = rule.result() == PairResultDisposition::ScalarRegister;
    let (binds_surviving, binds_result) = rule
        .rewritten_row_roles()
        .ok_or(LiteralFoldError::ImmediateConstraintMismatch)?;
    let survives = usize::from(binds_surviving);
    let operands = row.operands.as_slice();
    let well_formed = operands.len() == survives + usize::from(binds_result)
        && operands.iter().enumerate().all(|(index, operand)| {
            usize::from(operand.operand) == index
                && operand.access
                    == if index < survives {
                        RegisterOperandAccess::Use
                    } else {
                        RegisterOperandAccess::Def
                    }
                && unit_effects.admits_operand(operand)
        })
        && row.implicit_defs.is_empty() == scalar_result
        && operands
            .windows(2)
            .all(|pair| pair[0].class == pair[1].class)
        && unit_effects.admits_row_units(row);
    if !well_formed {
        return Err(LiteralFoldError::ImmediateConstraintMismatch);
    }
    Ok(())
}
