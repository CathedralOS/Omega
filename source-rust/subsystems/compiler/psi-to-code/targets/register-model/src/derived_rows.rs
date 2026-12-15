/*
Both ISA constraint catalogs derive some rows the same way and differ only in
register names and key ranges: Linux system-call rows come from the kernel's
argument, result and clobber registers, scalar-float call rows come from the
integer call rows by pinning a result home, and each catalog validator compares
a submitted catalog with its canonical rows. We keep each mechanism here once so
an ISA supplies only its data and neither ISA can drift from the other.
*/

use crate::{
    RegisterClassId, RegisterConstraintCatalog, RegisterConstraintId, RegisterConstraintKey,
    RegisterInstructionConstraint, RegisterOperandAccess, RegisterOperandConstraint, RegisterView,
    ValidatedPhysicalRegisterModel, find_register_constraint,
};

impl RegisterOperandConstraint {
    pub fn fixed(operand: u16, access: RegisterOperandAccess, view: &RegisterView) -> Self {
        Self {
            operand,
            access,
            class: view.class,
            fixed_view: Some(view.id),
            tied_to: None,
            early_clobber: false,
        }
    }

    pub fn allocatable(
        operand: u16,
        access: RegisterOperandAccess,
        class: RegisterClassId,
    ) -> Self {
        Self {
            operand,
            access,
            class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }
}

/// One ISA's Linux supervisor-call registers. Key `position` carries
/// `position / 2` arguments and returns a value when `position` is odd.
pub struct SystemCallRoster {
    pub keys: Vec<RegisterConstraintKey>,
    pub arguments: [&'static str; 6],
    pub result: &'static str,
    pub clobbers: &'static [&'static str], // Every register the kernel entry may write.
    pub instruction_pointer: &'static str,
}

pub fn append_system_call_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
    roster: &SystemCallRoster,
) {
    if roster.keys.is_empty() {
        return;
    }
    let physical = model.model();
    let view = |name| {
        physical
            .view_named(name)
            .expect("canonical kernel register")
    };
    let arg_views = roster.arguments.map(view);
    let result = view(roster.result);
    let mut clobbers_all = roster
        .clobbers
        .iter()
        .flat_map(|name| view(name).units.iter().copied())
        .collect::<Vec<_>>();
    if clobbers_all.windows(2).any(|pair| pair[0] >= pair[1]) {
        clobbers_all.sort_unstable();
        clobbers_all.dedup();
    }
    let clobbers_without_result = clobbers_all
        .iter()
        .copied()
        .filter(|unit| !result.units.contains(unit))
        .collect::<Vec<_>>();
    let instruction_pointer = &view(roster.instruction_pointer).units;
    constraints.reserve(roster.keys.len());
    for (position, key) in roster.keys.iter().copied().enumerate() {
        let argument_count = position / 2;
        let returns_value = position % 2 != 0;
        let mut operands = Vec::with_capacity(argument_count + usize::from(returns_value));
        for (operand, register) in arg_views[..argument_count].iter().copied().enumerate() {
            operands.push(RegisterOperandConstraint::fixed(
                operand as u16,
                RegisterOperandAccess::Use,
                register,
            ));
        }
        if returns_value {
            operands.push(RegisterOperandConstraint::fixed(
                argument_count as u16,
                RegisterOperandAccess::Def,
                result,
            ));
        }
        let clobbers = if returns_value {
            clobbers_without_result.clone()
        } else {
            clobbers_all.clone()
        };
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: instruction_pointer.clone(),
            implicit_defs: instruction_pointer.clone(),
            clobbers,
        });
    }
}

/// One calling convention's scalar-float call rows. Each input call row,
/// followed again by each mixed input row, becomes the next key in `keys` with
/// one more `Def` operand: `float_result` for the inputs and `integer_result`
/// for the repeated mixed rows.
pub struct FloatScalarCallRoster {
    pub inputs: Vec<RegisterConstraintKey>, // Register-unit call rows, then mixed-unit call rows.
    pub mixed: Vec<RegisterConstraintKey>,
    pub keys: Vec<RegisterConstraintKey>,
    pub return_base: RegisterConstraintKey,
    pub return_key: RegisterConstraintKey,
}

/// Appends every convention's rows, or stops at the first missing register or
/// base row so the catalog validator refuses the incomplete roster.
pub fn append_float_scalar_call_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
    [float_result, integer_result]: [&str; 2],
    rosters: &[FloatScalarCallRoster],
) {
    if rosters.is_empty() {
        return;
    }
    let physical = model.model();
    let Some(float_home) = physical.view_named(float_result) else {
        return;
    };
    let integer_home = physical.view_named(integer_result);
    let base_len = constraints.len();
    let base_index: Option<Vec<(RegisterConstraintKey, usize)>> =
        if constraints.is_sorted_by_key(|row| row.key) {
            None
        } else {
            let mut indexed: Vec<(RegisterConstraintKey, usize)> = constraints
                .iter()
                .enumerate()
                .map(|(position, row)| (row.key, position))
                .collect();
            indexed.sort_by_key(|(key, _)| *key);
            Some(indexed)
        };
    let find_base_row = |constraints: &[RegisterInstructionConstraint],
                         key: RegisterConstraintKey|
     -> Option<RegisterInstructionConstraint> {
        if let Some(indexed) = &base_index {
            let position = indexed.partition_point(|(candidate, _)| *candidate < key);
            if let Some(&(matched, row_index)) = indexed.get(position)
                && matched == key
            {
                return Some(constraints[row_index].clone());
            }
        } else {
            let base = &constraints[..base_len];
            let position = base.partition_point(|row| row.key < key);
            if let Some(row) = base.get(position)
                && row.key == key
            {
                return Some(row.clone());
            }
        }
        find_register_constraint(&constraints[base_len..], key).cloned()
    };
    let expected_rows: usize = rosters
        .iter()
        .map(|roster| {
            roster
                .keys
                .len()
                .min(roster.inputs.len() + roster.mixed.len())
                + 1
        })
        .sum();
    constraints.reserve(expected_rows);
    for roster in rosters {
        let inputs = roster
            .inputs
            .iter()
            .map(|key| (*key, Some(float_home)))
            .chain(roster.mixed.iter().map(|key| (*key, integer_home)));
        for ((input, result), key) in inputs.zip(roster.keys.iter().copied()) {
            let Some(result) = result else {
                return;
            };
            let Some(mut row) = find_base_row(constraints, input) else {
                return;
            };
            row.key = key;
            row.operands.push(RegisterOperandConstraint::fixed(
                row.operands.len() as u16,
                RegisterOperandAccess::Def,
                result,
            ));
            row.clobbers
                .retain(|unit| !result.write_units.contains(unit));
            constraints.push(row);
        }
        let Some(mut row) = find_base_row(constraints, roster.return_base) else {
            return;
        };
        row.key = roster.return_key;
        row.operands = vec![RegisterOperandConstraint::fixed(
            0,
            RegisterOperandAccess::Use,
            float_home,
        )];
        constraints.push(row);
    }
}

/// Returns the first required key whose row is missing from `actual` or differs
/// from `canonical`, or else the first row `canonical` does not require.
pub fn canonical_row_mismatch(
    actual: &RegisterConstraintCatalog,
    canonical: &RegisterConstraintCatalog,
) -> Option<RegisterConstraintKey> {
    let actual_rows = &actual.constraints;
    let canonical_rows = &canonical.constraints;
    if canonical.required.is_sorted()
        && actual_rows.is_sorted_by_key(|row| row.key)
        && canonical_rows.is_sorted_by_key(|row| row.key)
    {
        let mut actual_cursor = 0usize;
        let mut canonical_cursor = 0usize;
        for key in canonical.required.iter().copied() {
            while actual_cursor < actual_rows.len() && actual_rows[actual_cursor].key < key {
                actual_cursor += 1;
            }
            if actual_cursor >= actual_rows.len() || actual_rows[actual_cursor].key != key {
                return Some(key);
            }
            while canonical_cursor < canonical_rows.len()
                && canonical_rows[canonical_cursor].key < key
            {
                canonical_cursor += 1;
            }
            let expected = canonical_rows
                .get(canonical_cursor)
                .filter(|row| row.key == key)
                .expect("target-owned inventory and rows are closed together");
            if actual_rows[actual_cursor] != *expected {
                return Some(key);
            }
        }
        let mut req_cursor = 0usize;
        for row in actual_rows {
            while req_cursor < canonical.required.len() && canonical.required[req_cursor] < row.key
            {
                req_cursor += 1;
            }
            if req_cursor >= canonical.required.len() || canonical.required[req_cursor] != row.key {
                return Some(row.key);
            }
        }
        return None;
    }
    for key in canonical.required.iter().copied() {
        let Ok(actual_position) = actual_rows.binary_search_by_key(&key, |row| row.key) else {
            return Some(key);
        };
        let expected_position = canonical_rows
            .binary_search_by_key(&key, |row| row.key)
            .expect("target-owned inventory and rows are closed together");
        if actual_rows[actual_position] != canonical_rows[expected_position] {
            return Some(key);
        }
    }
    actual_rows
        .iter()
        .find(|constraint| canonical.required.binary_search(&constraint.key).is_err())
        .map(|constraint| constraint.key)
}
