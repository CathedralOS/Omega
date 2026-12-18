// Target register-constraint key inventories and fixed ABI parameter-input constraints for selected plans.

use register_model::{
    RegisterConstraintKey, RegisterViewId, TargetRegisterEnvironmentConstraintKeys,
};
use semantic_vocabulary::{MachineId, ValueId};
use target_vocabulary::MachineRegister;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedConstraintKeys {
    pub rows: TargetRegisterEnvironmentConstraintKeys, // Target environment's declared instruction/call/return constraint keys.
    pub invoke_no_normal: Vec<RegisterConstraintKey>, // Must match `ordinary_call_constraints()` in validated catalogs.
}

impl std::ops::Deref for SelectedConstraintKeys {
    type Target = TargetRegisterEnvironmentConstraintKeys;

    fn deref(&self) -> &Self::Target {
        &self.rows
    }
}

impl std::ops::DerefMut for SelectedConstraintKeys {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.rows
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SelectedFixedInputConstraint {
    pub machine: MachineId,
    pub source_value: ValueId,
    pub parameter_index: usize,
    pub register: MachineRegister,
    pub fixed_view: RegisterViewId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedSelectionConstraints {
    pub keys: SelectedConstraintKeys,
    pub fixed_inputs: Vec<SelectedFixedInputConstraint>,
}
