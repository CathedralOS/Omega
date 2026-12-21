// Register constraint keys selected from a validated target environment.
use register_model::{RegisterConstraintKey, TargetRegisterEnvironmentConstraintKeys};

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
