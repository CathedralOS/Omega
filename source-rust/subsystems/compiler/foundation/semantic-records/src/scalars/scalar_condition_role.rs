#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum ScalarConditionRole {
    Prerequisite,
    Result,
}
