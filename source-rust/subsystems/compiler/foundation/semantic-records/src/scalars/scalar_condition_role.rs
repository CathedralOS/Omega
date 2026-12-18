// Distinguishes whether a scalar condition record acts as an entry
// `Prerequisite` or an exit `Result`.

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum ScalarConditionRole {
    Prerequisite,
    Result,
}
