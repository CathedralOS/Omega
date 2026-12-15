//! Call, table-call, system-call, and normalized foreign-call templates.

#[path = "normalized_foreign_call/normalized_foreign_call.rs"]
pub(crate) mod normalized_foreign_call;
pub(crate) mod scalar_call;
pub(crate) mod system_call;
pub(crate) mod table_call;
