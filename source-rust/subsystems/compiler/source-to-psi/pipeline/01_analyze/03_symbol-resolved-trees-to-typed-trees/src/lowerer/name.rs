use crate::source_resolved as resolved;
use crate::source_state as typed;
use resolved::name::DiagnosticName;

pub(crate) fn lower_name(name: &DiagnosticName) -> typed::name::Identifier {
    typed::name::Identifier::generated(name.as_str())
}

pub(crate) fn lower_names(names: &[DiagnosticName]) -> Vec<typed::name::Identifier> {
    names.iter().map(lower_name).collect()
}
