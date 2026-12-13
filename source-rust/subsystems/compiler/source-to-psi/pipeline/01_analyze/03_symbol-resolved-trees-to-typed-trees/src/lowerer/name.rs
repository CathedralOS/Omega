use crate::source_resolved as resolved;
use crate::source_state as typed;
use resolved::name::{DiagnosticName, SharedNameText};
use std::sync::Arc;

pub(crate) fn lower_name(name: &DiagnosticName) -> typed::name::Identifier {
    match name.shared_text() {
        SharedNameText::Missing => typed::name::Identifier::default(),
        SharedNameText::Static(text) => typed::name::Identifier::generated_static(text),
        SharedNameText::Shared(text) => typed::name::Identifier::from_shared(Arc::clone(text)),
    }
}

pub(crate) fn lower_names(names: &[DiagnosticName]) -> Vec<typed::name::Identifier> {
    names.iter().map(lower_name).collect()
}
