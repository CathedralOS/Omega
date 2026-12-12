use crate::read::refuse_at;
/*
Read data declarations, literals, field paths, case tests and complete record
patterns. Resolved symbols identify each type, field and case; a spelling alone
cannot select one.

Values retain their declared copy, affine or linear ownership, selected cleanup,
references and lifetime arguments. Field types substitute the actual lifetime
arguments of their containing value. A complete owned pattern ends its record
wrapper and leaves its components subject to their own ownership and cleanup.
Ending a wrapper with selected cleanup requires the declaring package's authority
or the exact selected consumer.

Data predicates use the same clause reader as machine contracts. Field stores
are read in `statements`, and case dispatch is read in `transitions`.
*/

use crate::body::{Qualification, StorageShape};
use crate::source_state::data::{DataDefinition, DataField, DataMember};
use crate::source_state::expression::{
    ExpressionHandle, ExpressionNode, MatchFieldAction, TableDestructurePattern,
    TableMemberExpression, TableStructLiteral,
};
use crate::source_state::name::Identifier;
use crate::source_state::types::TypeReferenceNode;
use semantic_vocabulary::{
    MachineId, ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use symbols::{SymbolHandle, SymbolKind};
use terminal_check_tables::{Checked, Construct};

use crate::body::{
    CaseSelector, CaseType, Expression, ExpressionKind, RecordField, RecordType, ValueType,
};
use crate::canonical::{self, Repeated};
use crate::read::authority::{Access, Opened};
use crate::read::contracts::{ClauseScope, DataSubject, ResultTerm};
use crate::read::{Program, Slot};
use crate::{SourceOrigin, Unserved};

/// Different checking machines own different const-input storage rows.
/// Their labels must be unique; type equality still uses source applications.
/// The refusal of a structural type identity that holds no record row.
fn missing_record(machine: MachineId) -> terminal_check_tables::Refusal {
    members::foreign(machine, "structural type identity has no record row")
}

pub(in crate::read) fn storage_identity_for_inputs(
    identity: String,
    owner: Option<MachineId>,
) -> String {
    match owner {
        Some(owner) => format!("{identity} (checking machine {})", owner.get()),
        None => identity,
    }
}

/// The symbols a data type was resolved from: its declaration, each field
/// and each case with its payload fields, in declaration order, beside the
/// `RecordType` row of the same identity. Only the reader holds symbols; the
/// body holds positions.
#[derive(Clone)]
#[cfg_attr(test, derive(Default))]
pub(in crate::read) struct RecordSource {
    /// Symbolic array lengths name inputs of this checking machine. Closed
    /// storage has no such owner and may be shared across machine readings.
    pub(in crate::read) constant_input_owner: Option<MachineId>,
    pub(in crate::read) declaration: SymbolHandle,
    pub(in crate::read) application: Option<crate::source_state::SourceTypeApplication>,
    pub(in crate::read) cleanup: Option<crate::source_state::domain::CleanupSelection>,
    /// The declaration whose lifetime binders a byte view's region is one
    /// of, when the typed trees retained no owner for that occurrence: the
    /// data declaration the view is a field of. Invalid everywhere else.
    pub(in crate::read) region_owner: SymbolHandle,
    pub(in crate::read) fields: Vec<SymbolHandle>,
    pub(in crate::read) cases: Vec<(SymbolHandle, Vec<SymbolHandle>)>,
    /// The symbol of each `[erased]` field, in `RecordType::erased` order.
    pub(in crate::read) erased: Vec<SymbolHandle>,
}

impl RecordSource {
    /// Every authored field symbol of a record, its authored erased fields
    /// included: what a record pattern accounts for. Generic value-index
    /// binders are type parameters, not record fields.
    fn record_members(&self, declaration: &RecordType) -> Vec<SymbolHandle> {
        if self.erased.is_empty() {
            return self.fields.clone();
        }
        let mut members = Vec::with_capacity(self.fields.len() + self.erased.len());
        members.extend_from_slice(&self.fields);
        for (&symbol, erased) in self.erased.iter().zip(&declaration.erased) {
            if !erased.value_index {
                members.push(symbol);
            }
        }
        members
    }
}

/// What `declared_members` reads: the fields and their symbols, then the cases
/// (identity and payload fields) and their symbols with their payloads', then
/// the erased fields, which have no storage and are read apart.
type Members = (
    Vec<(String, ValueType)>,
    Vec<SymbolHandle>,
    Vec<(String, Vec<(String, ValueType)>)>,
    Vec<(SymbolHandle, Vec<SymbolHandle>)>,
    Vec<DeclaredErased>,
);

/// One `[erased]` field as `declared_members` reads it: its identity, the
/// text of its type's identity, its case, its position among the authored
/// members of its record or payload, and its symbol.
pub(in crate::read) struct DeclaredErased {
    identity: String,
    type_identity: String,
    value_type: ValueType,
    evidence: bool,
    mathematical_type: Option<crate::source_state::mathematical::MathematicalTypeHandle>,
    case: Option<usize>,
    position: usize,
    symbol: SymbolHandle,
}

/// What a member's field symbol names in its receiver's data type.
pub(in crate::read) enum Member {
    Field(usize),
    Payload { case: usize, field: usize },
}

mod cases;
mod members;
mod patterns;
mod records;
mod shapes;
#[cfg(test)]
mod tests;
mod value_indices;

#[cfg(test)]
use shapes::record_shape;
pub(in crate::read) use shapes::{
    RetainedLifetime, lifetime_application, lifetime_binders, literal_value_type,
    reference_lifetime_declared, undeclared_lifetime_rule, with_regions,
};
use shapes::{copy_field_is_unrestricted, is_erased, record_roster_coverage, record_shape_for};
