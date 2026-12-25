// Flat node records, handles, and query-authority tags stored inside SemanticSchemaGraph.

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, record_storage::Record)]
pub struct SchemaNodeHandle(pub(crate) u32); // 0 is reserved as INVALID; valid handles start at 1.

impl SchemaNodeHandle {
    pub const INVALID: Self = Self(0);

    pub const fn invalid() -> Self {
        Self::INVALID
    }

    /// A coordinate in this schema's own node table. It describes data;
    /// callers still authenticate the complete owning schema before use.
    pub const fn from_index(index: u32) -> Self {
        Self(index)
    }

    pub const fn is_valid(self) -> bool {
        self.0 != 0
    }

    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SchemaNode {
    Invalid,
    Declaration(DeclarationDescription),
    Field(FieldDescription),
    Case(CaseDescription),
    NominalReference(NominalReferenceDescription),
    ParameterReference(ParameterReferenceDescription),
}

use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DeclarationDescription {
    pub owner_identity: Arc<str>,
    pub identity_is_hermetic: bool,
    pub name: Arc<str>,
    pub shape: SchemaShape,
    pub supply: Arc<str>,
    pub multiplicity: Arc<str>,
    pub type_parameters: Vec<TypeParameterDescription>,
    pub lifetime_parameters: Vec<Arc<str>>,
    pub application_identity: Option<Arc<str>>,
    /// Free type parameters of the selected application, in source occurrence order.
    pub parameter_references: Vec<SchemaNodeHandle>,
    pub members: Vec<SchemaNodeHandle>,
    pub retired_identities: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeParameterDescription {
    pub name: Arc<str>,
    pub kind: &'static str,
    pub type_identity: Option<Arc<str>>,
    pub bounds: Arc<str>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FieldDescription {
    pub member_identity: Arc<str>,
    pub name: Arc<str>,
    pub declaration_position: u32,
    pub stable_number: Option<u64>,
    pub erased: bool,
    pub qualified_type: Arc<str>,
    pub nominal_references: Vec<SchemaNodeHandle>,
    pub owner_case: SchemaNodeHandle, // `INVALID` for direct fields; points to the owning `Case` for payload fields.
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CaseDescription {
    pub member_identity: Arc<str>,
    pub name: Arc<str>,
    pub declaration_position: u32,
    pub stable_number: Option<u64>,
    pub payload_fields: Vec<SchemaNodeHandle>,
    pub retired_payload_identities: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NominalReferenceDescription {
    pub owner_identity: Arc<str>,
    pub owner_kind: Arc<str>,
    pub name: Arc<str>,
    pub application_identity: Arc<str>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ParameterReferenceDescription {
    pub declaring_owner: Arc<str>,
    pub declaring_source_revision: Vec<u8>,
    pub declaration_position: u32,
    pub parameter_identity: Arc<str>,
    pub name: Arc<str>,
    pub application_identity: Arc<str>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SchemaShape {
    Empty,
    Record,
    Sum,
    Mixed,
    Primitive(symbols::BuiltinTypeAtom),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SchemaQueryAuthority {
    OwningScope { requester_identity: Arc<str> },
    ForeignScope { requester_identity: Arc<str> },
}
