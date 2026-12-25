#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// SemanticSchemaGraph stores a reflected type's complete schema as a flat node table
// (`nodes`) rooted at a `Declaration` handle (`root`), tagged with the caller's
// `SchemaQueryAuthority` and optional `source_revision`, and sealed with a non-zero
// FNV-1a `revision` fingerprint computed in `revision.rs`.
//
// `from_nodes` enforces every structural invariant at construction so downstream readers
// can borrow the immutable graph without re-checking:
// - `root` must be valid and point to a `SchemaNode::Declaration`.
// - A dependent schema (non-empty `parameter_references`) must carry a hermetic owner
//   identity, application identity, and non-empty `source_revision`.
// - Every `ParameterReference` node in `nodes` must be referenced by the root declaration
//   with non-empty binder fields and no duplicate `(declaring_owner, declaration_position)`.
// - Every `SchemaShape::Primitive` declaration must match the compiler's exact scalar
//   identity, carry `Copy` multiplicity, and declare no members or parameters.
//
// `record_storage::Record` delegates to `runtime_image()` / `from_runtime_image()`, so
// compiler snapshots and runtime schema values share one canonical wire image and one
// validation gate.

// Scope boundary: this module only represents descriptive metadata. A `SemanticSchemaGraph`
// or `CallableDescription` never reconstructs typed declarations, grants permission to call
// functions or access storage, or authenticates its own provenance — the owning query or
// receipt authenticates where an image came from.

// Provenance: node types live in `nodes.rs`, FNV-1a revision hashing in `revision.rs`,
// the canonical binary image codec in `runtime_image.rs`, and validation/round-trip
// tests in `tests.rs`.

/// The existing CallableInfo query result: requirement versus machine, then
/// complete declaration identity, applied callable identity and source revision.
/// Keeping all three payloads preserves its meaning without granting invocation.
pub type CallableDescription = (bool, [Vec<u8>; 3]);

mod nodes;
mod revision;
mod runtime_image;

#[cfg(test)]
mod tests;

pub use nodes::{
    CaseDescription, DeclarationDescription, FieldDescription, NominalReferenceDescription,
    ParameterReferenceDescription, SchemaNode, SchemaNodeHandle, SchemaQueryAuthority, SchemaShape,
    TypeParameterDescription,
};
pub use symbols::BuiltinTypeAtom;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SemanticSchemaGraph {
    nodes: Vec<SchemaNode>, // Slot 0 is `SchemaNode::Invalid` so handle 0 is never a real node.
    root: SchemaNodeHandle, // Validated in `from_nodes` to index a `SchemaNode::Declaration`.
    authority: SchemaQueryAuthority,
    revision: u64, // Non-zero FNV-1a fingerprint over authority, nodes, and source_revision.
    source_revision: Vec<u8>, // Empty for older unbound graphs; required when `parameter_references` is non-empty.
}

// Compiler snapshots use the same complete image as ordinary schema values.
// Reusing its decoder preserves root and visibility checks without maintaining
// another serialization of the graph or its static parameter-kind labels.
impl record_storage::Record for SemanticSchemaGraph {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.runtime_image(), output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let image = <Vec<u8> as record_storage::Record>::read(input)?;
        Self::from_runtime_image(&image).map_err(|reason| input.error(reason))
    }
}

impl SemanticSchemaGraph {
    /// Construction supplies declaration nodes; keeping the root check here
    /// lets all readers borrow the same immutable graph representation.
    pub fn from_nodes(
        nodes: Vec<SchemaNode>,
        root: SchemaNodeHandle,
        authority: SchemaQueryAuthority,
        source_revision: Vec<u8>,
    ) -> Result<Self, String> {
        let Some(SchemaNode::Declaration(subject)) =
            nodes.get(root.index()).filter(|_| root.is_valid())
        else {
            return Err("semantic schema root is not its declaration node".into());
        };
        if !subject.parameter_references.is_empty()
            && (!subject.identity_is_hermetic
                || subject.owner_identity.is_empty()
                || subject
                    .application_identity
                    .as_deref()
                    .is_none_or(str::is_empty)
                || source_revision.is_empty())
        {
            return Err(
                "a dependent schema requires its exact owner, application and source revision"
                    .into(),
            );
        }
        let mut parameter_count = 0;
        let mut positions: Vec<(&str, u32)> = Vec::new();
        for node in &nodes {
            if matches!(node, SchemaNode::ParameterReference(_)) {
                parameter_count += 1;
            }
            let SchemaNode::Declaration(declaration) = node else {
                continue;
            };
            // Track monotonicity during the single validation pass so already-sorted
            // parameter lists skip sorting and scratch-vec allocation; only fall back
            // to `sort_unstable` when positions arrive out of order.
            let mut prev_position: Option<(&str, u32)> = None;
            let mut positions_strictly_sorted = true;
            let mut has_adjacent_duplicate = false;
            for &parameter in &declaration.parameter_references {
                let Some(SchemaNode::ParameterReference(binder)) = nodes
                    .get(parameter.index())
                    .filter(|_| parameter.is_valid())
                else {
                    return Err("schema application parameter is not a retained binder".into());
                };
                if binder.name.is_empty()
                    || binder.declaring_owner.is_empty()
                    || binder.declaring_source_revision.is_empty()
                    || binder.parameter_identity.is_empty()
                    || binder.application_identity.is_empty()
                {
                    return Err(
                        "schema application parameter lost its owner or type identity".into(),
                    );
                }
                let current_position = (
                    binder.declaring_owner.as_ref(),
                    binder.declaration_position,
                );
                if let Some(prior_position) = prev_position {
                    match prior_position.cmp(&current_position) {
                        std::cmp::Ordering::Less => {}
                        std::cmp::Ordering::Equal => {
                            positions_strictly_sorted = false;
                            has_adjacent_duplicate = true;
                        }
                        std::cmp::Ordering::Greater => {
                            positions_strictly_sorted = false;
                        }
                    }
                }
                prev_position = Some(current_position);
            }
            if has_adjacent_duplicate {
                return Err("schema application repeats a type parameter".into());
            }
            if !positions_strictly_sorted && declaration.parameter_references.len() > 1 {
                positions.clear();
                positions.reserve(declaration.parameter_references.len());
                for &parameter in &declaration.parameter_references {
                    if let SchemaNode::ParameterReference(binder) = &nodes[parameter.index()] {
                        positions.push((
                            binder.declaring_owner.as_ref(),
                            binder.declaration_position,
                        ));
                    }
                }
                positions.sort_unstable();
                if positions.windows(2).any(|pair| pair[0] == pair[1]) {
                    return Err("schema application repeats a type parameter".into());
                }
            }
            let SchemaShape::Primitive(atom) = declaration.shape else {
                continue;
            };
            let identity =
                application_identity::type_identity::compiler_type_name(&atom.identity());
            let application =
                application_identity::type_identity::compiler_type_identity(&atom.identity());
            if symbols::PrimitiveType::from_builtin_atom(atom).is_none() {
                return Err("primitive schema names a non-scalar carrier".into());
            }
            let carrier = declaration
                .application_identity
                .as_deref()
                .and_then(|selected| {
                    application_identity::type_identity::source_type_carrier(selected).ok()
                });
            if declaration.owner_identity.as_ref() != identity
                || carrier != Some(application.as_str())
                || !declaration.identity_is_hermetic
            {
                return Err(format!(
                    "primitive schema changes its exact scalar identity: owner {:?}, type {:?}; expected owner {:?} and carrier {:?}",
                    declaration.owner_identity,
                    declaration.application_identity,
                    identity,
                    application,
                ));
            }
            if !declaration.members.is_empty()
                || !declaration.retired_identities.is_empty()
                || !declaration.parameter_references.is_empty()
                || !declaration.type_parameters.is_empty()
                || !declaration.lifetime_parameters.is_empty()
                || !declaration.supply.is_empty()
                || declaration.multiplicity.as_ref() != "Copy"
            {
                return Err(
                    "primitive schema adds data members or changes scalar properties".into(),
                );
            }
        }
        if parameter_count != subject.parameter_references.len() {
            return Err("schema parameter references do not cover its binder nodes".into());
        }
        let revision = revision::graph_revision(&authority, &nodes, &source_revision);
        Ok(Self {
            nodes,
            root,
            authority,
            revision,
            source_revision,
        })
    }

    pub fn nodes(&self) -> &[SchemaNode] {
        &self.nodes
    }

    pub fn root(&self) -> SchemaNodeHandle {
        self.root
    }

    pub fn authority(&self) -> &SchemaQueryAuthority {
        &self.authority
    }

    pub fn source_revision(&self) -> &[u8] {
        &self.source_revision
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }

    pub fn node(&self, handle: SchemaNodeHandle) -> &SchemaNode {
        self.nodes
            .get(handle.index())
            .unwrap_or(&SchemaNode::Invalid)
    }

    pub fn declaration(&self) -> &DeclarationDescription {
        let SchemaNode::Declaration(declaration) = self.node(self.root) else {
            unreachable!("the schema root is always a declaration node");
        };
        declaration
    }

    /// Borrow the fields owned by this subject, including its own case
    /// payloads. Detached fields and payloads of another case are not regions.
    pub fn governed_fields(&self) -> Result<Vec<(SchemaNodeHandle, &FieldDescription)>, String> {
        let mut fields: Vec<(SchemaNodeHandle, &FieldDescription)> =
            Vec::with_capacity(self.declaration().members.len());
        // Track handle order as we collect governed fields so monotonic node tables
        // prove uniqueness in one pass without sorting.
        let mut strictly_sorted = true;
        let mut non_decreasing = true;
        for member in &self.declaration().members {
            match self.node(*member) {
                SchemaNode::Field(field) if !field.owner_case.is_valid() => {
                    if let Some(&(prior_handle, _)) = fields.last() {
                        match prior_handle.cmp(member) {
                            std::cmp::Ordering::Less => {}
                            std::cmp::Ordering::Equal => strictly_sorted = false,
                            std::cmp::Ordering::Greater => {
                                strictly_sorted = false;
                                non_decreasing = false;
                            }
                        }
                    }
                    fields.push((*member, field));
                }
                SchemaNode::Case(case) => {
                    for payload in &case.payload_fields {
                        let SchemaNode::Field(field) = self.node(*payload) else {
                            return Err("schema case lost its declared payload field".into());
                        };
                        if field.owner_case != *member {
                            return Err("schema payload belongs to another case".into());
                        }
                        if let Some(&(prior_handle, _)) = fields.last() {
                            match prior_handle.cmp(payload) {
                                std::cmp::Ordering::Less => {}
                                std::cmp::Ordering::Equal => strictly_sorted = false,
                                std::cmp::Ordering::Greater => {
                                    strictly_sorted = false;
                                    non_decreasing = false;
                                }
                            }
                        }
                        fields.push((*payload, field));
                    }
                }
                SchemaNode::Invalid
                | SchemaNode::Declaration(_)
                | SchemaNode::Field(_)
                | SchemaNode::NominalReference(_)
                | SchemaNode::ParameterReference(_) => {
                    return Err("schema root member has another owner or kind".into());
                }
            }
        }
        if !strictly_sorted && fields.len() > 1 {
            if non_decreasing {
                return Err("schema repeats a governed field".into());
            }
            fields.sort_unstable_by_key(|(handle, _)| *handle);
            if fields.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err("schema repeats a governed field".into());
            }
        }
        Ok(fields)
    }

    pub fn fields(&self) -> impl Iterator<Item = (SchemaNodeHandle, &FieldDescription)> {
        self.declaration()
            .members
            .iter()
            .copied()
            .filter_map(|handle| {
                if let SchemaNode::Field(field) = self.node(handle) {
                    Some((handle, field))
                } else {
                    None
                }
            })
    }

    pub fn cases(&self) -> impl Iterator<Item = (SchemaNodeHandle, &CaseDescription)> {
        self.declaration()
            .members
            .iter()
            .copied()
            .filter_map(|handle| {
                if let SchemaNode::Case(case) = self.node(handle) {
                    Some((handle, case))
                } else {
                    None
                }
            })
    }
}
