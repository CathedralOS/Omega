// Canonical little-endian binary image codec for SemanticSchemaGraph.

use super::{SchemaNode, SchemaQueryAuthority, SchemaShape, SemanticSchemaGraph};

// @Volatile: fixed 64-bit word slot layout shared by `runtime_image()`, `from_runtime_image()`,
// and byte-offset tests in `tests.rs` (header words: 0=version(2), 1=node_count, 2=root,
// 3=revision, 4=authority_tag, 5..7=requester_span, 7=source_revision_len; followed by
// `node_count` two-word directory spans).
const HEADER_WORDS: usize = 8;
const NODE_WORDS: usize = 34;

fn word(bytes: &mut [u8], slot: usize, value: u64) {
    bytes[slot * 8..slot * 8 + 8].copy_from_slice(&value.to_le_bytes());
}

fn span(bytes: &mut Vec<u8>, slot: usize, value: &[u8]) {
    let start = bytes.len() as u64;
    bytes.extend_from_slice(value);
    word(bytes, slot, start);
    word(bytes, slot + 1, value.len() as u64);
}

fn span_numbers(bytes: &mut Vec<u8>, slot: usize, values: impl ExactSizeIterator<Item = u64>) {
    let start = bytes.len() as u64;
    let byte_len = values.len() * 8;
    bytes.reserve(byte_len);
    for value in values {
        bytes.extend_from_slice(&value.to_le_bytes());
    }
    word(bytes, slot, start);
    word(bytes, slot + 1, byte_len as u64);
}

fn push_framed_str(bytes: &mut Vec<u8>, value: &str) {
    let raw = value.as_bytes();
    bytes.extend_from_slice(&(raw.len() as u64).to_le_bytes());
    bytes.extend_from_slice(raw);
}

fn span_strings<'a>(bytes: &mut Vec<u8>, slot: usize, values: impl IntoIterator<Item = &'a str>) {
    let start = bytes.len() as u64;
    for value in values {
        push_framed_str(bytes, value);
    }
    let byte_len = (bytes.len() as u64) - start;
    word(bytes, slot, start);
    word(bytes, slot + 1, byte_len);
}

fn record_into(bytes: &mut Vec<u8>, node: &SchemaNode) {
    bytes.clear();
    bytes.resize(NODE_WORDS * 8, 0);
    match node {
        SchemaNode::Invalid => {}
        SchemaNode::Declaration(value) => {
            word(bytes, 0, 1);
            word(
                bytes,
                6,
                match value.shape {
                    SchemaShape::Empty => 0,
                    SchemaShape::Record => 1,
                    SchemaShape::Sum => 2,
                    SchemaShape::Mixed => 3,
                    SchemaShape::Primitive(_) => 4,
                },
            );
            if let SchemaShape::Primitive(atom) = value.shape {
                use symbols::BuiltinTypeAtom;
                let (kind, width, signed) = if let BuiltinTypeAtom::Bool = atom {
                    (0, 0, false)
                } else if let BuiltinTypeAtom::Integer(carrier) = atom {
                    (1, carrier.width(), carrier.is_signed())
                } else if let BuiltinTypeAtom::Address = atom {
                    (2, 0, false)
                } else if let BuiltinTypeAtom::F32 = atom {
                    (3, 0, false)
                } else if let BuiltinTypeAtom::F64 = atom {
                    (4, 0, false)
                } else {
                    unreachable!("a primitive schema has a scalar atom")
                };
                word(bytes, 1, kind);
                word(bytes, 2, width);
                word(bytes, 3, u64::from(signed));
            }
            word(bytes, 7, u64::from(value.identity_is_hermetic));
            span(bytes, 8, value.owner_identity.as_bytes());
            span(bytes, 10, value.name.as_bytes());
            span(
                bytes,
                16,
                value
                    .application_identity
                    .as_deref()
                    .unwrap_or("")
                    .as_bytes(),
            );
            span(bytes, 18, value.supply.as_bytes());
            span(bytes, 20, value.multiplicity.as_bytes());
            // Published schema images reserve this empty span at word 22.
            span(bytes, 22, &[]);
            span_numbers(
                bytes,
                24,
                value.members.iter().map(|handle| handle.index() as u64),
            );
            span_numbers(bytes, 26, value.retired_identities.iter().copied());
            if !value.parameter_references.is_empty() {
                span_numbers(
                    bytes,
                    28,
                    value
                        .parameter_references
                        .iter()
                        .map(|handle| handle.index() as u64),
                );
            }
            let params_start = bytes.len() as u64;
            for parameter in &value.type_parameters {
                push_framed_str(bytes, &parameter.name);
                push_framed_str(bytes, parameter.kind);
                push_framed_str(bytes, parameter.type_identity.as_deref().unwrap_or(""));
                push_framed_str(bytes, &parameter.bounds);
            }
            let params_len = (bytes.len() as u64) - params_start;
            word(bytes, 30, params_start);
            word(bytes, 31, params_len);
            span_strings(
                bytes,
                32,
                value.lifetime_parameters.iter().map(AsRef::as_ref),
            );
        }
        SchemaNode::Field(value) => {
            word(bytes, 0, 2);
            word(bytes, 1, u64::from(value.declaration_position));
            word(bytes, 2, u64::from(value.stable_number.is_some()));
            word(bytes, 3, value.stable_number.unwrap_or(0));
            word(bytes, 4, u64::from(value.erased));
            word(bytes, 5, value.owner_case.index() as u64);
            span(bytes, 8, value.member_identity.as_bytes());
            span(bytes, 10, value.name.as_bytes());
            span(bytes, 12, value.qualified_type.as_bytes());
            span_numbers(
                bytes,
                28,
                value
                    .nominal_references
                    .iter()
                    .map(|handle| handle.index() as u64),
            );
        }
        SchemaNode::Case(value) => {
            word(bytes, 0, 3);
            word(bytes, 1, u64::from(value.declaration_position));
            word(bytes, 2, u64::from(value.stable_number.is_some()));
            word(bytes, 3, value.stable_number.unwrap_or(0));
            span(bytes, 8, value.member_identity.as_bytes());
            span(bytes, 10, value.name.as_bytes());
            span_numbers(
                bytes,
                24,
                value
                    .payload_fields
                    .iter()
                    .map(|handle| handle.index() as u64),
            );
            span_numbers(bytes, 26, value.retired_payload_identities.iter().copied());
        }
        SchemaNode::NominalReference(value) => {
            word(bytes, 0, 4);
            span(bytes, 8, value.owner_identity.as_bytes());
            span(bytes, 10, value.name.as_bytes());
            span(bytes, 14, value.owner_kind.as_bytes());
            span(bytes, 16, value.application_identity.as_bytes());
        }
        SchemaNode::ParameterReference(value) => {
            word(bytes, 0, 5);
            word(bytes, 1, u64::from(value.declaration_position));
            span(bytes, 8, value.parameter_identity.as_bytes());
            span(bytes, 10, value.name.as_bytes());
            span(bytes, 16, value.application_identity.as_bytes());
            span(bytes, 18, value.declaring_owner.as_bytes());
            span(bytes, 20, &value.declaring_source_revision);
        }
    }
}

fn image_word(bytes: &[u8], slot: usize) -> Result<u64, String> {
    let start = slot
        .checked_mul(8)
        .ok_or("schema image word offset overflows")?;
    let end = start
        .checked_add(8)
        .ok_or("schema image word extent overflows")?;
    let value = bytes
        .get(start..end)
        .ok_or("schema image lost a complete word")?;
    Ok(u64::from_le_bytes(
        value.try_into().expect("eight-byte word"),
    ))
}

fn image_span(bytes: &[u8], slot: usize) -> Result<&[u8], String> {
    let start = usize::try_from(image_word(bytes, slot)?)
        .map_err(|_| "schema image span offset exceeds this host")?;
    let length = usize::try_from(image_word(bytes, slot + 1)?)
        .map_err(|_| "schema image span length exceeds this host")?;
    let end = start
        .checked_add(length)
        .ok_or("schema image span overflows")?;
    bytes
        .get(start..end)
        .ok_or_else(|| "schema image span lies outside its owner".into())
}

fn image_text(bytes: &[u8], slot: usize) -> Result<std::sync::Arc<str>, String> {
    std::str::from_utf8(image_span(bytes, slot)?)
        .map(std::sync::Arc::from)
        .map_err(|error| format!("schema image text is invalid: {error}"))
}

fn image_numbers(bytes: &[u8], slot: usize) -> Result<Vec<u64>, String> {
    let values = image_span(bytes, slot)?;
    if !values.len().is_multiple_of(8) {
        return Err("schema image number sequence has a partial word".into());
    }
    Ok(values
        .as_chunks::<8>()
        .0
        .iter()
        .map(|chunk| u64::from_le_bytes(*chunk))
        .collect())
}

fn image_handles(bytes: &[u8], slot: usize) -> Result<Vec<super::SchemaNodeHandle>, String> {
    let values = image_span(bytes, slot)?;
    if !values.len().is_multiple_of(8) {
        return Err("schema image number sequence has a partial word".into());
    }
    values
        .as_chunks::<8>()
        .0
        .iter()
        .map(|chunk| {
            u32::try_from(u64::from_le_bytes(*chunk))
                .map(super::SchemaNodeHandle::from_index)
                .map_err(|_| "schema image node coordinate exceeds its representation".into())
        })
        .collect()
}

fn read_framed_str<'a>(remaining: &mut &'a [u8]) -> Result<&'a str, String> {
    let length = usize::try_from(image_word(remaining, 0)?)
        .map_err(|_| "schema image text length exceeds this host")?;
    let end = 8usize
        .checked_add(length)
        .ok_or("schema image text extent overflows")?;
    let text = remaining
        .get(8..end)
        .ok_or("schema image lost its complete text")?;
    let parsed = std::str::from_utf8(text)
        .map_err(|error| format!("schema image text is invalid: {error}"))?;
    *remaining = &remaining[end..];
    Ok(parsed)
}

fn image_strings(bytes: &[u8], slot: usize) -> Result<Vec<std::sync::Arc<str>>, String> {
    let mut remaining = image_span(bytes, slot)?;
    let mut values = Vec::new();
    while !remaining.is_empty() {
        values.push(std::sync::Arc::from(read_framed_str(&mut remaining)?));
    }
    Ok(values)
}

fn image_boolean(bytes: &[u8], slot: usize) -> Result<bool, String> {
    match image_word(bytes, slot)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err("schema image Boolean is not canonical".into()),
    }
}

fn image_node(bytes: &[u8]) -> Result<SchemaNode, String> {
    use super::{
        CaseDescription, DeclarationDescription, FieldDescription, NominalReferenceDescription,
        SchemaNodeHandle, TypeParameterDescription,
    };
    if bytes.len() < NODE_WORDS * 8 {
        return Err("schema image lost a complete node".into());
    }
    let optional = |text: std::sync::Arc<str>| (!text.is_empty()).then_some(text);
    let position = || -> Result<u32, String> {
        u32::try_from(image_word(bytes, 1)?)
            .map_err(|_| "schema image declaration position exceeds its representation".into())
    };
    let stable = || {
        if image_boolean(bytes, 2)? {
            image_word(bytes, 3).map(Some)
        } else {
            Ok(None)
        }
    };
    Ok(match image_word(bytes, 0)? {
        0 => SchemaNode::Invalid,
        1 => {
            if !image_span(bytes, 22)?.is_empty() {
                return Err("a reflected declaration cannot have a carry policy".into());
            }
            let mut remaining = image_span(bytes, 30)?;
            let mut parameters = Vec::new();
            while !remaining.is_empty() {
                let name = read_framed_str(&mut remaining)?;
                if remaining.is_empty() {
                    return Err("schema image lost a complete type parameter".into());
                }
                let kind_text = read_framed_str(&mut remaining)?;
                if remaining.is_empty() {
                    return Err("schema image lost a complete type parameter".into());
                }
                let type_identity = read_framed_str(&mut remaining)?;
                if remaining.is_empty() {
                    return Err("schema image lost a complete type parameter".into());
                }
                let bounds = read_framed_str(&mut remaining)?;
                let kind = match kind_text {
                    "type" => "type",
                    "const" => "const",
                    "value" => "value",
                    "machine" => "machine",
                    "implementation" => "implementation",
                    "proposition" => "proposition",
                    _ => {
                        return Err("schema image has an unknown parameter kind".to_owned());
                    }
                };
                parameters.push(TypeParameterDescription {
                    name: std::sync::Arc::from(name),
                    kind,
                    type_identity: (!type_identity.is_empty())
                        .then(|| std::sync::Arc::from(type_identity)),
                    bounds: std::sync::Arc::from(bounds),
                });
            }
            SchemaNode::Declaration(DeclarationDescription {
                owner_identity: image_text(bytes, 8)?,
                identity_is_hermetic: image_boolean(bytes, 7)?,
                name: image_text(bytes, 10)?,
                shape: match image_word(bytes, 6)? {
                    0 => SchemaShape::Empty,
                    1 => SchemaShape::Record,
                    2 => SchemaShape::Sum,
                    3 => SchemaShape::Mixed,
                    4 => {
                        use symbols::BuiltinTypeAtom;
                        let width = image_word(bytes, 2)?;
                        let signed = image_boolean(bytes, 3)?;
                        let atom = match (image_word(bytes, 1)?, width, signed) {
                            (0, 0, false) => BuiltinTypeAtom::Bool,
                            (1, width, signed) => BuiltinTypeAtom::Integer(
                                numerics::integer_carrier::FixedInteger::new(
                                    if signed {
                                        numerics::integer_carrier::IntegerSign::Signed
                                    } else {
                                        numerics::integer_carrier::IntegerSign::Unsigned
                                    },
                                    width,
                                )
                                .ok_or("primitive schema has an invalid integer carrier")?,
                            ),
                            (2, 0, false) => BuiltinTypeAtom::Address,
                            (3, 0, false) => BuiltinTypeAtom::F32,
                            (4, 0, false) => BuiltinTypeAtom::F64,
                            _ => {
                                return Err("primitive schema has an invalid scalar carrier".into());
                            }
                        };
                        SchemaShape::Primitive(atom)
                    }
                    _ => return Err("schema image has an unknown declaration shape".into()),
                },
                supply: image_text(bytes, 18)?,
                multiplicity: image_text(bytes, 20)?,
                type_parameters: parameters,
                lifetime_parameters: image_strings(bytes, 32)?,
                application_identity: optional(image_text(bytes, 16)?),
                parameter_references: image_handles(bytes, 28)?,
                members: image_handles(bytes, 24)?,
                retired_identities: image_numbers(bytes, 26)?,
            })
        }
        2 => SchemaNode::Field(FieldDescription {
            member_identity: image_text(bytes, 8)?,
            name: image_text(bytes, 10)?,
            declaration_position: position()?,
            stable_number: stable()?,
            erased: image_boolean(bytes, 4)?,
            qualified_type: image_text(bytes, 12)?,
            nominal_references: image_handles(bytes, 28)?,
            owner_case: SchemaNodeHandle::from_index(
                u32::try_from(image_word(bytes, 5)?)
                    .map_err(|_| "schema image case coordinate exceeds its representation")?,
            ),
        }),
        3 => SchemaNode::Case(CaseDescription {
            member_identity: image_text(bytes, 8)?,
            name: image_text(bytes, 10)?,
            declaration_position: position()?,
            stable_number: stable()?,
            payload_fields: image_handles(bytes, 24)?,
            retired_payload_identities: image_numbers(bytes, 26)?,
        }),
        4 => SchemaNode::NominalReference(NominalReferenceDescription {
            owner_identity: image_text(bytes, 8)?,
            owner_kind: image_text(bytes, 14)?,
            name: image_text(bytes, 10)?,
            application_identity: image_text(bytes, 16)?,
        }),
        5 => SchemaNode::ParameterReference(super::ParameterReferenceDescription {
            declaring_owner: image_text(bytes, 18)?,
            declaring_source_revision: image_span(bytes, 20)?.to_vec(),
            declaration_position: position()?,
            parameter_identity: image_text(bytes, 8)?,
            name: image_text(bytes, 10)?,
            application_identity: image_text(bytes, 16)?,
        }),
        _ => return Err("schema image has an unknown node kind".into()),
    })
}

impl SemanticSchemaGraph {
    /// Decode the existing complete image as descriptive data. The source
    /// query/receipt owner authenticates where it came from; this operation
    /// neither reconstructs typed declarations nor grants query authority.
    pub fn from_runtime_image(bytes: &[u8]) -> Result<Self, String> {
        if image_word(bytes, 0)? != 2 {
            return Err("schema image has another version".into());
        }
        let count = usize::try_from(image_word(bytes, 1)?)
            .map_err(|_| "schema image node count exceeds this host")?;
        let available = bytes.len().saturating_sub(HEADER_WORDS * 8) / 16;
        if count == 0 || count > available {
            return Err("schema image node count exceeds its actual table".into());
        }
        let root = super::SchemaNodeHandle::from_index(
            u32::try_from(image_word(bytes, 2)?)
                .map_err(|_| "schema image root exceeds its representation")?,
        );
        let requester_identity = image_text(bytes, 5)?;
        let authority = match image_word(bytes, 4)? {
            0 => SchemaQueryAuthority::OwningScope { requester_identity },
            1 => SchemaQueryAuthority::ForeignScope { requester_identity },
            _ => return Err("schema image has another query scope".into()),
        };
        let nodes = (0..count)
            .map(|index| image_node(image_span(bytes, HEADER_WORDS + index * 2)?))
            .collect::<Result<Vec<_>, String>>()?;
        let revision_length = usize::try_from(image_word(bytes, 7)?)
            .map_err(|_| "schema source revision length exceeds this host")?;
        let start = bytes
            .len()
            .checked_sub(revision_length)
            .ok_or("schema source revision exceeds its image")?;
        let graph = Self::from_nodes(nodes, root, authority, bytes[start..].to_vec())?;
        // Re-encoding and comparing byte-for-byte rejects non-canonical offsets,
        // overlapping spans, trailing bytes, or forged revision fingerprints in one check.
        if graph.revision != image_word(bytes, 3)? || graph.runtime_image() != bytes {
            return Err("schema image differs from its complete canonical graph".into());
        }
        Ok(graph)
    }

    pub fn runtime_image(&self) -> Vec<u8> {
        let (authority, requester) = match &self.authority {
            SchemaQueryAuthority::OwningScope { requester_identity } => (0, requester_identity),
            SchemaQueryAuthority::ForeignScope { requester_identity } => (1, requester_identity),
        };
        let header_len = HEADER_WORDS * 8 + self.nodes.len() * 16;
        let estimated_len = header_len
            + requester.len()
            + self.nodes.len() * (NODE_WORDS * 8)
            + self.source_revision.len();
        let mut bytes = Vec::with_capacity(estimated_len);
        bytes.resize(header_len, 0);
        word(&mut bytes, 0, 2);
        word(&mut bytes, 1, self.nodes.len() as u64);
        word(&mut bytes, 2, self.root.index() as u64);
        word(&mut bytes, 3, self.revision);
        word(&mut bytes, 4, authority);
        span(&mut bytes, 5, requester.as_bytes());
        let mut scratch = Vec::with_capacity(NODE_WORDS * 8);
        for (index, node) in self.nodes.iter().enumerate() {
            record_into(&mut scratch, node);
            span(&mut bytes, HEADER_WORDS + index * 2, &scratch);
        }
        // A zero-length suffix preserves the image of older schema values.
        word(&mut bytes, 7, self.source_revision.len() as u64);
        bytes.extend_from_slice(&self.source_revision);
        bytes
    }
}
