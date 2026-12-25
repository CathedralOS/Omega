// We represent compile-time constant values in a canonical, length-prefixed
// string encoding (`encoding`) and project them into application and index
// identity keys. `CanonicalConstValue` carries `type_name`, `encoding`, and a
// non-semantic `display` string for diagnostics; `CanonicalConstIdentity` drops
// `display` so semantically equal constants compare equal regardless of source
// spelling.
//
// Decoding and encoding operate in two modes sharing the 64-level depth cap
// (`MAX_DECODE_DEPTH`):
// - Application-key mode (`declaration == false`): capped at 64 KiB and 4,096
//   nodes, and rejects floats because floats are never structural indices.
// - Declaration mode (`declaration == true`): capped at 32 MiB and 1M nodes,
//   and admits bit-exact lowercase-hex IEEE floats for lookup tables and const
//   declarations.

// Scope boundary: canonical serialization, validation, and identity-key
// projection for already-evaluated constants. Constant expression evaluation
// and type checking happen upstream.

use bignum::BigInt;
use numeric_literals::{FloatFormat, LandedIntegerType};

mod encoding;

const PREFIX: &str = "#omega-const:";
const MAX_ENCODING_BYTES: usize = 64 * 1024;
const MAX_DECODED_NODES: usize = 4_096;
const MAX_DECODE_DEPTH: usize = 64;
// Declaration values (e.g. lookup tables) never enter application keys, so
// they allow much larger byte and node limits while keeping the same depth cap.
const MAX_DECLARATION_ENCODING_BYTES: usize = 32 * 1024 * 1024;
const MAX_DECLARATION_NODES: usize = 1 << 20;

fn byte_limit(declaration: bool) -> usize {
    if declaration {
        MAX_DECLARATION_ENCODING_BYTES
    } else {
        MAX_ENCODING_BYTES
    }
}

fn node_limit(declaration: bool) -> usize {
    if declaration {
        MAX_DECLARATION_NODES
    } else {
        MAX_DECODED_NODES
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DecodedCanonicalConstValue {
    Integer {
        integer_type: LandedIntegerType,
        value: BigInt,
    },
    Boolean(bool),
    Float {
        format: FloatFormat,
        bits: u64,
    },
    /// Identifies a selected callable; carries no call rights until verified.
    StaticCallable {
        declaration: Box<str>,
        application: Option<Box<str>>,
        requirement: Option<Box<str>>,
    },
    Array {
        type_name: Box<str>,
        values: Vec<Self>,
    },
    Record {
        type_name: Box<str>,
        fields: Vec<(Box<str>, Self)>,
    },
    Variant {
        type_name: Box<str>,
        case_name: Box<str>,
        fields: Vec<(Box<str>, Self)>,
    },
}

/// Closed scalar value used as an enum/family index. The canonical identity is
/// a one-way key, not a format for runtime parsing.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FiniteScalarValue {
    Integer(i128),
    Boolean(bool),
}

impl FiniteScalarValue {
    pub fn from_decoded(value: &DecodedCanonicalConstValue) -> Option<Self> {
        match value {
            DecodedCanonicalConstValue::Integer { value, .. } => value.to_i128().map(Self::Integer),
            DecodedCanonicalConstValue::Boolean(value) => Some(Self::Boolean(*value)),
            DecodedCanonicalConstValue::Float { .. }
            | DecodedCanonicalConstValue::StaticCallable { .. }
            | DecodedCanonicalConstValue::Array { .. }
            | DecodedCanonicalConstValue::Record { .. }
            | DecodedCanonicalConstValue::Variant { .. } => None,
        }
    }

    pub fn canonical_identity(self) -> String {
        match self {
            Self::Integer(value) => format!("named(integer-const({value}))"),
            Self::Boolean(value) => {
                canonical_application_identity(&CanonicalConstValue::boolean(value))
            }
        }
    }
}

fn canonical_application_identity(value: &CanonicalConstValue) -> String {
    use crate::type_identity::vocabulary::{Spelled, TypeForm};
    let named_tag = TypeForm::Named.spelling();
    let (type_escaped_len, encoding_escaped_len, compound_len) =
        value.canonical_const_compound_lengths();
    let mut output = String::with_capacity(named_tag.len() + compound_len + 2);
    output.push_str(named_tag);
    output.push('(');
    value.push_canonical_const_compound(&mut output, type_escaped_len, encoding_escaped_len);
    output.push(')');
    output
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, record_storage::Record)]
pub struct CanonicalConstValue {
    pub type_name: Box<str>, // Must be non-empty for canonical static values and index keys.
    pub encoding: Box<str>, // Length-prefixed canonical encoding; round-trips via `decode_encoding`.
    pub display: Box<str>,  // Non-semantic source spelling kept for diagnostics only.
}

pub fn boolean_literal_spelling(name: &str) -> Option<bool> {
    match name {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, record_storage::Record)]
pub struct CanonicalConstIdentity {
    pub type_name: Box<str>,
    pub encoding: Box<str>,
}

impl CanonicalConstIdentity {
    pub fn integer(integer_type: LandedIntegerType, value: impl Into<BigInt>) -> Self {
        let type_name = integer_type.name();
        let value = value.into();
        let spelling = value.to_string();
        Self {
            encoding: framed("integer", [type_name.as_str(), spelling.as_str()]).into(),
            type_name: type_name.into(),
        }
    }

    pub fn from_declaration_value(value: &DecodedCanonicalConstValue) -> Option<Self> {
        let encoding = encoding::encode_declaration(value)?;
        let identity = Self {
            type_name: Box::from(""),
            encoding: encoding.into(),
        };
        (identity.decode_declaration_encoding().as_ref() == Some(value)).then_some(identity)
    }

    pub fn decode_encoding(&self) -> Option<DecodedCanonicalConstValue> {
        decode_canonical_encoding(&self.encoding, false)
    }

    pub fn decode_declaration_encoding(&self) -> Option<DecodedCanonicalConstValue> {
        decode_declaration_value(&self.encoding)
    }
}

pub fn decode_declaration_value(encoding: &str) -> Option<DecodedCanonicalConstValue> {
    decode_canonical_encoding(encoding, true)
}

impl CanonicalConstValue {
    pub const MAXIMUM_DEPTH: usize = MAX_DECODE_DEPTH;
    pub const MAXIMUM_NODES: usize = MAX_DECODED_NODES;
    pub const MAXIMUM_ENCODING_BYTES: usize = MAX_ENCODING_BYTES;
    /// Size limits for a constant declaration's own value.
    pub const MAXIMUM_DECLARATION_NODES: usize = MAX_DECLARATION_NODES;
    pub const MAXIMUM_DECLARATION_ENCODING_BYTES: usize = MAX_DECLARATION_ENCODING_BYTES;

    /// Builds the canonical application key directly from the encoded value.
    /// Integer types come from the binder; other values keep their typed encoding.
    pub fn application_identity(&self) -> Option<String> {
        let decoded = self.decode_encoding()?;
        if let DecodedCanonicalConstValue::Integer { value, .. } = decoded {
            return Some(format!("named(integer-const({value}))"));
        }
        Some(FiniteScalarValue::from_decoded(&decoded).map_or_else(
            || canonical_application_identity(self),
            FiniteScalarValue::canonical_identity,
        ))
    }

    /// Returns true if the encoded value is an integer or boolean scalar.
    pub fn is_scalar(&self) -> bool {
        matches!(
            self.decode_encoding(),
            Some(
                DecodedCanonicalConstValue::Integer { .. } | DecodedCanonicalConstValue::Boolean(_)
            )
        )
    }

    /// Returns true if `type_name` is non-empty and `encoding` round-trips
    /// through canonical decoding and encoding.
    pub fn is_canonical_static_value(&self) -> bool {
        !self.type_name.is_empty()
            && self.decode_encoding().is_some_and(|value| {
                encoding::encode(&value).as_deref() == Some(self.encoding.as_ref())
            })
    }

    /// Returns the index key: scalar keys directly, or the raw compound form
    /// for aggregates.
    pub fn index_identity(&self) -> Option<String> {
        if self.type_name.is_empty() {
            return None;
        }
        let decoded = self.decode_encoding()?;
        if encoding::encode(&decoded).as_deref() != Some(self.encoding.as_ref()) {
            return None;
        }
        Some(match decoded {
            DecodedCanonicalConstValue::Integer { value, .. } => {
                use crate::type_identity::{encoding::atom, vocabulary::IndexForm};
                atom(IndexForm::Integer, &value.to_string())
            }
            DecodedCanonicalConstValue::Boolean(value) => {
                use crate::type_identity::{encoding::atom, vocabulary::IndexForm};
                atom(IndexForm::Boolean, if value { "true" } else { "false" })
            }
            DecodedCanonicalConstValue::Float { .. }
            | DecodedCanonicalConstValue::StaticCallable { .. }
            | DecodedCanonicalConstValue::Array { .. }
            | DecodedCanonicalConstValue::Record { .. }
            | DecodedCanonicalConstValue::Variant { .. } => self.canonical_const_compound(),
        })
    }

    fn canonical_const_compound_lengths(&self) -> (usize, usize, usize) {
        use crate::type_identity::{
            encoding::escaped_len,
            vocabulary::{IndexForm, Label, Spelled},
        };
        let type_escaped_len = escaped_len(&self.type_name);
        let encoding_escaped_len = escaped_len(&self.encoding);
        // `canonical-const(type(<t>),encoding(<e>))`
        let total = IndexForm::CanonicalConst.spelling().len()
            + Label::Type.spelling().len()
            + Label::Encoding.spelling().len()
            + type_escaped_len
            + encoding_escaped_len
            + 7;
        (type_escaped_len, encoding_escaped_len, total)
    }

    fn push_canonical_const_compound(
        &self,
        output: &mut String,
        type_escaped_len: usize,
        encoding_escaped_len: usize,
    ) {
        use crate::type_identity::{
            encoding::push_framed_atom_with_len,
            vocabulary::{IndexForm, Label, Spelled},
        };
        output.push_str(IndexForm::CanonicalConst.spelling());
        output.push('(');
        push_framed_atom_with_len(
            output,
            Label::Type.spelling(),
            &self.type_name,
            type_escaped_len,
        );
        output.push(',');
        push_framed_atom_with_len(
            output,
            Label::Encoding.spelling(),
            &self.encoding,
            encoding_escaped_len,
        );
        output.push(')');
    }

    fn canonical_const_compound(&self) -> String {
        let (type_escaped_len, encoding_escaped_len, total) =
            self.canonical_const_compound_lengths();
        let mut output = String::with_capacity(total);
        self.push_canonical_const_compound(&mut output, type_escaped_len, encoding_escaped_len);
        output
    }

    #[cfg(test)]
    pub fn scalar_index_identity(&self) -> Option<String> {
        use crate::type_identity::{encoding::atom, vocabulary::IndexForm};
        match self.decode_encoding()? {
            DecodedCanonicalConstValue::Integer { value, .. } => {
                Some(atom(IndexForm::Integer, &value.to_string()))
            }
            DecodedCanonicalConstValue::Boolean(value) => Some(atom(
                IndexForm::Boolean,
                if value { "true" } else { "false" },
            )),
            DecodedCanonicalConstValue::Float { .. }
            | DecodedCanonicalConstValue::StaticCallable { .. }
            | DecodedCanonicalConstValue::Array { .. }
            | DecodedCanonicalConstValue::Record { .. }
            | DecodedCanonicalConstValue::Variant { .. } => None,
        }
    }

    pub fn from_decoded(
        value: &DecodedCanonicalConstValue,
        display: impl Into<Box<str>>,
    ) -> Option<Self> {
        let type_name: Box<str> = match value {
            DecodedCanonicalConstValue::Integer { integer_type, .. } => integer_type.name().into(),
            DecodedCanonicalConstValue::Array { type_name, .. }
            | DecodedCanonicalConstValue::Record { type_name, .. }
            | DecodedCanonicalConstValue::Variant { type_name, .. } => type_name.clone(),
            DecodedCanonicalConstValue::Boolean(_) => Box::from("bool"),
            DecodedCanonicalConstValue::Float { .. }
            | DecodedCanonicalConstValue::StaticCallable { .. } => return None,
        };
        Self::from_decoded_in_type(type_name, value, display)
    }

    /// Encodes `value` under an explicit `type_name` and verifies it round-trips.
    pub fn from_decoded_in_type(
        type_name: impl Into<Box<str>>,
        value: &DecodedCanonicalConstValue,
        display: impl Into<Box<str>>,
    ) -> Option<Self> {
        let encoding = encoding::encode(value)?;
        let result = Self::new(type_name, encoding, display);
        (!result.type_name.is_empty() && result.decode_encoding().as_ref() == Some(value))
            .then_some(result)
    }

    pub fn boolean(value: bool) -> Self {
        let (encoding, display) = if value {
            ("boolean4:true", "true")
        } else {
            ("boolean5:false", "false")
        };
        Self::new("bool", encoding, display)
    }

    pub fn new(
        type_name: impl Into<Box<str>>,
        encoding: impl Into<Box<str>>,
        display: impl Into<Box<str>>,
    ) -> Self {
        Self {
            type_name: type_name.into(),
            encoding: encoding.into(),
            display: display.into(),
        }
    }

    pub fn atom(&self) -> String {
        format!(
            "{PREFIX}{}:{}{}:{}{}:{}",
            self.type_name.len(),
            self.type_name,
            self.encoding.len(),
            self.encoding,
            self.display.len(),
            self.display,
        )
    }

    pub fn from_atom(atom: &str) -> Option<Self> {
        let mut rest = atom.strip_prefix(PREFIX)?;
        let type_name = take_length_delimited(&mut rest)?;
        let encoding = take_length_delimited(&mut rest)?;
        let display = take_length_delimited(&mut rest)?;
        if !rest.is_empty() {
            return None;
        }
        Some(Self::new(type_name, encoding, display))
    }

    pub fn identity(&self) -> CanonicalConstIdentity {
        CanonicalConstIdentity {
            type_name: self.type_name.clone(),
            encoding: self.encoding.clone(),
        }
    }

    pub fn decode_encoding(&self) -> Option<DecodedCanonicalConstValue> {
        decode_canonical_encoding(&self.encoding, false)
    }
}

fn decode_canonical_encoding(
    encoding: &str,
    declaration: bool,
) -> Option<DecodedCanonicalConstValue> {
    if encoding.len() > byte_limit(declaration) {
        return None;
    }
    let mut decoded_nodes = 0;
    decode_node(encoding, 0, &mut decoded_nodes, declaration)
}

fn framed(tag: &str, pieces: impl IntoIterator<Item = impl AsRef<str>>) -> String {
    use std::fmt::Write as _;

    let iter = pieces.into_iter();
    let mut encoding = String::with_capacity(tag.len() + iter.size_hint().0.saturating_mul(12));
    encoding.push_str(tag);
    for piece in iter {
        let piece = piece.as_ref();
        let _ = write!(encoding, "{}:{piece}", piece.len());
    }
    encoding
}

fn decode_node(
    encoding: &str,
    depth: usize,
    decoded_nodes: &mut usize,
    declaration: bool,
) -> Option<DecodedCanonicalConstValue> {
    if depth >= MAX_DECODE_DEPTH || *decoded_nodes >= node_limit(declaration) {
        return None;
    }
    *decoded_nodes += 1;

    if let Some(rest) = encoding.strip_prefix("float:") {
        if !declaration {
            return None;
        }
        let (format_name, spelling) = rest.split_once(':')?;
        let (format, expected_len) = match format_name {
            "f32" => (FloatFormat::F32, 8usize),
            "f64" => (FloatFormat::F64, 16usize),
            _ => return None,
        };
        let bits = parse_canonical_lowercase_hex(spelling, expected_len)?;
        return Some(DecodedCanonicalConstValue::Float { format, bits });
    }

    if let Some(mut rest) = encoding.strip_prefix("integer") {
        let type_name = take_canonical_piece(&mut rest)?;
        let spelling = take_canonical_piece(&mut rest)?;
        if type_name.is_empty() || !rest.is_empty() || !is_canonical_decimal(spelling) {
            return None;
        }
        // Parse the integer type once on decode so callers use typed metadata.
        let integer_type = LandedIntegerType::from_name(type_name)?;
        if integer_type.name() != type_name {
            return None;
        }
        let value = BigInt::from_decimal_str(spelling)?;
        if !integer_type.admits(&value) {
            return None;
        }
        return Some(DecodedCanonicalConstValue::Integer {
            integer_type,
            value,
        });
    }

    if let Some(mut rest) = encoding.strip_prefix("boolean") {
        let spelling = take_canonical_piece(&mut rest)?;
        if !rest.is_empty() {
            return None;
        }
        return boolean_literal_spelling(spelling).map(DecodedCanonicalConstValue::Boolean);
    }

    if let Some(mut rest) = encoding.strip_prefix("static-callable") {
        let declaration = take_canonical_piece(&mut rest)?;
        let application = take_canonical_piece(&mut rest)?;
        let requirement = take_canonical_piece(&mut rest)?;
        if declaration.is_empty() || !rest.is_empty() {
            return None;
        }
        return Some(DecodedCanonicalConstValue::StaticCallable {
            declaration: Box::from(declaration),
            application: (!application.is_empty()).then(|| Box::from(application)),
            requirement: (!requirement.is_empty()).then(|| Box::from(requirement)),
        });
    }

    if let Some(mut rest) = encoding.strip_prefix("array") {
        let type_name = take_canonical_piece(&mut rest)?;
        if type_name.is_empty() {
            return None;
        }
        let mut values = Vec::new();
        while !rest.is_empty() {
            let child = take_canonical_piece(&mut rest)?;
            let value = decode_node(child, depth + 1, decoded_nodes, declaration)?;
            values.try_reserve(1).ok()?;
            values.push(value);
        }
        return Some(DecodedCanonicalConstValue::Array {
            type_name: Box::from(type_name),
            values,
        });
    }

    if let Some(mut rest) = encoding.strip_prefix("record") {
        let type_name = take_canonical_piece(&mut rest)?;
        if type_name.is_empty() {
            return None;
        }
        let fields = decode_fields(&mut rest, depth, decoded_nodes, declaration)?;
        return Some(DecodedCanonicalConstValue::Record {
            type_name: Box::from(type_name),
            fields,
        });
    }

    if let Some(mut rest) = encoding.strip_prefix("variant") {
        let type_name = take_canonical_piece(&mut rest)?;
        let case_name = take_canonical_piece(&mut rest)?;
        if type_name.is_empty() || case_name.is_empty() {
            return None;
        }
        let fields = decode_fields(&mut rest, depth, decoded_nodes, declaration)?;
        return Some(DecodedCanonicalConstValue::Variant {
            type_name: Box::from(type_name),
            case_name: Box::from(case_name),
            fields,
        });
    }

    None
}

fn parse_canonical_lowercase_hex(spelling: &str, expected_len: usize) -> Option<u64> {
    if spelling.len() != expected_len {
        return None;
    }
    let mut bits = 0u64;
    for byte in spelling.bytes() {
        let nibble = match byte {
            b'0'..=b'9' => byte - b'0',
            b'a'..=b'f' => byte - b'a' + 10,
            _ => return None,
        };
        bits = (bits << 4) | u64::from(nibble);
    }
    Some(bits)
}

// Rejects leading zeros (`01`), explicit plus signs (`+1`), and negative zero
// (`-0`) so every integer has a single canonical decimal spelling.
fn is_canonical_decimal(spelling: &str) -> bool {
    let bytes = spelling.as_bytes();
    let digits = match bytes {
        [b'0'] => return true,
        [b'-', rest @ ..] => rest,
        _ => bytes,
    };
    matches!(digits.first(), Some(b'1'..=b'9'))
        && digits[1..].iter().all(|byte| byte.is_ascii_digit())
}

fn decode_fields(
    rest: &mut &str,
    depth: usize,
    decoded_nodes: &mut usize,
    declaration: bool,
) -> Option<Vec<(Box<str>, DecodedCanonicalConstValue)>> {
    let mut fields: Vec<(Box<str>, DecodedCanonicalConstValue)> = Vec::new();
    while !rest.is_empty() {
        let field_name = take_canonical_piece(rest)?;
        if field_name.is_empty() || fields.iter().any(|(existing, _)| &**existing == field_name) {
            return None;
        }
        let child = take_canonical_piece(rest)?;
        let value = decode_node(child, depth + 1, decoded_nodes, declaration)?;
        fields.try_reserve(1).ok()?;
        fields.push((Box::from(field_name), value));
    }
    Some(fields)
}

// Parses `<len>:<payload>` while rejecting leading zeros on `<len>` (e.g. `03:`)
// so every length-delimited piece has a unique canonical byte representation.
fn take_canonical_piece<'a>(rest: &mut &'a str) -> Option<&'a str> {
    let bytes = rest.as_bytes();
    let mut length = 0usize;
    let mut index = 0usize;
    while index < bytes.len() {
        let byte = bytes[index];
        if byte == b':' {
            break;
        }
        if !byte.is_ascii_digit() {
            return None;
        }
        if index == 1 && bytes[0] == b'0' {
            return None;
        }
        length = length
            .checked_mul(10)?
            .checked_add(usize::from(byte - b'0'))?;
        index += 1;
    }
    if index == 0 || index == bytes.len() {
        return None;
    }
    let payload = &rest[index + 1..];
    if payload.len() < length || !payload.is_char_boundary(length) {
        return None;
    }
    let (value, tail) = payload.split_at(length);
    *rest = tail;
    Some(value)
}

fn take_length_delimited(rest: &mut &str) -> Option<String> {
    let separator = rest.find(':')?;
    let length = rest[..separator].parse::<usize>().ok()?;
    let payload = &rest[separator + 1..];
    if !payload.is_char_boundary(length) || payload.len() < length {
        return None;
    }
    let (value, tail) = payload.split_at(length);
    *rest = tail;
    Some(value.to_owned())
}

#[cfg(test)]
mod tests;
