//! Canonical list of public float operations and their source declaration forms.
//! Targets index by name; consumers verify form, source, signature, and contract.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatDeclarationForm {
    Machine,
    Operator,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FloatDeclaration {
    pub name: &'static str,
    pub form: FloatDeclarationForm,
}

macro_rules! declarations {
    ($($index:literal: $form:ident $name:literal),+ $(,)?) => {
        pub const CANONICAL_FLOAT_DECLARATIONS: [FloatDeclaration; 104] = [
            $(FloatDeclaration { name: $name, form: FloatDeclarationForm::$form }),+
        ];
        /// Name-only view of `CANONICAL_FLOAT_DECLARATIONS` for target tables.
        pub const CANONICAL_FLOAT_OPERATIONS: [&str; 104] = [$($name),+];

        pub fn declaration_form(name: &str) -> Option<FloatDeclarationForm> {
            match name {
                $($name => Some(FloatDeclarationForm::$form),)+
                _ => None,
            }
        }

        fn canonical_exact_entry(name: &str) -> Option<(usize, &'static str)> {
            match name {
                $($name => Some(($index, $name)),)+
                _ => None,
            }
        }
    };
}

declarations! {
    0: Machine "Float::add",
    1: Machine "Float::subtract",
    2: Machine "Float::multiply",
    3: Machine "Float::divide",
    4: Machine "Float::equal",
    5: Machine "Float::not_equal",
    6: Machine "Float::less",
    7: Machine "Float::less_or_equal",
    8: Machine "Float::greater",
    9: Machine "Float::greater_or_equal",
    10: Machine "F32::negate",
    11: Machine "F64::negate",
    12: Machine "F32::multiply_then_add",
    13: Machine "F64::multiply_then_add",
    14: Machine "F32::fused_multiply_add",
    15: Machine "F64::fused_multiply_add",
    16: Machine "F32::square_root",
    17: Machine "F64::square_root",
    18: Machine "F32::minimum",
    19: Machine "F64::minimum",
    20: Machine "F32::maximum",
    21: Machine "F64::maximum",
    22: Machine "F32::from_f64",
    23: Machine "F64::from_f32",
    24: Machine "F32::from_i8",
    25: Machine "F32::from_i16",
    26: Machine "F32::from_i32",
    27: Machine "F32::from_i64",
    28: Machine "F32::from_u8",
    29: Machine "F32::from_u16",
    30: Machine "F32::from_u32",
    31: Machine "F32::from_u64",
    32: Machine "F64::from_i8",
    33: Machine "F64::from_i16",
    34: Machine "F64::from_i32",
    35: Machine "F64::from_i64",
    36: Machine "F64::from_u8",
    37: Machine "F64::from_u16",
    38: Machine "F64::from_u32",
    39: Machine "F64::from_u64",
    40: Machine "I8::from_f32",
    41: Machine "I16::from_f32",
    42: Machine "I32::from_f32",
    43: Machine "I64::from_f32",
    44: Machine "U8::from_f32",
    45: Machine "U16::from_f32",
    46: Machine "U32::from_f32",
    47: Machine "U64::from_f32",
    48: Machine "I8::from_f64",
    49: Machine "I16::from_f64",
    50: Machine "I32::from_f64",
    51: Machine "I64::from_f64",
    52: Machine "U8::from_f64",
    53: Machine "U16::from_f64",
    54: Machine "U32::from_f64",
    55: Machine "U64::from_f64",
    56: Machine "F32::classify",
    57: Machine "F64::classify",
    58: Machine "F32::is_nan",
    59: Machine "F64::is_nan",
    60: Machine "F32::is_infinite",
    61: Machine "F64::is_infinite",
    62: Machine "F32::is_finite",
    63: Machine "F64::is_finite",
    64: Machine "F32::is_normal",
    65: Machine "F64::is_normal",
    66: Machine "F32::is_subnormal",
    67: Machine "F64::is_subnormal",
    68: Machine "F32::add_toward_zero",
    69: Machine "F64::add_toward_zero",
    70: Machine "F32::add_toward_positive",
    71: Machine "F64::add_toward_positive",
    72: Machine "F32::add_toward_negative",
    73: Machine "F64::add_toward_negative",
    74: Machine "F32::subtract_toward_zero",
    75: Machine "F64::subtract_toward_zero",
    76: Machine "F32::subtract_toward_positive",
    77: Machine "F64::subtract_toward_positive",
    78: Machine "F32::subtract_toward_negative",
    79: Machine "F64::subtract_toward_negative",
    80: Machine "F32::multiply_toward_zero",
    81: Machine "F64::multiply_toward_zero",
    82: Machine "F32::multiply_toward_positive",
    83: Machine "F64::multiply_toward_positive",
    84: Machine "F32::multiply_toward_negative",
    85: Machine "F64::multiply_toward_negative",
    86: Machine "F32::divide_toward_zero",
    87: Machine "F64::divide_toward_zero",
    88: Machine "F32::divide_toward_positive",
    89: Machine "F64::divide_toward_positive",
    90: Machine "F32::divide_toward_negative",
    91: Machine "F64::divide_toward_negative",
    92: Machine "F32::square_root_toward_zero",
    93: Machine "F64::square_root_toward_zero",
    94: Machine "F32::square_root_toward_positive",
    95: Machine "F64::square_root_toward_positive",
    96: Machine "F32::square_root_toward_negative",
    97: Machine "F64::square_root_toward_negative",
    98: Machine "F32::fused_multiply_add_toward_zero",
    99: Machine "F64::fused_multiply_add_toward_zero",
    100: Machine "F32::fused_multiply_add_toward_positive",
    101: Machine "F64::fused_multiply_add_toward_positive",
    102: Machine "F32::fused_multiply_add_toward_negative",
    103: Machine "F64::fused_multiply_add_toward_negative",
}

#[cfg(test)]
mod tests;

/// Extracts the canonical `Owner::operation` name from a requirement identity
/// (such as `operator::F32::negate(...)` or escaped operator-family paths) by
/// finding the longest match bounded by non-identifier characters.
pub fn canonical_float_operation_name(requirement: &str) -> Option<&'static str> {
    let requirement_bytes = requirement.as_bytes();
    let is_identifier_byte = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    let mut best_match: Option<(usize, &'static str)> = None;
    let mut separator_byte_index = 0usize;
    while separator_byte_index + 1 < requirement_bytes.len() {
        if requirement_bytes[separator_byte_index] == b':'
            && requirement_bytes[separator_byte_index + 1] == b':'
        {
            let mut name_start = separator_byte_index;
            while name_start > 0 && is_identifier_byte(requirement_bytes[name_start - 1]) {
                name_start -= 1;
            }
            let mut name_end = separator_byte_index + 2;
            while name_end < requirement_bytes.len()
                && is_identifier_byte(requirement_bytes[name_end])
            {
                name_end += 1;
            }
            if name_start < separator_byte_index
                && separator_byte_index + 2 < name_end
                && let Some((catalog_index, canonical)) =
                    canonical_exact_entry(&requirement[name_start..name_end])
            {
                let prefer_candidate = match best_match {
                    None => true,
                    Some((best_catalog_index, best_name)) => {
                        canonical.len() > best_name.len()
                            || (canonical.len() == best_name.len()
                                && catalog_index > best_catalog_index)
                    }
                };
                if prefer_candidate {
                    best_match = Some((catalog_index, canonical));
                }
            }
            separator_byte_index += 2;
        } else {
            separator_byte_index += 1;
        }
    }
    best_match.map(|(_, canonical)| canonical)
}

/// Bundled core Omega machine implementing a canonical float operation while
/// proving its `FloatSemantics` contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CheckedFloatMachine {
    /// Bundled core library file declaring the machine.
    pub file: crate::bundled_files::BundledFile,
    /// Declaration path of the machine inside `file`.
    pub machine: &'static str,
}

/// Target support for a canonical float operation, used during source closure
/// without ABI or ISA details.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NumericOperationSupport {
    /// Implemented directly by a compiler native intrinsic.
    CatalogIntrinsic,
    /// Implemented by a checked Omega machine meeting the operation's contract.
    CheckedMachine(CheckedFloatMachine),
    /// Unsupported on this target, with the reason.
    Unsupported(&'static str),
}

/// Target's declared support for numeric operations. Source closure checks
/// support and checked-machine implementations; native planning handles ISA
/// selection and calling/control-state checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NumericTargetCapabilities {
    pub target: &'static str,
    pub operations: Vec<(&'static str, NumericOperationSupport)>,
}

impl NumericTargetCapabilities {
    pub fn support_for(&self, requirement: &str) -> Option<NumericOperationSupport> {
        let name = canonical_float_operation_name(requirement)?;
        self.operations
            .iter()
            .find(|(operation, _)| *operation == name)
            .map(|(_, support)| *support)
    }
}
