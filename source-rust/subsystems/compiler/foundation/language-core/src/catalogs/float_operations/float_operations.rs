// We define the canonical table of 104 public float operations
// (`CANONICAL_FLOAT_DECLARATIONS` and its parallel name-only view
// `CANONICAL_FLOAT_OPERATIONS`), indexed by dense `FloatOperationId(u8)`.
// `canonical_float_declaration` extracts the designated declaration from bare,
// `toolchain::`, `operator::`, or `named-callable(...)` requirement spellings
// while rejecting arguments or trailing tokens that try to smuggle a second
// candidate. `NumericTargetCapabilities` maps each `FloatOperationId` to its
// target support mode (`CatalogIntrinsic`, `CheckedMachine`, or `Unsupported`).

// Scope boundary: source closure uses `NumericTargetCapabilities` to verify
// support and checked-machine realizations without ABI or ISA details; native
// planning handles ISA selection and floating-point control-state checks.

// Provenance: declaration-form and requirement-parsing unit tests live in
// `tests.rs` beside this file.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatDeclarationForm {
    Machine,
    Operator,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatOperationKind {
    Scalar,
    Directed,
    Fused,
    DirectedFused,
    MultiplyThenAddF32,
    MultiplyThenAddF64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatCarrier {
    Float,
    F32,
    F64,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FloatOperationId(u8);

impl FloatOperationId {
    pub fn index(self) -> usize {
        usize::from(self.0)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FloatDeclaration {
    pub id: FloatOperationId, // Dense index into `CANONICAL_FLOAT_DECLARATIONS` and `NumericTargetCapabilities::operations`.
    pub owner: FloatCarrier,
    pub owner_name: &'static str,
    pub member: &'static str,
    pub conversion_source: Option<FloatCarrier>, // `Some` only for `from_*` conversion operations.
    pub kind: FloatOperationKind,
    pub name: &'static str, // Canonical `Owner::member` spelling.
    pub form: FloatDeclarationForm,
}

macro_rules! declarations {
    ($($index:literal: $form:ident $kind:ident $owner:ident :: $member:ident $(from $source:ident)?),+ $(,)?) => {
        pub const CANONICAL_FLOAT_DECLARATIONS: [FloatDeclaration; 104] = [
            $(FloatDeclaration {
                id: FloatOperationId($index),
                owner: FloatCarrier::$owner,
                owner_name: stringify!($owner),
                member: stringify!($member),
                conversion_source: declarations!(@source $($source)?),
                kind: FloatOperationKind::$kind,
                name: concat!(stringify!($owner), "::", stringify!($member)),
                form: FloatDeclarationForm::$form,
            }),+
        ];
        /// Name-only view of `CANONICAL_FLOAT_DECLARATIONS` for target tables.
        pub const CANONICAL_FLOAT_OPERATIONS: [&str; 104] = [$(CANONICAL_FLOAT_DECLARATIONS[$index].name),+];

        pub fn declaration_form(name: &str) -> Option<FloatDeclarationForm> {
            canonical_exact_entry(name).map(|declaration| declaration.form)
        }

        pub fn canonical_exact_entry(name: &str) -> Option<FloatDeclaration> {
            match name {
                $(concat!(stringify!($owner), "::", stringify!($member)) => Some(CANONICAL_FLOAT_DECLARATIONS[$index]),)+
                _ => None,
            }
        }
    };
    (@source $source:ident) => { Some(FloatCarrier::$source) };
    (@source) => { None };
}

declarations! {
    0: Machine Scalar Float::add,
    1: Machine Scalar Float::subtract,
    2: Machine Scalar Float::multiply,
    3: Machine Scalar Float::divide,
    4: Machine Scalar Float::equal,
    5: Machine Scalar Float::not_equal,
    6: Machine Scalar Float::less,
    7: Machine Scalar Float::less_or_equal,
    8: Machine Scalar Float::greater,
    9: Machine Scalar Float::greater_or_equal,
    10: Machine Scalar F32::negate,
    11: Machine Scalar F64::negate,
    12: Machine MultiplyThenAddF32 F32::multiply_then_add,
    13: Machine MultiplyThenAddF64 F64::multiply_then_add,
    14: Machine Fused F32::fused_multiply_add,
    15: Machine Fused F64::fused_multiply_add,
    16: Machine Scalar F32::square_root,
    17: Machine Scalar F64::square_root,
    18: Machine Scalar F32::minimum,
    19: Machine Scalar F64::minimum,
    20: Machine Scalar F32::maximum,
    21: Machine Scalar F64::maximum,
    22: Machine Scalar F32::from_f64 from F64,
    23: Machine Scalar F64::from_f32 from F32,
    24: Machine Scalar F32::from_i8 from I8,
    25: Machine Scalar F32::from_i16 from I16,
    26: Machine Scalar F32::from_i32 from I32,
    27: Machine Scalar F32::from_i64 from I64,
    28: Machine Scalar F32::from_u8 from U8,
    29: Machine Scalar F32::from_u16 from U16,
    30: Machine Scalar F32::from_u32 from U32,
    31: Machine Scalar F32::from_u64 from U64,
    32: Machine Scalar F64::from_i8 from I8,
    33: Machine Scalar F64::from_i16 from I16,
    34: Machine Scalar F64::from_i32 from I32,
    35: Machine Scalar F64::from_i64 from I64,
    36: Machine Scalar F64::from_u8 from U8,
    37: Machine Scalar F64::from_u16 from U16,
    38: Machine Scalar F64::from_u32 from U32,
    39: Machine Scalar F64::from_u64 from U64,
    40: Machine Scalar I8::from_f32 from F32,
    41: Machine Scalar I16::from_f32 from F32,
    42: Machine Scalar I32::from_f32 from F32,
    43: Machine Scalar I64::from_f32 from F32,
    44: Machine Scalar U8::from_f32 from F32,
    45: Machine Scalar U16::from_f32 from F32,
    46: Machine Scalar U32::from_f32 from F32,
    47: Machine Scalar U64::from_f32 from F32,
    48: Machine Scalar I8::from_f64 from F64,
    49: Machine Scalar I16::from_f64 from F64,
    50: Machine Scalar I32::from_f64 from F64,
    51: Machine Scalar I64::from_f64 from F64,
    52: Machine Scalar U8::from_f64 from F64,
    53: Machine Scalar U16::from_f64 from F64,
    54: Machine Scalar U32::from_f64 from F64,
    55: Machine Scalar U64::from_f64 from F64,
    56: Machine Scalar F32::classify,
    57: Machine Scalar F64::classify,
    58: Machine Scalar F32::is_nan,
    59: Machine Scalar F64::is_nan,
    60: Machine Scalar F32::is_infinite,
    61: Machine Scalar F64::is_infinite,
    62: Machine Scalar F32::is_finite,
    63: Machine Scalar F64::is_finite,
    64: Machine Scalar F32::is_normal,
    65: Machine Scalar F64::is_normal,
    66: Machine Scalar F32::is_subnormal,
    67: Machine Scalar F64::is_subnormal,
    68: Machine Directed F32::add_toward_zero,
    69: Machine Directed F64::add_toward_zero,
    70: Machine Directed F32::add_toward_positive,
    71: Machine Directed F64::add_toward_positive,
    72: Machine Directed F32::add_toward_negative,
    73: Machine Directed F64::add_toward_negative,
    74: Machine Directed F32::subtract_toward_zero,
    75: Machine Directed F64::subtract_toward_zero,
    76: Machine Directed F32::subtract_toward_positive,
    77: Machine Directed F64::subtract_toward_positive,
    78: Machine Directed F32::subtract_toward_negative,
    79: Machine Directed F64::subtract_toward_negative,
    80: Machine Directed F32::multiply_toward_zero,
    81: Machine Directed F64::multiply_toward_zero,
    82: Machine Directed F32::multiply_toward_positive,
    83: Machine Directed F64::multiply_toward_positive,
    84: Machine Directed F32::multiply_toward_negative,
    85: Machine Directed F64::multiply_toward_negative,
    86: Machine Directed F32::divide_toward_zero,
    87: Machine Directed F64::divide_toward_zero,
    88: Machine Directed F32::divide_toward_positive,
    89: Machine Directed F64::divide_toward_positive,
    90: Machine Directed F32::divide_toward_negative,
    91: Machine Directed F64::divide_toward_negative,
    92: Machine Directed F32::square_root_toward_zero,
    93: Machine Directed F64::square_root_toward_zero,
    94: Machine Directed F32::square_root_toward_positive,
    95: Machine Directed F64::square_root_toward_positive,
    96: Machine Directed F32::square_root_toward_negative,
    97: Machine Directed F64::square_root_toward_negative,
    98: Machine DirectedFused F32::fused_multiply_add_toward_zero,
    99: Machine DirectedFused F64::fused_multiply_add_toward_zero,
    100: Machine DirectedFused F32::fused_multiply_add_toward_positive,
    101: Machine DirectedFused F64::fused_multiply_add_toward_positive,
    102: Machine DirectedFused F32::fused_multiply_add_toward_negative,
    103: Machine DirectedFused F64::fused_multiply_add_toward_negative,
}

#[cfg(test)]
mod tests;

/// Decode a single canonical requirement. Only the designated declaration
/// position can supply the operation. Arguments cannot introduce a candidate.
pub fn canonical_float_declaration(requirement: &str) -> Option<FloatDeclaration> {
    if let Some(exact) = canonical_exact_entry(requirement) {
        return Some(exact);
    }
    if let Some(toolchain) = requirement.strip_prefix("toolchain::") {
        return canonical_exact_entry(toolchain);
    }
    if let Some((operation, parameters)) = requirement.split_once('(')
        && operation != "named-callable"
    {
        let operation = operation.strip_prefix("operator::").unwrap_or(operation);
        if !closed_parameters(parameters) {
            return None;
        }
        return canonical_exact_entry(operation);
    }
    let callable =
        requirement.strip_prefix(r"named-callable(path(nominal\(toolchain-owner\,path\(")?;
    let (operation, parameters) = callable.split_once(r"\)\)),parameters(")?;
    closed_parameters(parameters.strip_suffix(')')?).then(|| canonical_exact_entry(operation))?
}

// Starts at `depth = 1` because the caller already consumed the opening `(`,
// and rejects trailing text after the matching `)` by failing if `depth` hits
// zero before the final byte.
fn closed_parameters(parameters: &str) -> bool {
    let mut depth = 1usize;
    for byte in parameters.bytes() {
        if depth == 0 {
            return false;
        }
        match byte {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
    }
    depth == 0
}

pub fn canonical_float_operation_name(requirement: &str) -> Option<&'static str> {
    canonical_float_declaration(requirement).map(|operation| operation.name)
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
    pub operations: Vec<NumericOperationSupport>, // Indexed by `FloatOperationId::index()`.
}

impl NumericTargetCapabilities {
    pub fn support_for(&self, requirement: &str) -> Option<NumericOperationSupport> {
        self.support_for_operation(canonical_float_declaration(requirement)?.id)
    }

    pub fn support_for_operation(
        &self,
        operation: FloatOperationId,
    ) -> Option<NumericOperationSupport> {
        self.operations.get(operation.index()).copied()
    }
}
