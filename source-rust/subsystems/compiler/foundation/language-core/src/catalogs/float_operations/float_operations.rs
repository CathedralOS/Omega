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
    ($($form:ident $name:literal),+ $(,)?) => {
        pub const CANONICAL_FLOAT_DECLARATIONS: [FloatDeclaration; 104] = [
            $(FloatDeclaration { name: $name, form: FloatDeclarationForm::$form }),+
        ];
        /// Name-only view of `CANONICAL_FLOAT_DECLARATIONS` for target tables.
        pub const CANONICAL_FLOAT_OPERATIONS: [&str; 104] = [$($name),+];
    };
}

declarations! {
    Machine "Float::add",
    Machine "Float::subtract",
    Machine "Float::multiply",
    Machine "Float::divide",
    Machine "Float::equal",
    Machine "Float::not_equal",
    Machine "Float::less",
    Machine "Float::less_or_equal",
    Machine "Float::greater",
    Machine "Float::greater_or_equal",
    Machine "F32::negate",
    Machine "F64::negate",
    Machine "F32::multiply_then_add",
    Machine "F64::multiply_then_add",
    Machine "F32::fused_multiply_add",
    Machine "F64::fused_multiply_add",
    Machine "F32::square_root",
    Machine "F64::square_root",
    Machine "F32::minimum",
    Machine "F64::minimum",
    Machine "F32::maximum",
    Machine "F64::maximum",
    Machine "F32::from_f64",
    Machine "F64::from_f32",
    Machine "F32::from_i8",
    Machine "F32::from_i16",
    Machine "F32::from_i32",
    Machine "F32::from_i64",
    Machine "F32::from_u8",
    Machine "F32::from_u16",
    Machine "F32::from_u32",
    Machine "F32::from_u64",
    Machine "F64::from_i8",
    Machine "F64::from_i16",
    Machine "F64::from_i32",
    Machine "F64::from_i64",
    Machine "F64::from_u8",
    Machine "F64::from_u16",
    Machine "F64::from_u32",
    Machine "F64::from_u64",
    Machine "I8::from_f32",
    Machine "I16::from_f32",
    Machine "I32::from_f32",
    Machine "I64::from_f32",
    Machine "U8::from_f32",
    Machine "U16::from_f32",
    Machine "U32::from_f32",
    Machine "U64::from_f32",
    Machine "I8::from_f64",
    Machine "I16::from_f64",
    Machine "I32::from_f64",
    Machine "I64::from_f64",
    Machine "U8::from_f64",
    Machine "U16::from_f64",
    Machine "U32::from_f64",
    Machine "U64::from_f64",
    Machine "F32::classify",
    Machine "F64::classify",
    Machine "F32::is_nan",
    Machine "F64::is_nan",
    Machine "F32::is_infinite",
    Machine "F64::is_infinite",
    Machine "F32::is_finite",
    Machine "F64::is_finite",
    Machine "F32::is_normal",
    Machine "F64::is_normal",
    Machine "F32::is_subnormal",
    Machine "F64::is_subnormal",
    Machine "F32::add_toward_zero",
    Machine "F64::add_toward_zero",
    Machine "F32::add_toward_positive",
    Machine "F64::add_toward_positive",
    Machine "F32::add_toward_negative",
    Machine "F64::add_toward_negative",
    Machine "F32::subtract_toward_zero",
    Machine "F64::subtract_toward_zero",
    Machine "F32::subtract_toward_positive",
    Machine "F64::subtract_toward_positive",
    Machine "F32::subtract_toward_negative",
    Machine "F64::subtract_toward_negative",
    Machine "F32::multiply_toward_zero",
    Machine "F64::multiply_toward_zero",
    Machine "F32::multiply_toward_positive",
    Machine "F64::multiply_toward_positive",
    Machine "F32::multiply_toward_negative",
    Machine "F64::multiply_toward_negative",
    Machine "F32::divide_toward_zero",
    Machine "F64::divide_toward_zero",
    Machine "F32::divide_toward_positive",
    Machine "F64::divide_toward_positive",
    Machine "F32::divide_toward_negative",
    Machine "F64::divide_toward_negative",
    Machine "F32::square_root_toward_zero",
    Machine "F64::square_root_toward_zero",
    Machine "F32::square_root_toward_positive",
    Machine "F64::square_root_toward_positive",
    Machine "F32::square_root_toward_negative",
    Machine "F64::square_root_toward_negative",
    Machine "F32::fused_multiply_add_toward_zero",
    Machine "F64::fused_multiply_add_toward_zero",
    Machine "F32::fused_multiply_add_toward_positive",
    Machine "F64::fused_multiply_add_toward_positive",
    Machine "F32::fused_multiply_add_toward_negative",
    Machine "F64::fused_multiply_add_toward_negative",
}

pub fn declaration_form(name: &str) -> Option<FloatDeclarationForm> {
    CANONICAL_FLOAT_DECLARATIONS
        .iter()
        .find(|row| row.name == name)
        .map(|row| row.form)
}

#[cfg(test)]
mod tests;

/// Extracts the canonical `Owner::operation` name from a requirement identity
/// (such as `operator::F32::negate(...)` or escaped operator-family paths) by
/// finding the longest match bounded by non-identifier characters.
pub fn canonical_float_operation_name(requirement: &str) -> Option<&'static str> {
    let identifier = |c: char| c.is_ascii_alphanumeric() || c == '_';
    CANONICAL_FLOAT_OPERATIONS
        .iter()
        .copied()
        .filter(|canonical| {
            requirement.match_indices(canonical).any(|(start, _)| {
                let before = requirement[..start].chars().next_back();
                let after = requirement[start + canonical.len()..].chars().next();
                before.is_none_or(|c| !identifier(c)) && after.is_none_or(|c| !identifier(c))
            })
        })
        .max_by_key(|canonical| canonical.len())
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
