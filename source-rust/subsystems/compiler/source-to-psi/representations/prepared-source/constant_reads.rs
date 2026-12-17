/// One constant the declarations of an accepted module name.
///
/// `declaration` is where the constant is declared, kept as source so a
/// frontier typed later can find the same declaration; `None` when the
/// constant has no authored source to rejoin. `value` is what the judged
/// source recorded for it, `None` when no stage had evaluated it. `name` is
/// for messages only.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstantRead {
    pub name: String,
    pub declaration: Option<source_admission::RetainedDeclaration>,
    pub value: Option<numeric_literals::EvaluatedConstant>,
}

impl ConstantRead {
    pub fn from_evaluated(
        name: impl Into<String>,
        declaration: Option<source_admission::RetainedDeclaration>,
        value: Option<numeric_literals::EvaluatedConstant>,
    ) -> Self {
        Self {
            name: name.into(),
            declaration,
            value,
        }
    }
}
