//! Bottom-up properties of a node in the interned proposition DAG.
use semantic_vocabulary::{Proposition, ScalarTerm};

#[derive(Clone, Copy, Debug, Default, Hash)]
pub struct PropositionFeatures {
    pub symbolic_application: bool,
    pub cpu_supports: bool,
    /// A value equals a non-value expression that does not use that value.
    pub defines_value: bool,
}

impl PropositionFeatures {
    pub fn has_symbolic_application(term: &Proposition) -> bool {
        let mut symbolic = false;
        term.visit_scalar_terms(|term| {
            symbolic |= matches!(
                term,
                ScalarTerm::Application { .. } | ScalarTerm::DeclarationApplication { .. }
            );
        });
        symbolic
    }

    pub fn summarize(term: &Proposition, children: impl Iterator<Item = Self>) -> Self {
        let mut features = Self::default();
        match term {
            Proposition::Implication { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Universal { .. }
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::IsMere(_) => {
                for child in children {
                    features.symbolic_application |= child.symbolic_application;
                    features.cpu_supports |= child.cpu_supports;
                }
            }
            Proposition::CpuSupports(_) => features.cpu_supports = true,
            Proposition::Equal(ScalarTerm::Value { id, .. }, expression) => {
                features.symbolic_application = Self::has_symbolic_application(term);
                features.defines_value = !matches!(expression, ScalarTerm::Value { .. })
                    && !expression.any_value_id(|value| value == *id);
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {
                features.symbolic_application = Self::has_symbolic_application(term);
            }
        }
        features
    }
}
