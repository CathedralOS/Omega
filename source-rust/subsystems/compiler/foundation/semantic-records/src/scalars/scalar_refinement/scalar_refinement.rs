use crate::{Proposition, PropositionContext, PropositionError, ScalarType, ValueId};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ScalarRefinement {
    carrier: ScalarType,
    predicate: Proposition,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScalarRefinementError {
    NotClosed,
    InvalidPredicate(PropositionError),
}

impl ScalarRefinement {
    pub const SUBJECT: ValueId = ValueId::FIRST;

    pub fn new(carrier: ScalarType, predicate: Proposition) -> Result<Self, ScalarRefinementError> {
        let mut remaining = 4096;
        let mut foreign_value = false;
        if predicate.visit_value_ids_bounded(&mut remaining, |value| {
            foreign_value |= value != Self::SUBJECT;
        }) != Some(true)
            || foreign_value
        {
            return Err(ScalarRefinementError::NotClosed);
        }
        let context = PropositionContext::from_value_types([(Self::SUBJECT, carrier)])
            .map_err(ScalarRefinementError::InvalidPredicate)?;
        context
            .validate(&predicate)
            .map_err(ScalarRefinementError::InvalidPredicate)?;
        Ok(Self { carrier, predicate })
    }

    pub fn carrier(&self) -> ScalarType {
        self.carrier
    }

    pub fn predicate(&self) -> &Proposition {
        &self.predicate
    }

    pub fn instantiate(&self, value: ValueId) -> Proposition {
        let mut predicate = self.predicate.clone();
        predicate.remap_value_ids(|_| value);
        predicate
    }
}

#[cfg(test)]
mod tests;
