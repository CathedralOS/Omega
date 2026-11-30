use crate::proposition::{PropositionError, ScalarTerm};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ProofFormalScope {
    Invocation,
    Block,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum MathematicalArgument {
    Formal {
        position: u32,
    },
    Scalar {
        type_identity: String,
        term: ScalarTerm,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ProofTerm {
    Mathematical {
        type_identity: String,
        certificate: Vec<u8>,
    },
    MathematicalApplication {
        type_identity: String,
        certificate: Vec<u8>,
        arguments: Vec<MathematicalArgument>,
        formal_scope: ProofFormalScope,
    },
    Array {
        type_identity: String,
        elements: Vec<ProofTerm>,
    },
    Construction {
        type_identity: String,
        case_identity: Option<String>,
        fields: Vec<ProofTermField>,
    },
    Formal {
        position: u32,
    },
    InvocationFormal {
        position: u32,
    },
    Scalar(ScalarTerm),
    Projection {
        type_identity: String,
        formal_position: u32,
        fields: Vec<String>,
    },
}

impl ProofTerm {
    pub fn visit_value_ids(&self, mut visit: impl FnMut(crate::ValueId) -> bool) -> bool {
        let mut pending = vec![self];
        while let Some(term) = pending.pop() {
            match term {
                Self::Scalar(term) => {
                    if !term.visit_value_ids(&mut visit) {
                        return false;
                    }
                }
                Self::Construction { fields, .. } => {
                    pending.extend(fields.iter().rev().map(|field| &field.term))
                }
                Self::Array { elements, .. } => pending.extend(elements.iter().rev()),
                Self::MathematicalApplication { arguments, .. } => {
                    for argument in arguments {
                        if let MathematicalArgument::Scalar { term, .. } = argument
                            && !term.visit_value_ids(&mut visit)
                        {
                            return false;
                        }
                    }
                }
                Self::Mathematical { .. }
                | Self::Formal { .. }
                | Self::InvocationFormal { .. }
                | Self::Projection { .. } => {}
            }
        }
        true
    }

    pub fn validate(&self) -> Result<(), PropositionError> {
        let mut pending = vec![self];
        while let Some(term) = pending.pop() {
            term.validate_node()?;
            match term {
                ProofTerm::Construction { fields, .. } => {
                    pending.extend(fields.iter().rev().map(|field| &field.term));
                }
                ProofTerm::Array { elements, .. } => pending.extend(elements.iter().rev()),
                _ => {}
            }
        }
        Ok(())
    }

    /// Checks this term's own fields; nested proof terms are checked by
    /// their own `validate_node` call.
    pub fn validate_node(&self) -> Result<(), PropositionError> {
        match self {
            ProofTerm::Construction {
                type_identity,
                case_identity,
                fields,
            } => {
                if type_identity.is_empty() {
                    return Err(PropositionError::EmptyProofTermTypeIdentity);
                }
                if case_identity.as_deref().is_some_and(str::is_empty) {
                    return Err(PropositionError::EmptyProofTermCaseIdentity);
                }
                if fields.iter().any(|field| field.field_identity.is_empty()) {
                    return Err(PropositionError::EmptyProofTermFieldIdentity);
                }
            }
            ProofTerm::Array { type_identity, .. } => {
                if type_identity.is_empty() {
                    return Err(PropositionError::EmptyProofTermTypeIdentity);
                }
            }
            ProofTerm::Mathematical {
                type_identity,
                certificate,
            } => {
                if type_identity.is_empty() || certificate.is_empty() {
                    return Err(PropositionError::EmptyProofTermTypeIdentity);
                }
            }
            ProofTerm::MathematicalApplication {
                type_identity,
                certificate,
                arguments,
                ..
            } => {
                if type_identity.is_empty() || certificate.is_empty() || arguments.is_empty() {
                    return Err(PropositionError::EmptyProofTermTypeIdentity);
                }
                for argument in arguments {
                    if let MathematicalArgument::Scalar {
                        type_identity,
                        term,
                    } = argument
                    {
                        if type_identity.is_empty() {
                            return Err(PropositionError::EmptyProofTermTypeIdentity);
                        }
                        term.validate()?;
                    }
                }
            }
            ProofTerm::Formal { .. } | ProofTerm::InvocationFormal { .. } => {}
            ProofTerm::Projection {
                type_identity,
                fields,
                ..
            } => {
                if type_identity.is_empty()
                    || fields.is_empty()
                    || fields.iter().any(String::is_empty)
                {
                    return Err(PropositionError::EmptyProofTermTypeIdentity);
                }
            }
            ProofTerm::Scalar(term) => term.validate()?,
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ProofTermField {
    pub field_identity: String,
    pub term: ProofTerm,
}

impl ProofTermField {
    pub fn validate(&self) -> Result<(), PropositionError> {
        if self.field_identity.is_empty() {
            return Err(PropositionError::EmptyProofTermFieldIdentity);
        }
        self.term.validate()
    }
}
