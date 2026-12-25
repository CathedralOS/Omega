// Defines `CodecError`, the shared error type for wire framing, canonical
// order, structural-foundation, and host resource-limit refusals.
use semantic_vocabulary::PropositionError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CodecError {
    InvalidMagic,
    UnsupportedFormatMarker(u16),
    UnsupportedVocabularyMarker(u16),
    UnexpectedEnd,
    TrailingBytes(usize),
    InvalidBoolean(u8),
    InvalidTag(&'static str, u8),
    ZeroIdentity(&'static str),
    CollectionTooLong(&'static str),
    NonCanonicalOrder(&'static str),
    NonCanonicalEncoding,
    NestedConjunction,
    NestedDisjunction,
    /// A term-table row names its own or a later entry.
    TermTableForwardReference(&'static str),
    /// A term-table row names entries other than the unconsumed ones
    /// immediately before it, or a single-term table has other than one root.
    NonCanonicalTermTable(&'static str),
    StringTooLong(&'static str),
    InvalidUtf8(&'static str),
    MalformedStructuralFoundation(&'static str),
    MalformedWriteFrame(Box<str>),
    MalformedCallableResult {
        machine: Option<semantic_vocabulary::MachineId>,
        reason: Box<str>,
    },
    MalformedRanking(&'static str),
    MalformedScalarReturnFoundation {
        machine: Box<str>,
        domain: Box<str>,
        edge: semantic_vocabulary::EdgeId,
        source: semantic_vocabulary::ValueId,
        result: semantic_vocabulary::ValueId,
        reason: Box<str>,
    },
    MalformedOperationFoundation {
        machine: Box<str>,
        state: Box<str>,
        block: semantic_vocabulary::BlockId,
        operation: semantic_vocabulary::OperationId,
        reason: &'static str,
    },
    MalformedStructuralOperation {
        machine: Box<str>,
        operation: semantic_vocabulary::OperationId,
        reason: Box<str>,
    },
    AccessPlan(Box<str>),
    NativeLayout(Box<str>),
    AccessViewPlan(terminal_psi::access::AccessViewPlanError),
    AccessRamCorrespondence(Box<str>),
    AccessViewInput(terminal_psi::access::AccessViewInputError),
    MalformedMathematicalProofEvidence(&'static str),
    InvalidOperationEvidence(Box<str>),
    InvalidIdentityFormation(Box<str>),
    MalformedProposition(PropositionError),
    IntegerWidthClosure(semantic_vocabulary::IntegerWidthClosureError),
    /// The encoded input is larger than the receiving host admits. This is a
    /// resource refusal, not malformed input.
    InputTooLarge {
        limit: u64,
        actual: u64,
    },
    /// Loading would exceed the receiving host's overall work budget in the
    /// named phase. This is a resource refusal, not malformed input or a
    /// failed semantic check.
    LoadWorkExhausted {
        phase: &'static str,
        limit: u64,
    },
}

impl CodecError {
    /// Whether a receiving host's resource limit refused the input, as opposed
    /// to the input being malformed or semantically refused.
    pub const fn is_resource_refusal(&self) -> bool {
        matches!(
            self,
            Self::InputTooLarge { .. } | Self::LoadWorkExhausted { .. }
        )
    }
}

impl std::fmt::Display for CodecError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidMagic => formatter.write_str("invalid Psi header"),
            Self::UnsupportedFormatMarker(marker) => {
                write!(formatter, "unsupported format {marker}")
            }
            Self::UnsupportedVocabularyMarker(marker) => {
                write!(formatter, "unsupported vocabulary {marker}")
            }
            Self::UnexpectedEnd => formatter.write_str("unexpected end of Psi data"),
            Self::TrailingBytes(count) => write!(formatter, "{count} trailing bytes"),
            Self::InvalidBoolean(value) => write!(formatter, "invalid Boolean byte {value}"),
            Self::InvalidTag(field, tag) => write!(formatter, "invalid {field} tag {tag}"),
            Self::ZeroIdentity(field) => write!(formatter, "{field} identity must be nonzero"),
            Self::CollectionTooLong(field) => write!(formatter, "too many entries in {field}"),
            Self::NonCanonicalOrder(field) => write!(formatter, "{field} entries are out of order"),
            Self::NonCanonicalEncoding => formatter.write_str("noncanonical Psi encoding"),
            Self::NestedConjunction => formatter.write_str("nested conjunction"),
            Self::NestedDisjunction => formatter.write_str("nested disjunction"),
            Self::TermTableForwardReference(field) => {
                write!(formatter, "forward reference in {field} term table")
            }
            Self::NonCanonicalTermTable(field) => {
                write!(formatter, "noncanonical {field} term table")
            }
            Self::StringTooLong(field) => write!(formatter, "{field} string is too long"),
            Self::InvalidUtf8(field) => write!(formatter, "invalid UTF-8 in {field}"),
            Self::MalformedStructuralFoundation(reason)
            | Self::MalformedRanking(reason)
            | Self::MalformedMathematicalProofEvidence(reason) => formatter.write_str(reason),
            Self::MalformedWriteFrame(reason)
            | Self::AccessPlan(reason)
            | Self::NativeLayout(reason)
            | Self::AccessRamCorrespondence(reason)
            | Self::InvalidOperationEvidence(reason)
            | Self::InvalidIdentityFormation(reason) => formatter.write_str(reason),
            Self::MalformedCallableResult { machine, reason } => {
                if let Some(machine) = machine {
                    write!(formatter, "machine {}: ", machine.get())?;
                }
                write!(formatter, "invalid callable result: {reason}")
            }
            Self::MalformedScalarReturnFoundation {
                machine,
                domain,
                edge,
                source,
                result,
                reason,
            } => write!(
                formatter,
                "{machine} returns value {} as {} on edge {} in {domain}: {reason}",
                source.get(),
                result.get(),
                edge.get()
            ),
            Self::MalformedOperationFoundation {
                machine,
                state,
                block,
                operation,
                reason,
            } => write!(
                formatter,
                "{machine} state {state}, block {}, operation {}: {reason}",
                block.get(),
                operation.get()
            ),
            Self::MalformedStructuralOperation {
                machine,
                operation,
                reason,
            } => write!(
                formatter,
                "{machine} operation {}: {reason}",
                operation.get()
            ),
            Self::AccessViewPlan(error) => {
                use terminal_psi::access::AccessViewPlanError;
                match error {
                    AccessViewPlanError::InputMissing {
                        machine,
                        runtime_position,
                    } => write!(
                        formatter,
                        "missing access view input {runtime_position} in machine {}",
                        machine.get()
                    ),
                    AccessViewPlanError::InputOutOfOrder {
                        machine,
                        runtime_position,
                    } => write!(
                        formatter,
                        "access view input {runtime_position} is out of order in machine {}",
                        machine.get()
                    ),
                    AccessViewPlanError::DuplicateCarrier => {
                        formatter.write_str("duplicate view carrier")
                    }
                    AccessViewPlanError::DuplicateAccessor => {
                        formatter.write_str("duplicate view accessor")
                    }
                    AccessViewPlanError::CarrierMissing => {
                        formatter.write_str("missing view carrier")
                    }
                    AccessViewPlanError::SchemaMissing => {
                        formatter.write_str("missing view schema")
                    }
                    AccessViewPlanError::CarrierNotRecord => {
                        formatter.write_str("view carrier must be a record")
                    }
                    AccessViewPlanError::SchemaNotRecord => {
                        formatter.write_str("view schema must be a record")
                    }
                    AccessViewPlanError::IdentityMissing => {
                        formatter.write_str("missing view identity")
                    }
                    AccessViewPlanError::ViewIdentityMismatch => {
                        formatter.write_str("view identities differ")
                    }
                    AccessViewPlanError::InputPlanMismatch => {
                        formatter.write_str("view input differs from the plan")
                    }
                    AccessViewPlanError::FieldSlotMismatch => {
                        formatter.write_str("view field slots differ")
                    }
                    AccessViewPlanError::ViewFieldMismatch => {
                        formatter.write_str("view fields differ")
                    }
                    AccessViewPlanError::SchemaFieldMismatch => {
                        formatter.write_str("schema fields differ")
                    }
                    AccessViewPlanError::AccessorMissing => {
                        formatter.write_str("missing view accessor")
                    }
                    AccessViewPlanError::DuplicateBoundary => {
                        formatter.write_str("duplicate view boundary")
                    }
                    AccessViewPlanError::BoundaryMissing => {
                        formatter.write_str("missing view boundary")
                    }
                    AccessViewPlanError::BoundaryCarrierMismatch => {
                        formatter.write_str("boundary carriers differ")
                    }
                    AccessViewPlanError::OperationNotAdmitted => {
                        formatter.write_str("view operation is not admitted")
                    }
                    AccessViewPlanError::OperationSignatureMismatch => {
                        formatter.write_str("view operation signatures differ")
                    }
                    AccessViewPlanError::CarrierStorageMismatch => {
                        formatter.write_str("view carrier storage differs")
                    }
                }
            }
            Self::AccessViewInput(error) => {
                use terminal_psi::access::AccessViewInputError;
                formatter.write_str(match error {
                    AccessViewInputError::MachineMissing => "missing view input machine",
                    AccessViewInputError::DeclarationMissing => "missing view input declaration",
                    AccessViewInputError::MachineIdentityMismatch => {
                        "view input machine identities differ"
                    }
                    AccessViewInputError::StateIdentityMismatch => {
                        "view input state identities differ"
                    }
                    AccessViewInputError::CarrierIdentityMissing => {
                        "missing view input carrier identity"
                    }
                    AccessViewInputError::ParameterMissing => "missing view input parameter",
                    AccessViewInputError::CarrierMismatch => "view input carriers differ",
                    AccessViewInputError::AccessMismatch => "view input access modes differ",
                })
            }
            Self::MalformedProposition(error) => write!(formatter, "invalid proposition: {error}"),
            Self::IntegerWidthClosure(error) => write!(formatter, "{error}"),
            Self::InputTooLarge { limit, actual } => write!(
                formatter,
                "input has {actual} bytes and exceeds the {limit}-byte limit"
            ),
            Self::LoadWorkExhausted { phase, limit } => write!(
                formatter,
                "{phase} exhausted the load work limit of {limit}"
            ),
        }
    }
}

impl std::error::Error for CodecError {}

pub fn malformed<T>(message: &'static str) -> Result<T, CodecError> {
    Err(CodecError::MalformedStructuralFoundation(message))
}
