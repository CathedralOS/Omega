// Defines typed clause carriers, operands, and flat topological identities
// (`ClauseIdentity`) used on either side of a source Identity.

use crate::{
    ContentPlaceVersion, FloatMeaningClauseValue, IeeeFloatFormat, PlaceId, ScalarReadProjection,
    ScalarTerm, ScalarType, StructuralCaseId, StructuralCaseSubject, StructuralTypeId,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ClauseCarrier {
    Parameter(u32),
    Scalar(ScalarType),
    Structural(StructuralTypeId),
    /// The meaning of an IEEE value of this format, kept distinct from raw
    /// representation identity and from IEEE comparison.
    FloatMeaning(IeeeFloatFormat),
    /// The exact sequence of bytes observed at a readable byte sequence's
    /// storage version, distinct from descriptor, alias, or length equality.
    ByteContents,
}

/// An operand of a `ClauseCarrier::ByteContents` identity: either an explicit
/// portable observation of a byte sequence at a storage version and projection
/// path, or a concrete finite byte sequence literal.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ByteContentsClauseValue {
    Observation {
        version: ContentPlaceVersion,
        root: PlaceId,
        path: Vec<ScalarReadProjection>,
    },
    Literal(Vec<u8>),
}

impl ByteContentsClauseValue {
    pub fn indices(&self) -> impl DoubleEndedIterator<Item = &ScalarTerm> {
        let path: &[ScalarReadProjection] = match self {
            Self::Observation { path, .. } => path.as_slice(),
            Self::Literal(_) => &[],
        };
        path.iter().filter_map(|projection| match projection {
            ScalarReadProjection::Index(term) => Some(term.as_ref()),
            ScalarReadProjection::Extent
            | ScalarReadProjection::Alignment
            | ScalarReadProjection::Referent
            | ScalarReadProjection::Static(_) => None,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ClauseDeclaration {
    /// A member and, for an abstract requirement, its supplier in the source arena.
    Source {
        supplier: Option<(u32, u32)>,
        member: (u32, u32),
    },
    /// A closed conformance's public member and its selected implementation.
    /// Psi resolves this commitment against the declarations carried by the module.
    Selected([u8; 32]),
}

impl ClauseDeclaration {
    pub fn selected(supplier: &str, requirement: &str, realization: &str) -> Self {
        // @Volatile: domain separator must match Psi module conformance resolution.
        let mut identity = wire::digest_encoder::DomainDigestEncoder::new(
            b"omega.psi.selected-clause-operation.v1\0",
        );
        identity.string(supplier);
        identity.string(requirement);
        identity.string(realization);
        Self::Selected(identity.finish())
    }
}

/// A structural argument in the caller's coordinates. An index is a term in
/// that caller, so forwarding the borrow must preserve both root and selector.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ProjectedClauseInput {
    pub root: PlaceId,
    pub path: Vec<ScalarReadProjection>,
}

impl ProjectedClauseInput {
    pub fn operand(self) -> ClauseOperand {
        match self.static_subject() {
            Some(subject) => ClauseOperand::Input(subject),
            None => ClauseOperand::ProjectedInput(self),
        }
    }

    pub fn indices(&self) -> impl DoubleEndedIterator<Item = &ScalarTerm> {
        self.path.iter().filter_map(|projection| match projection {
            ScalarReadProjection::Index(term) => Some(term.as_ref()),
            ScalarReadProjection::Extent
            | ScalarReadProjection::Alignment
            | ScalarReadProjection::Referent
            | ScalarReadProjection::Static(_) => None,
        })
    }

    pub fn static_subject(&self) -> Option<StructuralCaseSubject> {
        let path = self
            .path
            .iter()
            .map(ScalarReadProjection::static_segment)
            .collect::<Option<_>>()?;
        Some(StructuralCaseSubject::new(self.root, path))
    }
}

impl From<StructuralCaseSubject> for ProjectedClauseInput {
    fn from(subject: StructuralCaseSubject) -> Self {
        Self {
            root: subject.root(),
            path: subject.path().iter().copied().map(Into::into).collect(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ClauseOperand {
    Scalar(ScalarTerm),
    Input(StructuralCaseSubject),
    /// The exact element passed to an opaque binder relation while checking
    /// its generic body. Closed callbacks substitute their ordinary guarantees.
    ProjectedInput(ProjectedClauseInput),
    Formal(u32),
    Application {
        declaration: ClauseDeclaration,
        arguments: Vec<u32>,
    },
    /// A mathematical function at the checking instance selected by its
    /// static type arguments. The lowered-form checker consumes its proof;
    /// this operand has no executable meaning.
    MathematicalApplication {
        machine: crate::MachineId,
        arguments: Vec<u32>,
    },
    /// A meaning projection of a float, or a float-semantics catalog
    /// application whose meaning operands name earlier values.
    FloatMeaning(FloatMeaningClauseValue),
    /// A value of data with storage built from earlier values: the record's
    /// fields in declared order, or with `case`, that case's payload fields.
    /// The lowered-form checker reads it as the kernel value it builds; a
    /// Psi module never publishes it.
    Construction {
        case: Option<StructuralCaseId>,
        arguments: Vec<u32>,
    },
    /// Whether the earlier sum value `subject` is in `case`: a Boolean.
    /// `Identity::<bool>(CaseTest, true)` states a case test of a value
    /// that is no place, such as an abstract call's result. Like a
    /// construction, a Psi module never publishes it.
    CaseTest {
        case: StructuralCaseId,
        subject: u32,
    },
    /// An explicit portable byte-sequence content observation or concrete byte
    /// sequence literal carried at `ClauseCarrier::ByteContents`.
    ByteContents(ByteContentsClauseValue),
}

impl ClauseOperand {
    /// Scalar computations that contribute to this operand, including the
    /// selectors of structural arguments. Float meanings have their own walk.
    pub fn scalar_inputs_mut(&mut self) -> impl Iterator<Item = &mut ScalarTerm> {
        let (term, path): (_, &mut [ScalarReadProjection]) = match self {
            Self::Scalar(term) => (Some(term), &mut []),
            Self::ProjectedInput(subject) => (None, &mut subject.path),
            Self::ByteContents(ByteContentsClauseValue::Observation { path, .. }) => {
                (None, path.as_mut_slice())
            }
            Self::ByteContents(ByteContentsClauseValue::Literal(_))
            | Self::Input(_)
            | Self::Formal(_)
            | Self::Application { .. }
            | Self::MathematicalApplication { .. }
            | Self::FloatMeaning(_)
            | Self::Construction { .. }
            | Self::CaseTest { .. } => (None, &mut []),
        };
        term.into_iter()
            .chain(path.iter_mut().filter_map(|step| match step {
                ScalarReadProjection::Index(index) => Some(index.as_mut()),
                ScalarReadProjection::Extent
                | ScalarReadProjection::Alignment
                | ScalarReadProjection::Referent
                | ScalarReadProjection::Static(_) => None,
            }))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ClauseValue {
    pub carrier: ClauseCarrier,
    pub operand: ClauseOperand,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ClauseIdentity {
    pub values: Vec<ClauseValue>, // Topological: argument/subject indices must be < row position.
    pub left: u32,                // Index into `values`; must share `carrier` with `right`.
    pub right: u32,               // Index into `values`; must share `carrier` with `left`.
}

impl ClauseIdentity {
    /// Build a portable two-operand `ByteContents` identity comparing the
    /// observed or literal byte contents of `left` and `right`.
    pub fn byte_contents(left: ByteContentsClauseValue, right: ByteContentsClauseValue) -> Self {
        Self {
            values: vec![
                ClauseValue {
                    carrier: ClauseCarrier::ByteContents,
                    operand: ClauseOperand::ByteContents(left),
                },
                ClauseValue {
                    carrier: ClauseCarrier::ByteContents,
                    operand: ClauseOperand::ByteContents(right),
                },
            ],
            left: 0,
            right: 1,
        }
    }

    /// Whether this Identity compares two values at `ClauseCarrier::ByteContents`.
    pub fn is_byte_contents(&self) -> bool {
        self.values
            .get(self.left as usize)
            .is_some_and(|value| matches!(value.carrier, ClauseCarrier::ByteContents))
    }

    /// Returns the left and right `ByteContents` operands of a validated
    /// `ByteContents` identity.
    pub fn byte_contents_pair(
        &self,
    ) -> Option<(&ByteContentsClauseValue, &ByteContentsClauseValue)> {
        let left = match self.values.get(self.left as usize)? {
            ClauseValue {
                carrier: ClauseCarrier::ByteContents,
                operand: ClauseOperand::ByteContents(value),
            } => value,
            _ => return None,
        };
        let right = match self.values.get(self.right as usize)? {
            ClauseValue {
                carrier: ClauseCarrier::ByteContents,
                operand: ClauseOperand::ByteContents(value),
            } => value,
            _ => return None,
        };
        Some((left, right))
    }

    /// Whether two literal byte sequences are equal when both sides of a
    /// `ByteContents` identity are concrete byte literals.
    pub fn byte_contents_literal_equality(&self) -> Option<bool> {
        let (ByteContentsClauseValue::Literal(left), ByteContentsClauseValue::Literal(right)) =
            self.byte_contents_pair()?
        else {
            return None;
        };
        Some(left == right)
    }

    /// Whether a value applies an operation no implementation selected,
    /// such as a trait law's sibling requirement read in the trait itself.
    pub fn has_abstract_operation(&self) -> bool {
        self.values.iter().any(|value| {
            matches!(
                value.operand,
                ClauseOperand::Application {
                    declaration: ClauseDeclaration::Source { supplier: None, .. },
                    ..
                }
            )
        })
    }

    /// Whether a Psi module may publish this Identity: a whole input, or a
    /// field of one, at its data type, a scalar term at its scalar type, a
    /// float meaning, or a byte-sequence content observation/literal.
    /// A selected application carries its concrete conformance member and
    /// implementation. The module checker also verifies its callable signature.
    pub fn is_portable(&self) -> bool {
        self.values.iter().all(|value| {
            matches!(
                (value.carrier, &value.operand),
                (ClauseCarrier::Structural(_), ClauseOperand::Input(_))
                    | (
                        ClauseCarrier::Scalar(_) | ClauseCarrier::Structural(_),
                        ClauseOperand::Application {
                            declaration: ClauseDeclaration::Selected(_),
                            ..
                        }
                    )
                    | (ClauseCarrier::Scalar(_), ClauseOperand::Scalar(_))
                    | (
                        ClauseCarrier::FloatMeaning(_),
                        ClauseOperand::FloatMeaning(_)
                    )
                    | (ClauseCarrier::ByteContents, ClauseOperand::ByteContents(_))
            )
        })
    }

    /// The original integer type and subjects of a portable computational
    /// identity. An address and its same-width unsigned integer have separate
    /// meanings, so address comparison supplies no integer identity law.
    pub fn integer_subjects(&self) -> Option<(crate::IntegerType, &ScalarTerm, &ScalarTerm)> {
        let scalar = |index: u32| match self.values.get(index as usize)? {
            ClauseValue {
                carrier: ClauseCarrier::Scalar(ScalarType::Integer(ty)),
                operand: ClauseOperand::Scalar(term),
            } if term.scalar_type() == ScalarType::Integer(*ty) => Some((*ty, term)),
            _ => None,
        };
        let (ty, left) = scalar(self.left)?;
        let (right_type, right) = scalar(self.right)?;
        (ty == right_type && !ty.is_address() && self.is_portable()).then_some((ty, left, right))
    }

    /// The true builtin comparison that a checked same-type identity can
    /// supply, or that a proof evidence record must prove to establish this identity.
    pub fn true_integer_comparison(&self) -> Option<crate::Proposition> {
        let (ty, left, right) = self.integer_subjects()?;
        let compared = ScalarTerm::integer_equal(ty, left.clone(), right.clone()).ok()?;
        Some(crate::Proposition::Equal(
            compared,
            ScalarTerm::Boolean(true),
        ))
    }

    /// Whether the two sides are identical, for an Identity whose sides are
    /// both float literals at one raw IEEE carrier. Raw float identity is
    /// equality of the exact same-format representation: one NaN encoding is
    /// identical to itself, NaNs with different payloads or signs are not, and
    /// neither are positive and negative zero (wiki/spec/terminal-psi/mathematical_values.md,
    /// "Float equality and source identity": "Raw float identity compares
    /// exact same-format representations, preserving all bits observable by
    /// a legal bit operation").
    pub fn raw_float_literal_identity(&self) -> Option<bool> {
        let literal = |index: u32| match self.values.get(index as usize)? {
            ClauseValue {
                carrier: ClauseCarrier::Scalar(ScalarType::IeeeFloat(format)),
                operand: ClauseOperand::Scalar(ScalarTerm::IeeeFloatLiteral(value)),
            } if value.format() == *format => Some(*value),
            _ => None,
        };
        let (left, right) = (literal(self.left)?, literal(self.right)?);
        (left.format() == right.format()).then_some(left == right)
    }

    pub fn validate(&self) -> Result<(), crate::PropositionError> {
        let invalid = || crate::PropositionError::InvalidClauseIdentity;
        // A FloatMeaning Identity is entirely float meanings, under their own
        // catalog, ordering and connectivity rules.
        if self.is_float_meaning() {
            return self
                .validate_float_meaning()
                .map_err(crate::PropositionError::InvalidFloatMeaningClause);
        }
        let left = self.values.get(self.left as usize).ok_or_else(invalid)?;
        let right = self.values.get(self.right as usize).ok_or_else(invalid)?;
        if left.carrier != right.carrier {
            return Err(invalid());
        }
        if self.values.iter().any(|value| {
            matches!(value.carrier, ClauseCarrier::FloatMeaning(_))
                || matches!(value.operand, ClauseOperand::FloatMeaning(_))
        }) {
            return Err(invalid());
        }
        if self.is_byte_contents()
            && (self.values.len() != 2
                || !self.values.iter().all(|value| {
                    matches!(
                        (value.carrier, &value.operand),
                        (ClauseCarrier::ByteContents, ClauseOperand::ByteContents(_))
                    )
                }))
        {
            return Err(invalid());
        }
        for (position, value) in self.values.iter().enumerate() {
            match &value.operand {
                ClauseOperand::ByteContents(contents) => {
                    if value.carrier != ClauseCarrier::ByteContents {
                        return Err(invalid());
                    }
                    if let ByteContentsClauseValue::Observation { path, .. } = contents {
                        for step in path {
                            match step {
                                ScalarReadProjection::Index(index) => {
                                    index.validate()?;
                                    if !matches!(index.scalar_type(), ScalarType::Integer(ty) if !ty.is_address())
                                    {
                                        return Err(invalid());
                                    }
                                }
                                ScalarReadProjection::Extent | ScalarReadProjection::Alignment => {
                                    return Err(invalid());
                                }
                                ScalarReadProjection::Static(
                                    crate::CanonicalStructuralPathSegment::Referent,
                                ) => {
                                    return Err(
                                        crate::PropositionError::NonCanonicalScalarReadProjection,
                                    );
                                }
                                ScalarReadProjection::Referent
                                | ScalarReadProjection::Static(_) => {}
                            }
                        }
                    }
                }
                ClauseOperand::ProjectedInput(subject) => {
                    if !matches!(value.carrier, ClauseCarrier::Structural(_)) {
                        return Err(invalid());
                    }
                    let mut has_index = false;
                    for step in &subject.path {
                        match step {
                            ScalarReadProjection::Index(_) => has_index = true,
                            ScalarReadProjection::Extent | ScalarReadProjection::Alignment => {
                                return Err(invalid());
                            }
                            ScalarReadProjection::Referent | ScalarReadProjection::Static(_) => {}
                        }
                    }
                    if !has_index {
                        return Err(invalid());
                    }
                    for index in subject.indices() {
                        index.validate()?;
                        if !matches!(index.scalar_type(), ScalarType::Integer(ty) if !ty.is_address())
                        {
                            return Err(invalid());
                        }
                    }
                }
                ClauseOperand::Scalar(term) => {
                    term.validate()?;
                    if value.carrier != ClauseCarrier::Scalar(term.scalar_type()) {
                        return Err(invalid());
                    }
                }
                ClauseOperand::Application { arguments, .. }
                | ClauseOperand::MathematicalApplication { arguments, .. } => {
                    if value.carrier == ClauseCarrier::ByteContents
                        || arguments.iter().any(|&arg| arg as usize >= position)
                    {
                        return Err(invalid());
                    }
                }
                ClauseOperand::Construction { arguments, .. } => {
                    if !matches!(value.carrier, ClauseCarrier::Structural(_))
                        || arguments.iter().any(|&arg| arg as usize >= position)
                    {
                        return Err(invalid());
                    }
                }
                ClauseOperand::CaseTest { subject, .. } => {
                    if value.carrier
                        != ClauseCarrier::Scalar(ScalarType::BooleanBits(crate::BooleanWidth::BYTE))
                        || *subject as usize >= position
                        || !matches!(
                            self.values[*subject as usize].carrier,
                            ClauseCarrier::Structural(_)
                        )
                    {
                        return Err(invalid());
                    }
                }
                ClauseOperand::Input(_) | ClauseOperand::Formal(_) => {
                    if value.carrier == ClauseCarrier::ByteContents {
                        return Err(invalid());
                    }
                }
                ClauseOperand::FloatMeaning(_) => return Err(invalid()),
            }
        }
        Ok(())
    }
}
