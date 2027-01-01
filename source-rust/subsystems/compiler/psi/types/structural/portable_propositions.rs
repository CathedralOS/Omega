// Portable canonical encoding and cross-module digest comparison for propositions and structural paths.
//
// Lowered propositions carry module-local `StructuralTypeId`, `StructuralFieldId`,
// and `StructuralCaseId` indices. Two modules lowered from the same source (such
// as a root closure and a conformance witness) can assign different indices to
// the same structural declaration. Resolving each structural index through its
// owning module's `structural_types` and `identities` table yields a canonical
// encoding independent of arena allocation order.

use std::hash::{Hash, Hasher};

use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ClauseCarrier, ClauseIdentity, ClauseOperand,
    FloatMeaningClauseValue, IntegerMathTerm, Proposition, ScalarReadProjection, ScalarTerm,
    ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use wire::digest_encoder::DomainDigestEncoder;

use super::StructuralTypeDeclaration;
use crate::{TerminalIdentityIndex, TerminalModule};

const PORTABLE_PROPOSITION_DOMAIN: &[u8] = b"omega.psi.portable-proposition.v1\0";
const PORTABLE_PATH_DOMAIN: &[u8] = b"omega.psi.portable-structural-path.v1\0";

// Adapts `DomainDigestEncoder` to `Hasher` so leaf `semantic_vocabulary` types can feed
// their `Hash` impls into the digest stream; callers finalize via `DomainDigestEncoder::finish`.
struct DigestHasher(DomainDigestEncoder);

impl Hasher for DigestHasher {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.bytes(bytes);
    }
}

struct PortableEncoder<'t, F> {
    structural_types: &'t [StructuralTypeDeclaration],
    identity_text: F,
    strict: bool, // True fails closed on unmapped/local IDs; false falls back to raw local IDs for commitments.
    hasher: DigestHasher,
}

impl<'t, 'a, F> PortableEncoder<'t, F>
where
    F: Fn(TerminalIdentityIndex) -> Option<&'a str>,
{
    fn new(
        domain: &[u8],
        structural_types: &'t [StructuralTypeDeclaration],
        identity_text: F,
        strict: bool,
    ) -> Self {
        Self {
            structural_types,
            identity_text,
            strict,
            hasher: DigestHasher(DomainDigestEncoder::new(domain)),
        }
    }

    fn finish(self) -> [u8; 32] {
        self.hasher.0.finish()
    }

    fn byte(&mut self, value: u8) {
        self.hasher.0.byte(value);
    }

    fn string(&mut self, value: &str) {
        self.hasher.0.string(value);
    }

    fn hash_leaf<T: Hash>(&mut self, value: &T) {
        value.hash(&mut self.hasher);
    }

    fn encode_type_id(&mut self, id: StructuralTypeId) -> bool {
        let mut found = None;
        for declaration in self.structural_types {
            if declaration.id == id {
                if found.is_some() {
                    found = None;
                    break;
                }
                found = Some(declaration.identity);
            }
        }
        if let Some(identity_idx) = found
            && identity_idx != TerminalIdentityIndex::ABSENT
            && let Some(identity) =
                (self.identity_text)(identity_idx).filter(|text| !text.is_empty())
        {
            self.byte(1);
            self.string(identity);
            return true;
        }
        if self.strict {
            return false;
        }
        self.byte(0);
        self.hasher.0.u64(id.get());
        true
    }

    fn encode_field_id(&mut self, id: StructuralFieldId) -> bool {
        let mut found = None;
        let mut count = 0usize;
        for owner in self.structural_types {
            for (case, field) in owner.shape.fields_with_case() {
                if field.id == id {
                    count += 1;
                    if count > 1 {
                        break;
                    }
                    found = Some((
                        owner.identity,
                        case.map(|case_decl| case_decl.identity),
                        field.identity,
                    ));
                }
            }
            if count > 1 {
                break;
            }
        }
        if count == 1
            && let Some((owner_idx, case_idx, field_idx)) = found
            && let Some(owner_id) = (self.identity_text)(owner_idx).filter(|text| !text.is_empty())
            && let Some(field_id) = (self.identity_text)(field_idx).filter(|text| !text.is_empty())
        {
            match case_idx {
                None => {
                    self.byte(1);
                    self.string(owner_id);
                    self.string(field_id);
                    return true;
                }
                Some(case_idx) => {
                    if let Some(case_id) =
                        (self.identity_text)(case_idx).filter(|text| !text.is_empty())
                    {
                        self.byte(2);
                        self.string(owner_id);
                        self.string(case_id);
                        self.string(field_id);
                        return true;
                    }
                }
            }
        }
        if self.strict {
            return false;
        }
        self.byte(0);
        self.hasher.0.u64(id.get());
        true
    }

    fn encode_case_id(&mut self, id: StructuralCaseId) -> bool {
        let mut found = None;
        let mut count = 0usize;
        for owner in self.structural_types {
            for case in owner.shape.cases() {
                if case.id == id {
                    count += 1;
                    if count > 1 {
                        break;
                    }
                    found = Some((owner.identity, case.identity));
                }
            }
            if count > 1 {
                break;
            }
        }
        if count == 1
            && let Some((owner_idx, case_idx)) = found
            && let Some(owner_id) = (self.identity_text)(owner_idx).filter(|text| !text.is_empty())
            && let Some(case_id) = (self.identity_text)(case_idx).filter(|text| !text.is_empty())
        {
            self.byte(1);
            self.string(owner_id);
            self.string(case_id);
            return true;
        }
        if self.strict {
            return false;
        }
        self.byte(0);
        self.hasher.0.u64(id.get());
        true
    }

    fn encode_scalar_type(&mut self, scalar_type: ScalarType) -> bool {
        match scalar_type {
            ScalarType::UnsizedBoolean => {
                self.byte(5);
                true
            }
            ScalarType::BooleanBits(width) => {
                self.byte(4);
                self.hash_leaf(&width);
                true
            }
            ScalarType::Integer(integer) => {
                self.byte(1);
                self.hash_leaf(&integer);
                true
            }
            ScalarType::IeeeFloat(format) => {
                self.byte(2);
                self.hash_leaf(&format);
                true
            }
            ScalarType::Callable(contract) => {
                if self.strict {
                    return false;
                }
                self.byte(3);
                self.hash_leaf(&contract);
                true
            }
        }
    }

    fn encode_segment(&mut self, segment: CanonicalStructuralPathSegment) -> bool {
        match segment {
            CanonicalStructuralPathSegment::Field(field) => {
                self.byte(0);
                self.encode_field_id(field)
            }
            CanonicalStructuralPathSegment::FixedIndex(index) => {
                self.byte(1);
                self.hasher.0.u64(index);
                true
            }
            CanonicalStructuralPathSegment::Case(case) => {
                self.byte(2);
                self.encode_case_id(case)
            }
            CanonicalStructuralPathSegment::Referent => {
                self.byte(3);
                true
            }
        }
    }

    fn encode_path(&mut self, path: &[CanonicalStructuralPathSegment]) -> bool {
        self.hasher.0.len(path.len());
        for &segment in path {
            if !self.encode_segment(segment) {
                return false;
            }
        }
        true
    }

    fn encode_read_projection(&mut self, projection: &ScalarReadProjection) -> bool {
        match projection {
            ScalarReadProjection::Referent => {
                self.byte(0);
                true
            }
            ScalarReadProjection::Extent => {
                self.byte(1);
                true
            }
            ScalarReadProjection::Alignment => {
                self.byte(2);
                true
            }
            ScalarReadProjection::Static(segment) => {
                self.byte(3);
                self.encode_segment(*segment)
            }
            ScalarReadProjection::Index(index) => {
                self.byte(4);
                self.encode_scalar_term(index)
            }
        }
    }

    fn encode_scalar_term(&mut self, term: &ScalarTerm) -> bool {
        match term {
            ScalarTerm::DeclarationApplication {
                declaration,
                arguments,
                scalar_type,
            } => {
                self.byte(0);
                self.hash_leaf(declaration);
                self.hasher.0.len(arguments.len());
                for argument in arguments {
                    if !self.encode_scalar_term(argument) {
                        return false;
                    }
                }
                self.encode_scalar_type(*scalar_type)
            }
            ScalarTerm::Application {
                application,
                scalar_type,
            } => {
                if self.strict {
                    return false;
                }
                self.byte(1);
                self.hash_leaf(application);
                self.encode_scalar_type(*scalar_type)
            }
            ScalarTerm::StructuralRead {
                version,
                root,
                path,
                scalar_type,
            } => {
                self.byte(2);
                self.hash_leaf(version);
                self.hash_leaf(root);
                self.hasher.0.len(path.len());
                for step in path {
                    if !self.encode_read_projection(step) {
                        return false;
                    }
                }
                self.encode_scalar_type(*scalar_type)
            }
            ScalarTerm::IeeeFloatLiteral(value) => {
                self.byte(3);
                self.hash_leaf(value);
                true
            }
            ScalarTerm::Value { id, scalar_type } => {
                self.byte(4);
                self.hash_leaf(id);
                self.encode_scalar_type(*scalar_type)
            }
            ScalarTerm::BooleanField {
                version,
                root,
                path,
                width,
            } => {
                self.byte(5);
                self.hash_leaf(version);
                self.hash_leaf(root);
                self.encode_path(path) && {
                    self.hash_leaf(width);
                    true
                }
            }
            ScalarTerm::IntegerField {
                version,
                root,
                path,
                scalar_type,
            } => {
                self.byte(6);
                self.hash_leaf(version);
                self.hash_leaf(root);
                self.encode_path(path) && {
                    self.hash_leaf(scalar_type);
                    true
                }
            }
            ScalarTerm::IeeeFloatField {
                version,
                root,
                path,
                format,
            } => {
                self.byte(7);
                self.hash_leaf(version);
                self.hash_leaf(root);
                self.encode_path(path) && {
                    self.hash_leaf(format);
                    true
                }
            }
            ScalarTerm::ViewExtent {
                root,
                path,
                scalar_type,
            } => {
                self.byte(8);
                self.hash_leaf(root);
                self.encode_path(path) && {
                    self.hash_leaf(scalar_type);
                    true
                }
            }
            ScalarTerm::Boolean(value) => {
                self.byte(9);
                self.hasher.0.bool(*value);
                true
            }
            ScalarTerm::BooleanNot { operand } => {
                self.byte(10);
                self.encode_scalar_term(operand)
            }
            ScalarTerm::BooleanEqual { left, right } => {
                self.byte(11);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::IntegerEqual {
                scalar_type,
                left,
                right,
            } => {
                self.byte(12);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::IntegerLessThan {
                scalar_type,
                left,
                right,
            } => {
                self.byte(13);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::IntegerLessOrEqual {
                scalar_type,
                left,
                right,
            } => {
                self.byte(14);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::IntegerBitwiseAnd {
                scalar_type,
                left,
                right,
            } => {
                self.byte(15);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::IntegerBitwiseNot {
                scalar_type,
                operand,
            } => {
                self.byte(16);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(operand)
            }
            ScalarTerm::IntegerWiden {
                source_type,
                target_type,
                operand,
            } => {
                self.byte(17);
                self.hash_leaf(source_type);
                self.hash_leaf(target_type);
                self.encode_scalar_term(operand)
            }
            ScalarTerm::IntegerExactCast {
                source_type,
                target_type,
                operand,
            } => {
                self.byte(18);
                self.hash_leaf(source_type);
                self.hash_leaf(target_type);
                self.encode_scalar_term(operand)
            }
            ScalarTerm::IntegerBitwiseOr {
                scalar_type,
                left,
                right,
            } => {
                self.byte(19);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::IntegerBitwiseXor {
                scalar_type,
                left,
                right,
            } => {
                self.byte(20);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::WrappingIntegerShiftLeft {
                value_type,
                count_type,
                value,
                count,
            } => {
                self.byte(21);
                self.hash_leaf(value_type);
                self.hash_leaf(count_type);
                self.encode_scalar_term(value) && self.encode_scalar_term(count)
            }
            ScalarTerm::WrappingIntegerShiftRight {
                value_type,
                count_type,
                value,
                count,
            } => {
                self.byte(22);
                self.hash_leaf(value_type);
                self.hash_leaf(count_type);
                self.encode_scalar_term(value) && self.encode_scalar_term(count)
            }
            ScalarTerm::ExactIntegerShiftLeft {
                value_type,
                count_type,
                value,
                count,
            } => {
                self.byte(23);
                self.hash_leaf(value_type);
                self.hash_leaf(count_type);
                self.encode_scalar_term(value) && self.encode_scalar_term(count)
            }
            ScalarTerm::ExactIntegerShiftRight {
                value_type,
                count_type,
                value,
                count,
            } => {
                self.byte(24);
                self.hash_leaf(value_type);
                self.hash_leaf(count_type);
                self.encode_scalar_term(value) && self.encode_scalar_term(count)
            }
            ScalarTerm::ExactIntegerAdd {
                scalar_type,
                left,
                right,
            } => {
                self.byte(25);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            } => {
                self.byte(26);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            } => {
                self.byte(27);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::ExactIntegerDivide {
                scalar_type,
                left,
                right,
            } => {
                self.byte(28);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::ExactIntegerRemainder {
                scalar_type,
                left,
                right,
            } => {
                self.byte(29);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::WrappingIntegerDivide {
                scalar_type,
                left,
                right,
            } => {
                self.byte(30);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::WrappingIntegerRemainder {
                scalar_type,
                left,
                right,
            } => {
                self.byte(31);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::SaturatingIntegerDivide {
                scalar_type,
                left,
                right,
            } => {
                self.byte(32);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::SaturatingIntegerRemainder {
                scalar_type,
                left,
                right,
            } => {
                self.byte(33);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::Integer { scalar_type, value } => {
                self.byte(34);
                self.hash_leaf(scalar_type);
                self.hash_leaf(value);
                true
            }
            ScalarTerm::WrappingIntegerAdd {
                scalar_type,
                left,
                right,
            } => {
                self.byte(35);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::SaturatingIntegerAdd {
                scalar_type,
                left,
                right,
            } => {
                self.byte(36);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::WrappingIntegerSubtract {
                scalar_type,
                left,
                right,
            } => {
                self.byte(37);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::SaturatingIntegerSubtract {
                scalar_type,
                left,
                right,
            } => {
                self.byte(38);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::WrappingIntegerMultiply {
                scalar_type,
                left,
                right,
            } => {
                self.byte(39);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::SaturatingIntegerMultiply {
                scalar_type,
                left,
                right,
            } => {
                self.byte(40);
                self.hash_leaf(scalar_type);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            ScalarTerm::ByteSequencePredicate {
                predicate,
                root,
                path,
            } => {
                self.byte(41);
                self.hash_leaf(predicate);
                self.hash_leaf(root);
                self.encode_path(path)
            }
            ScalarTerm::WideInteger { scalar_type, value } => {
                self.byte(42);
                self.hash_leaf(scalar_type);
                self.hash_leaf(value);
                true
            }
            ScalarTerm::IeeeFloatBits { format, operand } => {
                self.byte(43);
                self.hash_leaf(format);
                self.encode_scalar_term(operand)
            }
        }
    }

    fn encode_integer_math_term(&mut self, term: &IntegerMathTerm) -> bool {
        match term {
            IntegerMathTerm::IntegerLiteral(literal) => {
                self.byte(0);
                self.hash_leaf(literal);
                true
            }
            IntegerMathTerm::MathValue { source_type, value } => {
                self.byte(1);
                self.hash_leaf(source_type);
                self.hash_leaf(value);
                true
            }
            IntegerMathTerm::Embed(scalar) => {
                self.byte(2);
                self.encode_scalar_term(scalar)
            }
            IntegerMathTerm::Add(left, right) => {
                self.byte(3);
                self.encode_integer_math_term(left) && self.encode_integer_math_term(right)
            }
            IntegerMathTerm::Subtract(left, right) => {
                self.byte(4);
                self.encode_integer_math_term(left) && self.encode_integer_math_term(right)
            }
            IntegerMathTerm::Multiply(left, right) => {
                self.byte(5);
                self.encode_integer_math_term(left) && self.encode_integer_math_term(right)
            }
            IntegerMathTerm::ShiftLeft { value, count } => {
                self.byte(6);
                self.encode_integer_math_term(value) && self.encode_integer_math_term(count)
            }
            IntegerMathTerm::Quotient(left, right) => {
                self.byte(7);
                self.encode_integer_math_term(left) && self.encode_integer_math_term(right)
            }
            IntegerMathTerm::Remainder(left, right) => {
                self.byte(8);
                self.encode_integer_math_term(left) && self.encode_integer_math_term(right)
            }
        }
    }

    fn encode_clause_identity(&mut self, identity: &ClauseIdentity) -> bool {
        self.hasher.0.len(identity.values.len());
        for value in &identity.values {
            match value.carrier {
                ClauseCarrier::Parameter(position) => {
                    self.byte(0);
                    self.hasher.0.u32(position);
                }
                ClauseCarrier::Scalar(scalar) => {
                    self.byte(1);
                    if !self.encode_scalar_type(scalar) {
                        return false;
                    }
                }
                ClauseCarrier::Structural(ty) => {
                    self.byte(2);
                    if !self.encode_type_id(ty) {
                        return false;
                    }
                }
                ClauseCarrier::FloatMeaning(format) => {
                    self.byte(3);
                    self.hash_leaf(&format);
                }
                ClauseCarrier::ByteContents => {
                    self.byte(4);
                }
            }
            match &value.operand {
                ClauseOperand::Scalar(scalar) => {
                    self.byte(0);
                    if !self.encode_scalar_term(scalar) {
                        return false;
                    }
                }
                ClauseOperand::Input(subject) => {
                    self.byte(1);
                    self.hash_leaf(&subject.root());
                    if !self.encode_path(subject.path()) {
                        return false;
                    }
                }
                ClauseOperand::ProjectedInput(projected) => {
                    self.byte(2);
                    self.hash_leaf(&projected.root);
                    self.hasher.0.len(projected.path.len());
                    for step in &projected.path {
                        if !self.encode_read_projection(step) {
                            return false;
                        }
                    }
                }
                ClauseOperand::Formal(position) => {
                    self.byte(3);
                    self.hasher.0.u32(*position);
                }
                ClauseOperand::Application {
                    declaration,
                    arguments,
                } => {
                    self.byte(4);
                    self.hash_leaf(declaration);
                    self.hash_leaf(arguments);
                }
                ClauseOperand::MathematicalApplication { machine, arguments } => {
                    if self.strict {
                        return false;
                    }
                    self.byte(5);
                    self.hash_leaf(machine);
                    self.hash_leaf(arguments);
                }
                ClauseOperand::FloatMeaning(float_meaning) => {
                    self.byte(6);
                    match float_meaning {
                        FloatMeaningClauseValue::Projection { source, contract } => {
                            self.byte(0);
                            if !self.encode_scalar_term(source) {
                                return false;
                            }
                            self.hash_leaf(contract);
                        }
                        FloatMeaningClauseValue::Application {
                            contract,
                            format,
                            operands,
                        } => {
                            self.byte(1);
                            self.hash_leaf(contract);
                            self.hash_leaf(format);
                            self.hash_leaf(operands);
                        }
                    }
                }
                ClauseOperand::Construction { case, arguments } => {
                    self.byte(7);
                    match case {
                        None => self.byte(0),
                        Some(case) => {
                            self.byte(1);
                            if !self.encode_case_id(*case) {
                                return false;
                            }
                        }
                    }
                    self.hash_leaf(arguments);
                }
                ClauseOperand::CaseTest { case, subject } => {
                    self.byte(8);
                    if !self.encode_case_id(*case) {
                        return false;
                    }
                    self.hasher.0.u32(*subject);
                }
                ClauseOperand::ByteContents(contents) => {
                    self.byte(9);
                    match contents {
                        semantic_vocabulary::ByteContentsClauseValue::Observation {
                            version,
                            root,
                            path,
                        } => {
                            self.byte(0);
                            self.hash_leaf(version);
                            self.hash_leaf(root);
                            self.hasher.0.len(path.len());
                            for step in path {
                                if !self.encode_read_projection(step) {
                                    return false;
                                }
                            }
                        }
                        semantic_vocabulary::ByteContentsClauseValue::Literal(bytes) => {
                            self.byte(1);
                            self.hasher.0.len(bytes.len());
                            self.hasher.0.bytes(bytes);
                        }
                    }
                }
            }
        }
        self.hasher.0.u32(identity.left);
        self.hasher.0.u32(identity.right);
        true
    }

    fn encode_proposition(&mut self, proposition: &Proposition) -> bool {
        match proposition {
            Proposition::Truth => {
                self.byte(0);
                true
            }
            Proposition::Falsehood => {
                self.byte(1);
                true
            }
            Proposition::CpuSupports(feature) => {
                let (architecture, tag) = feature.tags();
                self.byte(30);
                self.byte(architecture);
                self.byte(tag);
                true
            }
            Proposition::Atom(id) => {
                if self.strict {
                    return false;
                }
                self.byte(2);
                self.hash_leaf(id);
                true
            }
            Proposition::Equal(left, right) => {
                self.byte(3);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            Proposition::LessThan(left, right) => {
                self.byte(4);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            Proposition::LessOrEqual(left, right) => {
                self.byte(5);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            Proposition::IntegerMathEqual(left, right) => {
                self.byte(6);
                self.encode_integer_math_term(left) && self.encode_integer_math_term(right)
            }
            Proposition::IntegerMathLessThan(left, right) => {
                self.byte(7);
                self.encode_integer_math_term(left) && self.encode_integer_math_term(right)
            }
            Proposition::IntegerMathLessOrEqual(left, right) => {
                self.byte(8);
                self.encode_integer_math_term(left) && self.encode_integer_math_term(right)
            }
            Proposition::IeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => {
                self.byte(9);
                self.hash_leaf(kind);
                self.hash_leaf(format);
                self.hash_leaf(&left.root());
                if !self.encode_path(left.path()) {
                    return false;
                }
                self.hash_leaf(&right.root());
                self.encode_path(right.path())
            }
            Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => {
                self.byte(10);
                self.hash_leaf(kind);
                self.hash_leaf(format);
                self.encode_scalar_term(left) && self.encode_scalar_term(right)
            }
            Proposition::StructuralCaseMembership { subject, case } => {
                self.byte(11);
                self.hash_leaf(&subject.version());
                self.hash_leaf(&subject.root());
                self.encode_path(subject.path()) && self.encode_case_id(*case)
            }
            Proposition::Conjunction(items) => {
                self.byte(12);
                self.hasher.0.len(items.len());
                items.iter().all(|item| self.encode_proposition(item))
            }
            Proposition::Disjunction(items) => {
                self.byte(13);
                self.hasher.0.len(items.len());
                items.iter().all(|item| self.encode_proposition(item))
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                self.byte(14);
                self.encode_proposition(premise) && self.encode_proposition(conclusion)
            }
            Proposition::ContentConservation(conservation) => {
                self.byte(15);
                self.hash_leaf(conservation);
                true
            }
            Proposition::FloatIntegerConversion(conversion) => {
                self.byte(16);
                if !self.encode_scalar_term(&conversion.source)
                    || !self.encode_scalar_term(&conversion.result)
                {
                    return false;
                }
                self.hash_leaf(&conversion.projection);
                self.hash_leaf(&conversion.operation);
                true
            }
            Proposition::IeeeFloatIntegerExact { source, target } => {
                self.byte(17);
                self.hash_leaf(target);
                self.encode_scalar_term(source)
            }
            Proposition::IntegerIeeeFloatExact { source, target } => {
                self.byte(18);
                self.hash_leaf(target);
                self.encode_scalar_term(source)
            }
            Proposition::DeclarationIdentity(identity) => {
                self.byte(19);
                self.encode_clause_identity(identity)
            }
            Proposition::IsMere(inner) => {
                self.byte(20);
                self.encode_proposition(inner)
            }
            Proposition::Squash(inner) => {
                self.byte(21);
                self.encode_proposition(inner)
            }
            Proposition::Boxed(inner) => {
                self.byte(22);
                self.encode_proposition(inner)
            }
            Proposition::Universal {
                carrier,
                binder,
                body,
            } => {
                self.byte(23);
                if !self.encode_type_id(*carrier) {
                    return false;
                }
                self.hash_leaf(binder);
                self.encode_proposition(body)
            }
            Proposition::PortWritten { port, byte } => {
                self.byte(24);
                self.encode_scalar_term(port) && self.encode_scalar_term(byte)
            }
            Proposition::ModelSpecificWritten { index, value } => {
                self.byte(25);
                self.encode_scalar_term(index) && self.encode_scalar_term(value)
            }
        }
    }
}

/// Computes a strict, module-independent digest for `proposition`.
///
/// Returns `None` if the proposition cites any structural type, field, or case
/// without a unique non-empty portable identity in `module`, or any unmapped
/// module-local ID (`Atom`, `ScalarApplicationId`, `CallableContractId`, or
/// `MathematicalApplication`).
pub fn portable_proposition_digest(
    module: &TerminalModule,
    proposition: &Proposition,
) -> Option<[u8; 32]> {
    let mut encoder = PortableEncoder::new(
        PORTABLE_PROPOSITION_DOMAIN,
        &module.types.structural_types,
        |index| module.identities.text(index),
        true,
    );
    encoder
        .encode_proposition(proposition)
        .then(|| encoder.finish())
}

/// Hashes `proposition` into `hasher` using portable structural identities from
/// `structural_types` and `identity_text` whenever uniquely available, so two
/// modules lowered from the same source produce the same contract commitment
/// regardless of structural arena allocation order.
pub fn hash_proposition_for_commitment<'a>(
    structural_types: &[StructuralTypeDeclaration],
    identity_text: &'a impl Fn(TerminalIdentityIndex) -> Option<&'a str>,
    proposition: &Proposition,
    hasher: &mut impl Hasher,
) {
    let mut encoder = PortableEncoder::new(
        PORTABLE_PROPOSITION_DOMAIN,
        structural_types,
        identity_text,
        false,
    );
    let encoded = encoder.encode_proposition(proposition);
    debug_assert!(encoded, "non-strict portable encoding always succeeds");
    encoder.finish().hash(hasher);
}

/// Hashes a structural path into `hasher` using portable structural identities
/// from `structural_types` and `identity_text` whenever uniquely available.
pub fn hash_structural_path_for_commitment<'a>(
    structural_types: &[StructuralTypeDeclaration],
    identity_text: &'a impl Fn(TerminalIdentityIndex) -> Option<&'a str>,
    path: &[CanonicalStructuralPathSegment],
    hasher: &mut impl Hasher,
) {
    let mut encoder =
        PortableEncoder::new(PORTABLE_PATH_DOMAIN, structural_types, identity_text, false);
    let encoded = encoder.encode_path(path);
    debug_assert!(encoded, "non-strict portable path encoding always succeeds");
    encoder.finish().hash(hasher);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralRecordStorage, StructuralTypeShape,
        TerminalIdentityTableBuilder,
    };
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, IntegerSign, IntegerType, IntegerValue, PlaceId,
        ScalarType, StructuralCaseId, StructuralCaseSubject, StructuralFieldId, StructuralTypeId,
    };

    fn module_with_ids(
        record_id: u64,
        first_field_id: u64,
        second_field_id: u64,
        sum_id: u64,
        case_a_id: u64,
        case_b_id: u64,
        include_identities: bool,
    ) -> TerminalModule {
        let mut module = TerminalModule::declarations();
        let mut identities = TerminalIdentityTableBuilder::for_invocation();
        let u8_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let record_id_text = if include_identities {
            identities.intern("pkg::Pair")
        } else {
            TerminalIdentityIndex::ABSENT
        };
        let sum_id_text = if include_identities {
            identities.intern("pkg::Choice")
        } else {
            TerminalIdentityIndex::ABSENT
        };
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: record_id_text,
                id: StructuralTypeId::new(record_id).unwrap(),
                identity: record_id_text,
                shape: StructuralTypeShape::Record {
                    fields: vec![
                        StructuralFieldDeclaration {
                            declaration_identity: identities.intern("pkg::Pair::first"),
                            id: StructuralFieldId::new(first_field_id).unwrap(),
                            identity: identities.intern("first"),
                            field_type: StructuralFieldType::Scalar(u8_type),
                            inline_carrier: None,
                            relevance: Default::default(),
                            storage: None,
                        },
                        StructuralFieldDeclaration {
                            declaration_identity: identities.intern("pkg::Pair::second"),
                            id: StructuralFieldId::new(second_field_id).unwrap(),
                            identity: identities.intern("second"),
                            field_type: StructuralFieldType::Scalar(u8_type),
                            inline_carrier: None,
                            relevance: Default::default(),
                            storage: None,
                        },
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                requires: Vec::new(),
            });
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: sum_id_text,
                id: StructuralTypeId::new(sum_id).unwrap(),
                identity: sum_id_text,
                shape: StructuralTypeShape::Sum {
                    cases: vec![
                        StructuralCaseDeclaration {
                            declaration_identity: identities.intern("pkg::Choice::Left"),
                            id: StructuralCaseId::new(case_a_id).unwrap(),
                            identity: identities.intern("Left"),
                            fields: Vec::new(),
                        },
                        StructuralCaseDeclaration {
                            declaration_identity: identities.intern("pkg::Choice::Right"),
                            id: StructuralCaseId::new(case_b_id).unwrap(),
                            identity: identities.intern("Right"),
                            fields: Vec::new(),
                        },
                    ],
                },
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                requires: Vec::new(),
            });
        module.identities = identities.build();
        module
    }

    #[test]
    fn portable_propositions_keep_the_width_of_boolean_values() {
        let module = TerminalModule::declarations();
        let digest = |bits| {
            let scalar = ScalarType::boolean_storage_type(bits).unwrap();
            let value = ScalarTerm::value(semantic_vocabulary::ValueId::new(1).unwrap(), scalar);
            portable_proposition_digest(
                &module,
                &Proposition::Equal(value, ScalarTerm::Boolean(true)),
            )
            .unwrap()
        };
        assert_ne!(digest(1), digest(8));
        assert_ne!(digest(8), digest(13));
    }

    #[test]
    fn portable_proposition_digest_ignores_module_local_structural_ids() {
        let left = module_with_ids(1, 10, 11, 2, 20, 21, true);
        let right = module_with_ids(77, 456, 457, 88, 900, 901, true);
        let anonymous = module_with_ids(1, 10, 11, 2, 20, 21, false);
        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let root = PlaceId::new(1).unwrap();

        let field_prop = |field: u64| {
            Proposition::LessThan(
                ScalarTerm::integer_field_path(
                    root,
                    vec![CanonicalStructuralPathSegment::Field(
                        StructuralFieldId::new(field).unwrap(),
                    )],
                    u8_type,
                ),
                ScalarTerm::integer(u8_type, IntegerValue::Unsigned(100)).unwrap(),
            )
        };
        let case_prop = |case: u64| Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::new(root, Vec::new()),
            case: StructuralCaseId::new(case).unwrap(),
        };
        let entry_case_prop = |case: u64| Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::with_version(
                semantic_vocabulary::ContentPlaceVersion::Entry,
                root,
                Vec::new(),
            ),
            case: StructuralCaseId::new(case).unwrap(),
        };

        assert_eq!(
            portable_proposition_digest(&left, &field_prop(10)),
            portable_proposition_digest(&right, &field_prop(456)),
            "same portable field identity under different StructuralFieldIds must match"
        );
        assert_ne!(
            portable_proposition_digest(&left, &field_prop(10)),
            portable_proposition_digest(&right, &field_prop(457)),
            "distinct fields must produce distinct digests"
        );
        assert_eq!(
            portable_proposition_digest(&left, &case_prop(20)),
            portable_proposition_digest(&right, &case_prop(900)),
            "same portable case identity under different StructuralCaseIds must match"
        );
        assert_ne!(
            portable_proposition_digest(&left, &case_prop(20)),
            portable_proposition_digest(&right, &case_prop(901)),
            "distinct cases must produce distinct digests"
        );
        assert_eq!(
            portable_proposition_digest(&left, &entry_case_prop(20)),
            portable_proposition_digest(&right, &entry_case_prop(900)),
            "same portable entry case identity under different StructuralCaseIds must match"
        );
        assert_ne!(
            portable_proposition_digest(&left, &entry_case_prop(20)),
            portable_proposition_digest(&left, &case_prop(20)),
            "entry and current structural case membership must produce distinct digests"
        );
        assert_eq!(
            portable_proposition_digest(&anonymous, &field_prop(10)),
            None,
            "missing declaration_identity must fail closed"
        );
        assert_eq!(
            portable_proposition_digest(
                &left,
                &Proposition::Atom(semantic_vocabulary::PropositionId::new(1).unwrap())
            ),
            None,
            "module-local proposition atoms must fail closed"
        );
    }
}
