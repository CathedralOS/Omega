use super::arena::{Rows, Slices, Span, postorder};
use semantic_vocabulary::{
    ByteSequencePredicate, CanonicalStructuralPathSegment as Segment, ClauseDeclaration,
    ContentPlaceVersion, IeeeFloatFormat, IeeeFloatValue, IntegerType, IntegerValue, PlaceId,
    ScalarApplicationId, ScalarReadProjection, ScalarTerm, ScalarType, ValueId,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct TermId(u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum ReadStep {
    Referent,
    Extent,
    Alignment,
    Static(Segment),
    Index,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Node {
    kind: Kind,
    children: Span,
}

#[derive(Debug, Default, Clone)]
pub(super) struct Terms {
    rows: Rows<Node>,
    children: Slices<TermId>,
    paths: Slices<Segment>,
    reads: Slices<ReadStep>,
    wide_integers: Rows<bignum::BigInt>,
}

// These forms store only copied scalar metadata and a fixed number of children.
// The same field list drives construction in either direction.
macro_rules! term_forms {
    ($( $variant:ident { $( $field:ident : $ty:ty ),* ; $( $child:ident ),* } ),* $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        enum Kind {
            $( $variant { $( $field: $ty, )* }, )*
            Boolean(bool), IeeeFloatLiteral(IeeeFloatValue),
            DeclarationApplication(ClauseDeclaration, ScalarType),
            StructuralRead(PlaceId, Span, ScalarType),
            BooleanField(ContentPlaceVersion, PlaceId, Span),
            IntegerField(ContentPlaceVersion, PlaceId, Span, IntegerType),
            IeeeFloatField(ContentPlaceVersion, PlaceId, Span, IeeeFloatFormat),
            ViewExtent(PlaceId, Span, IntegerType),
            ByteSequencePredicate(ByteSequencePredicate, PlaceId, Span),
            WideInteger(IntegerType, u32),
        }

        impl Terms {
            fn kind(&mut self, term: &ScalarTerm, steps: &mut Vec<ReadStep>) -> Kind {
                match term {
                    $( ScalarTerm::$variant { $( $field, )* $( $child: _, )* } =>
                        Kind::$variant { $( $field: *$field, )* }, )*
                    ScalarTerm::Boolean(value) => Kind::Boolean(*value),
                    ScalarTerm::IeeeFloatLiteral(value) => Kind::IeeeFloatLiteral(*value),
                    ScalarTerm::DeclarationApplication { declaration, scalar_type, .. } =>
                        Kind::DeclarationApplication(*declaration, *scalar_type),
                    ScalarTerm::StructuralRead { root, path, scalar_type } => {
                        steps.clear();
                        steps.extend(path.iter().map(|step| match step {
                            ScalarReadProjection::Referent => ReadStep::Referent,
                            ScalarReadProjection::Extent => ReadStep::Extent,
                            ScalarReadProjection::Alignment => ReadStep::Alignment,
                            ScalarReadProjection::Static(segment) => ReadStep::Static(*segment),
                            ScalarReadProjection::Index(_) => ReadStep::Index,
                        }));
                        Kind::StructuralRead(*root, self.reads.intern(steps), *scalar_type)
                    }
                    ScalarTerm::BooleanField { version, root, path } =>
                        Kind::BooleanField(*version, *root, self.paths.intern(path)),
                    ScalarTerm::IntegerField { version, root, path, scalar_type } =>
                        Kind::IntegerField(*version, *root, self.paths.intern(path), *scalar_type),
                    ScalarTerm::IeeeFloatField { version, root, path, format } =>
                        Kind::IeeeFloatField(*version, *root, self.paths.intern(path), *format),
                    ScalarTerm::ViewExtent { root, path, scalar_type } =>
                        Kind::ViewExtent(*root, self.paths.intern(path), *scalar_type),
                    ScalarTerm::ByteSequencePredicate { predicate, root, path } =>
                        Kind::ByteSequencePredicate(*predicate, *root, self.paths.intern(path)),
                    ScalarTerm::WideInteger { scalar_type, value } =>
                        Kind::WideInteger(*scalar_type, self.wide_integers.intern((**value).clone())),
                }
            }

            fn expand(&self, kind: Kind, mut children: impl Iterator<Item=ScalarTerm>) -> ScalarTerm {
                match kind {
                    $( Kind::$variant { $( $field, )* } => ScalarTerm::$variant {
                        $( $field, )* $( $child: Box::new(children.next().expect("scalar operand")), )*
                    }, )*
                    Kind::Boolean(value) => ScalarTerm::Boolean(value),
                    Kind::IeeeFloatLiteral(value) => ScalarTerm::IeeeFloatLiteral(value),
                    Kind::DeclarationApplication(declaration, scalar_type) => ScalarTerm::DeclarationApplication {
                        declaration, scalar_type, arguments: children.collect()
                    },
                    Kind::StructuralRead(root, path, scalar_type) => ScalarTerm::StructuralRead {
                        root, scalar_type, path: self.reads.get(path).iter().map(|step| match *step {
                            ReadStep::Referent => ScalarReadProjection::Referent,
                            ReadStep::Extent => ScalarReadProjection::Extent,
                            ReadStep::Alignment => ScalarReadProjection::Alignment,
                            ReadStep::Static(segment) => ScalarReadProjection::Static(segment),
                            ReadStep::Index => ScalarReadProjection::Index(Box::new(children.next().expect("index operand"))),
                        }).collect()
                    },
                    Kind::BooleanField(version, root, span) => ScalarTerm::BooleanField {
                        version, root, path: self.paths.get(span).to_vec()
                    },
                    Kind::IntegerField(version, root, span, scalar_type) => ScalarTerm::IntegerField {
                        version, root, path: self.paths.get(span).to_vec(), scalar_type
                    },
                    Kind::IeeeFloatField(version, root, span, format) => ScalarTerm::IeeeFloatField {
                        version, root, path: self.paths.get(span).to_vec(), format
                    },
                    Kind::ViewExtent(root, span, scalar_type) => ScalarTerm::ViewExtent {
                        root, path: self.paths.get(span).to_vec(), scalar_type
                    },
                    Kind::ByteSequencePredicate(predicate, root, span) => ScalarTerm::ByteSequencePredicate {
                        predicate, root, path: self.paths.get(span).to_vec()
                    },
                    Kind::WideInteger(scalar_type, value) => ScalarTerm::WideInteger {
                        scalar_type, value: Box::new(self.wide_integers.get(value).clone())
                    },
                }
            }
        }
    }
}

term_forms! {
    Application { application: ScalarApplicationId, scalar_type: ScalarType; },
    Value { id: ValueId, scalar_type: ScalarType; },
    Integer { scalar_type: IntegerType, value: IntegerValue; },
    BooleanNot { ; operand }, BooleanEqual { ; left, right },
    IntegerEqual { scalar_type: IntegerType; left, right },
    IntegerLessThan { scalar_type: IntegerType; left, right },
    IntegerLessOrEqual { scalar_type: IntegerType; left, right },
    IntegerBitwiseAnd { scalar_type: IntegerType; left, right },
    IntegerBitwiseNot { scalar_type: IntegerType; operand },
    IeeeFloatBits { format: IeeeFloatFormat; operand },
    IntegerWiden { source_type: IntegerType, target_type: IntegerType; operand },
    IntegerExactCast { source_type: IntegerType, target_type: IntegerType; operand },
    IntegerBitwiseOr { scalar_type: IntegerType; left, right },
    IntegerBitwiseXor { scalar_type: IntegerType; left, right },
    WrappingIntegerShiftLeft { value_type: IntegerType, count_type: IntegerType; value, count },
    WrappingIntegerShiftRight { value_type: IntegerType, count_type: IntegerType; value, count },
    ExactIntegerShiftLeft { value_type: IntegerType, count_type: IntegerType; value, count },
    ExactIntegerShiftRight { value_type: IntegerType, count_type: IntegerType; value, count },
    ExactIntegerAdd { scalar_type: IntegerType; left, right },
    ExactIntegerSubtract { scalar_type: IntegerType; left, right },
    ExactIntegerMultiply { scalar_type: IntegerType; left, right },
    ExactIntegerDivide { scalar_type: IntegerType; left, right },
    ExactIntegerRemainder { scalar_type: IntegerType; left, right },
    WrappingIntegerDivide { scalar_type: IntegerType; left, right },
    WrappingIntegerRemainder { scalar_type: IntegerType; left, right },
    SaturatingIntegerDivide { scalar_type: IntegerType; left, right },
    SaturatingIntegerRemainder { scalar_type: IntegerType; left, right },
    WrappingIntegerAdd { scalar_type: IntegerType; left, right },
    SaturatingIntegerAdd { scalar_type: IntegerType; left, right },
    WrappingIntegerSubtract { scalar_type: IntegerType; left, right },
    SaturatingIntegerSubtract { scalar_type: IntegerType; left, right },
    WrappingIntegerMultiply { scalar_type: IntegerType; left, right },
    SaturatingIntegerMultiply { scalar_type: IntegerType; left, right },
}

impl Terms {
    pub fn share_body(&mut self) {
        self.rows.share_body();
        self.children.share_body();
        self.paths.share_body();
        self.reads.share_body();
        self.wide_integers.share_body();
    }

    pub fn intern(&mut self, term: &ScalarTerm) -> TermId {
        let mut steps = Vec::new();
        postorder(term, ScalarTerm::append_operands, |term, output, count| {
            let start = output.len() - count;
            let children = self.children.intern(&output[start..]);
            output.truncate(start);
            let kind = self.kind(term, &mut steps);
            TermId(self.rows.intern(Node { kind, children }))
        })
    }

    pub fn term(&self, id: TermId) -> ScalarTerm {
        postorder(
            id,
            |id, work| work.extend(self.children.get(self.rows.get(id.0).children)),
            |id, output, count| {
                let start = output.len() - count;
                self.expand(self.rows.get(id.0).kind, output.drain(start..))
            },
        )
    }
}
