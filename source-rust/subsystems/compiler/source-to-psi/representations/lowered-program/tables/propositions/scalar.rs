// Support module for `propositions`: hash-conses `ScalarTerm` expression trees
// into dense `TermId` rows backed by `arena::Rows` and `arena::Slices`.

use super::arena::{INLINE_RECURSION_DEPTH, Rows, Slices, Span, postorder};
use semantic_vocabulary::{
    BooleanWidth, ByteSequencePredicate, CanonicalStructuralPathSegment as Segment,
    ClauseDeclaration, ContentPlaceVersion, IeeeFloatFormat, IeeeFloatValue, IntegerType,
    IntegerValue, PlaceId, ScalarApplicationId, ScalarReadProjection, ScalarTerm, ScalarType,
    ValueId,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TermId(u32);
impl TermId {
    pub fn offset(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScalarTermView {
    Value(ValueId, ScalarType),
    Integer(IntegerType, IntegerValue),
    Boolean(bool),
    ExactAdd(IntegerType, TermId, TermId),
    ExactSub(IntegerType, TermId, TermId),
    IntegerLessThan(IntegerType, TermId, TermId),
    IntegerLessOrEqual(IntegerType, TermId, TermId),
    IntegerEqual(IntegerType, TermId, TermId),
    BooleanNot(TermId),
    BooleanEqual(TermId, TermId),
    Other,
}
impl ScalarTermView {
    pub fn leaf(self) -> Option<ScalarTerm> {
        match self {
            Self::Value(id, scalar_type) => Some(ScalarTerm::Value { id, scalar_type }),
            Self::Integer(scalar_type, value) => Some(ScalarTerm::Integer { scalar_type, value }),
            Self::Boolean(value) => Some(ScalarTerm::Boolean(value)),
            Self::ExactAdd(..)
            | Self::ExactSub(..)
            | Self::IntegerLessThan(..)
            | Self::IntegerLessOrEqual(..)
            | Self::IntegerEqual(..)
            | Self::BooleanNot(..)
            | Self::BooleanEqual(..)
            | Self::Other => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum ReadStep {
    Referent,
    Extent,
    Alignment,
    Static(Segment),
    Index,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct IntTypeId(u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct ScalarTypeId(u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct IntValId(u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Value(ValueId, ScalarTypeId),
    IntLit(IntTypeId, IntValId),
    BoolLit(bool),
    Unary(u32, Span),
    Binary(u32, Span),
    Cold(u32),
}
const _: () = assert!(std::mem::size_of::<Node>() <= 16 && !std::mem::needs_drop::<Node>());

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct FieldReadMeta {
    kind: ColdKind,
    children: Span,
}

#[derive(Debug, Default, Clone)]
struct ColdTerms {
    field_reads: Rows<FieldReadMeta>,
    paths: Slices<Segment>, // Static field/case/index path segments shared by field and extent terms.
    reads: Slices<ReadStep>, // Structural read step templates whose `ReadStep::Index` entries consume `children` in order.
    wide_integers: Rows<bignum::BigInt>,
}

impl ColdTerms {
    fn is_body_packed(&self) -> bool {
        self.field_reads.is_body_packed()
            && self.paths.is_body_packed()
            && self.reads.is_body_packed()
            && self.wide_integers.is_body_packed()
    }

    fn share_body(&mut self) {
        self.field_reads.share_body();
        self.paths.share_body();
        self.reads.share_body();
        self.wide_integers.share_body();
    }
}

#[derive(Debug, Default, Clone)]
pub(super) struct Terms {
    rows: Rows<Node>,
    int_types: Rows<IntegerType>,
    scalar_types: Rows<ScalarType>,
    int_values: Rows<IntegerValue>,
    operators: Rows<Operator>,
    children: Slices<TermId>, // Child `TermId`s in operand order (for `StructuralRead`, only the dynamic `Index` operands).
    cold: Option<Box<ColdTerms>>,
}

const _: () = assert!(std::mem::size_of::<Terms>() == 152);

impl std::hash::Hash for Terms {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.rows.hash(state);
        self.int_types.hash(state);
        self.scalar_types.hash(state);
        self.int_values.hash(state);
        self.operators.hash(state);
        self.children.hash(state);
        if let Some(cold) = &self.cold {
            cold.field_reads.hash(state);
            cold.paths.hash(state);
            cold.reads.hash(state);
            cold.wide_integers.hash(state);
        } else {
            0usize.hash(state);
            0usize.hash(state);
            0usize.hash(state);
            0usize.hash(state);
        }
    }
}

impl Terms {
    pub(super) fn hash_empty<H: std::hash::Hasher>(state: &mut H) {
        use std::hash::Hash as _;
        for _ in 0..10 {
            0usize.hash(state);
        }
    }

    #[inline]
    fn cold_mut(&mut self) -> &mut ColdTerms {
        self.cold
            .get_or_insert_with(|| Box::new(ColdTerms::default()))
    }

    pub fn is_body_packed(&self) -> bool {
        self.rows.is_body_packed()
            && self.int_types.is_body_packed()
            && self.scalar_types.is_body_packed()
            && self.int_values.is_body_packed()
            && self.operators.is_body_packed()
            && self.children.is_body_packed()
            && self.cold.as_deref().is_none_or(ColdTerms::is_body_packed)
    }

    pub fn pack_wave(terms_list: &mut [&mut Self]) {
        if terms_list.iter().all(|terms| terms.is_body_packed()) {
            return;
        }
        Rows::pack_wave(terms_list.iter_mut().map(|terms| &mut terms.rows));
        Rows::pack_wave(terms_list.iter_mut().map(|terms| &mut terms.int_types));
        Rows::pack_wave(terms_list.iter_mut().map(|terms| &mut terms.scalar_types));
        Rows::pack_wave(terms_list.iter_mut().map(|terms| &mut terms.int_values));
        Rows::pack_wave(terms_list.iter_mut().map(|terms| &mut terms.operators));
        Slices::pack_wave(terms_list.iter_mut().map(|terms| &mut terms.children));
        Rows::pack_wave(
            terms_list
                .iter_mut()
                .filter_map(|terms| terms.cold.as_deref_mut().map(|cold| &mut cold.field_reads)),
        );
        Slices::pack_wave(
            terms_list
                .iter_mut()
                .filter_map(|terms| terms.cold.as_deref_mut().map(|cold| &mut cold.paths)),
        );
        Slices::pack_wave(
            terms_list
                .iter_mut()
                .filter_map(|terms| terms.cold.as_deref_mut().map(|cold| &mut cold.reads)),
        );
        Rows::pack_wave(terms_list.iter_mut().filter_map(|terms| {
            terms
                .cold
                .as_deref_mut()
                .map(|cold| &mut cold.wide_integers)
        }));
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum ColdKind {
    Application(ScalarApplicationId, ScalarType),
    IeeeFloatLiteral(IeeeFloatValue),
    DeclarationApplication(ClauseDeclaration, ScalarType),
    StructuralRead(ContentPlaceVersion, PlaceId, Span, ScalarType),
    BooleanField(ContentPlaceVersion, PlaceId, Span, BooleanWidth),
    IntegerField(ContentPlaceVersion, PlaceId, Span, IntegerType),
    IeeeFloatField(ContentPlaceVersion, PlaceId, Span, IeeeFloatFormat),
    ViewExtent(PlaceId, Span, IntegerType),
    ByteSequencePredicate(ByteSequencePredicate, PlaceId, Span),
    WideInteger(IntegerType, u32),
}

fn read_step(step: &ScalarReadProjection) -> ReadStep {
    match step {
        ScalarReadProjection::Referent => ReadStep::Referent,
        ScalarReadProjection::Extent => ReadStep::Extent,
        ScalarReadProjection::Alignment => ReadStep::Alignment,
        ScalarReadProjection::Static(segment) => ReadStep::Static(*segment),
        ScalarReadProjection::Index(_) => ReadStep::Index,
    }
}

// Insertion and read-only probes must encode exactly the same key.
macro_rules! row {
    (insert,$rows:expr,$value:expr) => {
        $rows.intern($value)
    };
    (probe,$rows:expr,$value:expr) => {
        $rows.find(&$value)?
    };
}
macro_rules! cold_row {
    (insert,$tables:ident,$field:ident,$value:expr) => {
        $tables.cold_mut().$field.intern($value)
    };
    (probe,$tables:ident,$field:ident,$value:expr) => {
        $tables.cold.as_deref()?.$field.find(&$value)?
    };
}
macro_rules! cold_slice {
    (insert,$tables:ident,$field:ident,$value:expr) => {
        $tables.cold_mut().$field.intern($value)
    };
    (probe,$tables:ident,$field:ident,$value:expr) => {
        $tables.cold.as_deref()?.$field.find($value)?
    };
}
macro_rules! cold_wide {
    (insert,$tables:ident,$field:ident,$value:expr) => {
        $tables.cold_mut().$field.intern_ref($value)
    };
    (probe,$tables:ident,$field:ident,$value:expr) => {
        $tables.cold.as_deref()?.$field.find($value)?
    };
}
macro_rules! term_forms {
    ($( $variant:ident { $( $field:ident : $ty:ident ),* ; $( $child:ident ),* } ),* $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        enum Operator {
            $( $variant { $( $field: $ty, )* }, )*
        }
        macro_rules! encode {
            ($mode:ident,$tables:ident,$term:ident,$children:ident,$path:expr) => {{
                'encoded: {
                    let kind = match $term {
                        $( ScalarTerm::$variant { $( $field, )* $( $child: _, )* } => {
                            let operator = Operator::$variant { $( $field: *$field, )* };
                            let id = row!($mode, $tables.operators, operator);
                            break 'encoded if $tables.children.get($children).len() == 1 {
                                Node::Unary(id, $children)
                            } else {
                                Node::Binary(id, $children)
                            };
                        }, )*
                        ScalarTerm::Value { id, scalar_type } => break 'encoded Node::Value(
                            *id, ScalarTypeId(row!($mode, $tables.scalar_types, *scalar_type)),
                        ),
                        ScalarTerm::Integer { scalar_type, value } => break 'encoded Node::IntLit(
                            IntTypeId(row!($mode, $tables.int_types, *scalar_type)),
                            IntValId(row!($mode, $tables.int_values, *value)),
                        ),
                        ScalarTerm::Boolean(value) => break 'encoded Node::BoolLit(*value),
                        ScalarTerm::Application { application, scalar_type } =>
                            ColdKind::Application(*application, *scalar_type),
                        ScalarTerm::IeeeFloatLiteral(value) => ColdKind::IeeeFloatLiteral(*value),
                        ScalarTerm::DeclarationApplication { declaration, scalar_type, .. } =>
                            ColdKind::DeclarationApplication(*declaration, *scalar_type),
                        ScalarTerm::StructuralRead { version, root, path: _, scalar_type } => {
                            ColdKind::StructuralRead(*version, *root, $path, *scalar_type)
                        }
                        ScalarTerm::BooleanField { version, root, path, width } =>
                            ColdKind::BooleanField(*version, *root, cold_slice!($mode, $tables, paths, path), *width),
                        ScalarTerm::IntegerField { version, root, path, scalar_type } =>
                            ColdKind::IntegerField(*version, *root, cold_slice!($mode, $tables, paths, path), *scalar_type),
                        ScalarTerm::IeeeFloatField { version, root, path, format } =>
                            ColdKind::IeeeFloatField(*version, *root, cold_slice!($mode, $tables, paths, path), *format),
                        ScalarTerm::ViewExtent { root, path, scalar_type } =>
                            ColdKind::ViewExtent(*root, cold_slice!($mode, $tables, paths, path), *scalar_type),
                        ScalarTerm::ByteSequencePredicate { predicate, root, path } =>
                            ColdKind::ByteSequencePredicate(*predicate, *root, cold_slice!($mode, $tables, paths, path)),
                        ScalarTerm::WideInteger { scalar_type, value } =>
                            ColdKind::WideInteger(*scalar_type, cold_wide!($mode, $tables, wide_integers, value)),
                    };
                    let payload = FieldReadMeta { kind, children: $children };
                    Node::Cold(cold_row!($mode, $tables, field_reads, payload))
                }
            }};
        }
        impl Terms {
            fn expand(&self, node: Node, mut children: impl Iterator<Item = ScalarTerm>) -> ScalarTerm {
                match node {
                    Node::Value(id, ty) => ScalarTerm::Value {
                        id, scalar_type: *self.scalar_types.get(ty.0),
                    },
                    Node::IntLit(ty, id) => ScalarTerm::Integer {
                        scalar_type: *self.int_types.get(ty.0), value: *self.int_values.get(id.0),
                    },
                    Node::BoolLit(value) => ScalarTerm::Boolean(value),
                    Node::Unary(operator, _) | Node::Binary(operator, _) => match *self.operators.get(operator) {
                    $( Operator::$variant { $( $field, )* } => ScalarTerm::$variant {
                        $( $field, )* $( $child: Box::new(children.next().expect("scalar operand")), )*
                    }, )*
                  },
                    Node::Cold(id) => self.expand_cold(id, children),
                }
            }
        }
    }
}
term_forms! {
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
    fn expand_cold(&self, id: u32, mut children: impl Iterator<Item = ScalarTerm>) -> ScalarTerm {
        let cold = self
            .cold
            .as_deref()
            .expect("cold terms exist for Node::Cold");
        match cold.field_reads.get(id).kind {
            ColdKind::Application(application, scalar_type) => ScalarTerm::Application {
                application,
                scalar_type,
            },
            ColdKind::IeeeFloatLiteral(value) => ScalarTerm::IeeeFloatLiteral(value),
            ColdKind::DeclarationApplication(declaration, scalar_type) => {
                ScalarTerm::DeclarationApplication {
                    declaration,
                    scalar_type,
                    arguments: children.collect(),
                }
            }
            ColdKind::StructuralRead(version, root, path, scalar_type) => {
                ScalarTerm::StructuralRead {
                    version,
                    root,
                    scalar_type,
                    path: cold
                        .reads
                        .get(path)
                        .iter()
                        .map(|step| match *step {
                            ReadStep::Referent => ScalarReadProjection::Referent,
                            ReadStep::Extent => ScalarReadProjection::Extent,
                            ReadStep::Alignment => ScalarReadProjection::Alignment,
                            ReadStep::Static(segment) => ScalarReadProjection::Static(segment),
                            ReadStep::Index => ScalarReadProjection::Index(Box::new(
                                children.next().expect("index operand"),
                            )),
                        })
                        .collect(),
                }
            }
            ColdKind::BooleanField(version, root, span, width) => ScalarTerm::BooleanField {
                width,
                version,
                root,
                path: cold.paths.get(span).to_vec(),
            },
            ColdKind::IntegerField(version, root, span, scalar_type) => ScalarTerm::IntegerField {
                version,
                root,
                path: cold.paths.get(span).to_vec(),
                scalar_type,
            },
            ColdKind::IeeeFloatField(version, root, span, format) => ScalarTerm::IeeeFloatField {
                version,
                root,
                path: cold.paths.get(span).to_vec(),
                format,
            },
            ColdKind::ViewExtent(root, span, scalar_type) => ScalarTerm::ViewExtent {
                root,
                path: cold.paths.get(span).to_vec(),
                scalar_type,
            },
            ColdKind::ByteSequencePredicate(predicate, root, span) => {
                ScalarTerm::ByteSequencePredicate {
                    predicate,
                    root,
                    path: cold.paths.get(span).to_vec(),
                }
            }
            ColdKind::WideInteger(scalar_type, value) => ScalarTerm::WideInteger {
                scalar_type,
                value: Box::new(cold.wide_integers.get(value).clone()),
            },
        }
    }

    fn encode_node(
        &mut self,
        term: &ScalarTerm,
        children: Span,
        steps: &mut Vec<ReadStep>,
    ) -> Node {
        encode!(insert, self, term, children, {
            let ScalarTerm::StructuralRead { path, .. } = term else {
                unreachable!()
            };
            steps.clear();
            steps.extend(path.iter().map(read_step));
            self.cold_mut().reads.intern(steps)
        })
    }
    fn probe(&self, term: &ScalarTerm, children: Span) -> Option<TermId> {
        let node = encode!(probe, self, term, children, {
            let ScalarTerm::StructuralRead { path, .. } = term else {
                unreachable!()
            };
            self.cold
                .as_deref()?
                .reads
                .find_mapped(path.iter().map(|step| Some(read_step(step))))?
        });
        self.rows.find(&node).map(TermId)
    }

    fn operands(&self, node: Node) -> &[TermId] {
        match node {
            Node::Unary(_, span) | Node::Binary(_, span) => self.children.get(span),
            Node::Cold(id) => self.children.get(
                self.cold
                    .as_deref()
                    .expect("cold terms exist for Node::Cold")
                    .field_reads
                    .get(id)
                    .children,
            ),
            Node::Value(..) | Node::IntLit(..) | Node::BoolLit(_) => &[],
        }
    }

    pub fn as_value_id(&self, id: TermId) -> Option<ValueId> {
        if let Node::Value(value, _) = *self.rows.get(id.0) {
            Some(value)
        } else {
            None
        }
    }
    pub fn view(&self, id: TermId) -> Option<ScalarTermView> {
        use ScalarTermView as View;
        if id.offset() >= self.rows.len() {
            return None;
        }
        Some(match *self.rows.get(id.0) {
            Node::Value(value, ty) => View::Value(value, *self.scalar_types.get(ty.0)),
            Node::IntLit(ty, value) => {
                View::Integer(*self.int_types.get(ty.0), *self.int_values.get(value.0))
            }
            Node::BoolLit(value) => View::Boolean(value),
            Node::Cold(_) => View::Other,
            Node::Unary(operator, span) | Node::Binary(operator, span) => {
                let children = self.children.get(span);
                match *self.operators.get(operator) {
                    Operator::BooleanNot {} => View::BooleanNot(children[0]),
                    Operator::BooleanEqual {} => View::BooleanEqual(children[0], children[1]),
                    Operator::ExactIntegerAdd { scalar_type } => {
                        View::ExactAdd(scalar_type, children[0], children[1])
                    }
                    Operator::ExactIntegerSubtract { scalar_type } => {
                        View::ExactSub(scalar_type, children[0], children[1])
                    }
                    Operator::IntegerLessThan { scalar_type } => {
                        View::IntegerLessThan(scalar_type, children[0], children[1])
                    }
                    Operator::IntegerLessOrEqual { scalar_type } => {
                        View::IntegerLessOrEqual(scalar_type, children[0], children[1])
                    }
                    Operator::IntegerEqual { scalar_type } => {
                        View::IntegerEqual(scalar_type, children[0], children[1])
                    }
                    Operator::IntegerBitwiseAnd { .. }
                    | Operator::IntegerBitwiseNot { .. }
                    | Operator::IeeeFloatBits { .. }
                    | Operator::IntegerWiden { .. }
                    | Operator::IntegerExactCast { .. }
                    | Operator::IntegerBitwiseOr { .. }
                    | Operator::IntegerBitwiseXor { .. }
                    | Operator::WrappingIntegerShiftLeft { .. }
                    | Operator::WrappingIntegerShiftRight { .. }
                    | Operator::ExactIntegerShiftLeft { .. }
                    | Operator::ExactIntegerShiftRight { .. }
                    | Operator::ExactIntegerMultiply { .. }
                    | Operator::ExactIntegerDivide { .. }
                    | Operator::ExactIntegerRemainder { .. }
                    | Operator::WrappingIntegerDivide { .. }
                    | Operator::WrappingIntegerRemainder { .. }
                    | Operator::SaturatingIntegerDivide { .. }
                    | Operator::SaturatingIntegerRemainder { .. }
                    | Operator::WrappingIntegerAdd { .. }
                    | Operator::SaturatingIntegerAdd { .. }
                    | Operator::WrappingIntegerSubtract { .. }
                    | Operator::SaturatingIntegerSubtract { .. }
                    | Operator::WrappingIntegerMultiply { .. }
                    | Operator::SaturatingIntegerMultiply { .. } => View::Other,
                }
            }
        })
    }

    pub fn find(&self, term: &ScalarTerm) -> Option<TermId> {
        self.find_bounded(term, INLINE_RECURSION_DEPTH)
    }
    // Cache short argument lists on the stack. Wider projections are
    // evaluated twice for collision checks, so halve the remaining recursion
    // budget to bound repeated work on nested applications.
    fn find_arguments<'a>(
        &self,
        arguments: impl Iterator<Item = &'a ScalarTerm> + Clone,
        depth: u8,
    ) -> Option<Span> {
        let mut inline = [TermId(0); 8];
        if arguments.clone().nth(inline.len()).is_some() {
            return self
                .children
                .find_mapped(arguments.map(|term| self.find_bounded(term, depth / 2)));
        }
        let mut count = 0;
        for argument in arguments {
            inline[count] = self.find_bounded(argument, depth - 1)?;
            count += 1;
        }
        self.children.find(&inline[..count])
    }

    fn find_bounded(&self, term: &ScalarTerm, depth: u8) -> Option<TermId> {
        if depth == 0 {
            return postorder(term, ScalarTerm::append_operands, |term, output, count| {
                let start = output.len() - count;
                let children = self.children.find_mapped(output[start..].iter().copied());
                output.truncate(start);
                self.probe(term, children?)
            });
        }
        let child = |term: &ScalarTerm| self.find_bounded(term, depth - 1);
        let children = match term {
            semantic_vocabulary::scalar_term_unary_operand!(operand) => {
                self.children.find(&[child(operand)?])?
            }
            semantic_vocabulary::scalar_term_binary_operands!(left, right) => {
                self.children.find(&[child(left)?, child(right)?])?
            }
            ScalarTerm::DeclarationApplication { arguments, .. } => {
                self.find_arguments(arguments.iter(), depth)?
            }
            ScalarTerm::StructuralRead { path, .. } => self.find_arguments(
                path.iter().filter_map(|step| {
                    if let ScalarReadProjection::Index(index) = step {
                        Some(index.as_ref())
                    } else {
                        None
                    }
                }),
                depth,
            )?,
            ScalarTerm::Application { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::Integer { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. } => Span::EMPTY,
        };
        self.probe(term, children)
    }
    pub fn share_body(&mut self) {
        self.rows.share_body();
        self.int_types.share_body();
        self.scalar_types.share_body();
        self.int_values.share_body();
        self.operators.share_body();
        self.children.share_body();
        if let Some(cold) = &mut self.cold {
            cold.share_body();
        }
    }

    pub fn intern(&mut self, term: &ScalarTerm) -> TermId {
        let mut steps = Vec::new();
        self.intern_bounded(term, INLINE_RECURSION_DEPTH, &mut steps)
    }

    fn intern_bounded(
        &mut self,
        term: &ScalarTerm,
        depth: u8,
        steps: &mut Vec<ReadStep>,
    ) -> TermId {
        if depth == 0 {
            return self.intern_iterative(term, steps);
        }
        let next = depth - 1;
        let children = match term {
            semantic_vocabulary::scalar_term_unary_operand!(operand) => {
                let child = self.intern_bounded(operand, next, steps);
                self.children.intern(&[child])
            }
            semantic_vocabulary::scalar_term_binary_operands!(left, right) => {
                let left = self.intern_bounded(left, next, steps);
                let right = self.intern_bounded(right, next, steps);
                self.children.intern(&[left, right])
            }
            ScalarTerm::DeclarationApplication { arguments, .. } => {
                if arguments.is_empty() {
                    Span::EMPTY
                } else if arguments.len() <= 4 {
                    let mut inline = [TermId(0); 4];
                    for (slot, argument) in inline.iter_mut().zip(arguments) {
                        *slot = self.intern_bounded(argument, next, steps);
                    }
                    self.children.intern(&inline[..arguments.len()])
                } else {
                    let mut ids = Vec::with_capacity(arguments.len());
                    for argument in arguments {
                        ids.push(self.intern_bounded(argument, next, steps));
                    }
                    self.children.intern(&ids)
                }
            }
            ScalarTerm::StructuralRead { path, .. } => {
                let mut inline = [TermId(0); 4];
                let mut inline_len = 0usize;
                let mut spilled: Option<Vec<TermId>> = None;
                for segment in path {
                    if let ScalarReadProjection::Index(index) = segment {
                        let id = self.intern_bounded(index, next, steps);
                        if let Some(vec) = &mut spilled {
                            vec.push(id);
                        } else if inline_len < inline.len() {
                            inline[inline_len] = id;
                            inline_len += 1;
                        } else {
                            let mut vec = Vec::with_capacity(inline.len() + 4);
                            vec.extend_from_slice(&inline);
                            vec.push(id);
                            spilled = Some(vec);
                        }
                    }
                }
                if let Some(vec) = spilled {
                    self.children.intern(&vec)
                } else {
                    self.children.intern(&inline[..inline_len])
                }
            }
            semantic_vocabulary::ScalarTerm::Application { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
            | semantic_vocabulary::ScalarTerm::Value { .. }
            | semantic_vocabulary::ScalarTerm::BooleanField { .. }
            | semantic_vocabulary::ScalarTerm::IntegerField { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatField { .. }
            | semantic_vocabulary::ScalarTerm::ViewExtent { .. }
            | semantic_vocabulary::ScalarTerm::Boolean(_)
            | semantic_vocabulary::ScalarTerm::Integer { .. }
            | semantic_vocabulary::ScalarTerm::ByteSequencePredicate { .. }
            | semantic_vocabulary::ScalarTerm::WideInteger { .. } => Span::EMPTY,
        };
        let node = self.encode_node(term, children, steps);
        TermId(self.rows.intern(node))
    }

    #[cold]
    fn intern_iterative(&mut self, term: &ScalarTerm, steps: &mut Vec<ReadStep>) -> TermId {
        postorder(term, ScalarTerm::append_operands, |term, output, count| {
            let start = output.len() - count;
            let children = self.children.intern(&output[start..]);
            output.truncate(start);
            let node = self.encode_node(term, children, steps);
            TermId(self.rows.intern(node))
        })
    }

    pub fn term(&self, id: TermId) -> ScalarTerm {
        self.term_bounded(id, INLINE_RECURSION_DEPTH)
    }

    fn term_bounded(&self, id: TermId, depth: u8) -> ScalarTerm {
        if depth == 0 {
            return self.term_iterative(id);
        }
        let next = depth - 1;
        let node = *self.rows.get(id.0);
        let children = self.operands(node);
        self.expand(
            node,
            children.iter().map(|&child| self.term_bounded(child, next)),
        )
    }

    #[cold]
    fn term_iterative(&self, id: TermId) -> ScalarTerm {
        postorder(
            id,
            |id, work| work.extend(self.operands(*self.rows.get(id.0))),
            |id, output, count| {
                let start = output.len() - count;
                self.expand(*self.rows.get(id.0), output.drain(start..))
            },
        )
    }
}
