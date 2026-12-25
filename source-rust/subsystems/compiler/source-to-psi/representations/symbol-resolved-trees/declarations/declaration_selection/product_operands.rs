// Support module for `declaration_selection`: arena-backed static operand
// graphs, expressions, patterns, and environments for Build product requests.

use arena::{Arena, Handle, HandleSpan};
use source_text::SourceSpan;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductOperandName {
    pub text: Box<str>,
    pub source_span: SourceSpan,
    pub declaration: Option<SourceSpan>,
    pub builtin_type: Option<symbols::BuiltinTypeAtom>,
    pub builtin_function: Option<symbols::BuiltinFunction>,
    pub authored_selection: Handle<ProductOperandSelection>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductStaticOperandGraph {
    pub root: Handle<ProductStaticOperand>,
    pub names: Arena<ProductOperandName>,
    pub operands: Arena<ProductStaticOperand>,
    pub applications: Arena<ProductStaticApplication>,
    pub types: Arena<ProductOperandType>,
    pub expressions: Arena<ProductOperandExpression>,
    pub selections: Arena<ProductOperandSelection>,
    pub constraints: Arena<ProductOperandConstraint>,
    pub fields: Arena<ProductOperandField>,
    pub match_subjects: Arena<ProductMatchSubject>,
    pub match_captures: Arena<Handle<ProductMatchSubject>>,
    pub match_patterns: Arena<ProductMatchPattern>,
    pub match_arms: Arena<ProductMatchArm>,
    pub match_fields: Arena<ProductMatchField>,
    pub proof_selectors: Arena<ProductProofSelector>,
    pub type_arguments: Arena<Handle<ProductOperandType>>,
    pub static_arguments: Arena<Handle<ProductStaticOperand>>,
    pub expression_arguments: Arena<Handle<ProductOperandExpression>>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductStaticOperand {
    pub authored_selection: Handle<ProductOperandSelection>,
    pub path: HandleSpan<ProductOperandName>,
    pub application: Handle<ProductStaticApplication>,
    pub structural_type: Handle<ProductOperandType>,
    pub integer: Option<numeric_literals::IntegerLiteral>,
    pub projection: Option<(Handle<ProductOperandName>, Handle<ProductOperandName>)>,
    pub declaration: Option<SourceSpan>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductStaticApplication {
    pub lifetimes: HandleSpan<ProductOperandName>,
    pub arguments: HandleSpan<Handle<ProductStaticOperand>>,
    pub member: Handle<ProductStaticOperand>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum ProductOperandType {
    CanonicalConst(application_identity::const_value::CanonicalConstValue),
    #[default]
    Invalid,
    Unit,
    Named(Handle<ProductOperandName>),
    Generic {
        name: Handle<ProductOperandName>,
        lifetimes: HandleSpan<ProductOperandName>,
        arguments: HandleSpan<Handle<ProductOperandType>>,
    },
    Reference {
        referee: Handle<ProductOperandType>,
        access: language_core::ReferenceAccess,
        lifetime: Option<Handle<ProductOperandName>>,
    },
    Array {
        element: Handle<ProductOperandType>,
        length: ProductArrayLength,
    },
    Slice(Handle<ProductOperandType>),
    Constrained {
        base: Handle<ProductOperandType>,
        constraints: HandleSpan<ProductOperandConstraint>,
    },
    Dynamic {
        name: Handle<ProductOperandName>,
        arguments: HandleSpan<Handle<ProductOperandType>>,
    },
    ConstExpression(Handle<ProductOperandExpression>),
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum ProductArrayLength {
    Literal(usize),
    Expression(Handle<ProductOperandType>),
    Parameter(Handle<ProductOperandName>),
    Call(Handle<ProductOperandName>),
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum ProductOperandConstraint {
    #[default]
    Invalid,
    Named(Handle<ProductOperandName>),

    Arithmetic(numerics::arithmetic::ArithmeticDomain),
    Domain {
        name: Handle<ProductOperandName>,
        arguments: HandleSpan<Handle<ProductOperandType>>,
    },
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductOperandExpression {
    pub source_span: SourceSpan,
    pub authored_selections: HandleSpan<ProductOperandSelection>,
    pub kind: ProductExpressionKind,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductOperandSelection {
    pub source_span: SourceSpan,
    pub exposure: super::AuthoredDeclarationSelectionExposure,
    pub kind: Option<super::AuthoredDeclarationSelectionKind>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductOperandField {
    pub name: Handle<ProductOperandName>,
    pub value: Handle<ProductOperandExpression>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum ProductExpressionKind {
    #[default]
    Invalid,
    Match {
        subjects: HandleSpan<Handle<ProductMatchSubject>>,
        arms: HandleSpan<ProductMatchArm>,
    },
    SavedSubject {
        component: language_core::PatternComponent,
        capture: Handle<ProductMatchSubject>,
        pattern_head: Handle<ProductOperandExpression>,
    },
    Borrow {
        target: Handle<ProductOperandExpression>,
        access: language_core::ReferenceAccess,
    },
    Atomic {
        value: Handle<ProductOperandExpression>,
        result: Handle<ProductOperandExpression>,
        ordering: language_core::atomic::AtomicOrderingPlan,
        result_custody: language_core::atomic::AtomicExpressionResultCustody,
    },
    Range {
        start: Handle<ProductOperandExpression>,
        end: Handle<ProductOperandExpression>,
        inclusive: bool,
    },
    Membership {
        value: Handle<ProductOperandExpression>,
        domain: HandleSpan<ProductOperandName>,
        declaration: Option<SourceSpan>,
        case_type: Option<SourceSpan>,
        case: Option<SourceSpan>,
    },
    ZeroValue(Handle<ProductOperandType>),
    UndeterminedNaN(numeric_literals::FloatFormat),
    Integer(numeric_literals::IntegerLiteral),
    Boolean(bool),
    Float(numeric_literals::FloatLiteral),
    Text(Vec<u8>),
    Name(HandleSpan<ProductOperandName>),
    Unary {
        operator: ProductUnaryOperator,
        operand: Handle<ProductOperandExpression>,
    },
    Binary {
        left: Handle<ProductOperandExpression>,
        operator: ProductBinaryOperator,
        right: Handle<ProductOperandExpression>,
    },
    Call {
        receiver: Handle<ProductOperandExpression>,
        target: Handle<ProductOperandName>,
        owner: Handle<ProductOperandType>,
        static_arguments: HandleSpan<Handle<ProductStaticOperand>>,
        arguments: HandleSpan<Handle<ProductOperandExpression>>,
        evidence: HandleSpan<ProductOperandName>,
        acknowledgement: language_core::CallOperationalAcknowledgement,
    },
    Member {
        receiver: Handle<ProductOperandExpression>,
        member: Handle<ProductOperandName>,
    },
    Indexed {
        receiver: Handle<ProductOperandExpression>,
        index: Handle<ProductOperandExpression>,
    },
    Array(HandleSpan<Handle<ProductOperandExpression>>),
    Record {
        zero_omitted_fields: bool,
        name: Handle<ProductOperandName>,
        case: Option<Handle<ProductOperandName>>,
        fields: HandleSpan<ProductOperandField>,
    },
    Cast {
        value: Handle<ProductOperandExpression>,
        target: Handle<ProductOperandType>,
        policy: numerics::arithmetic::ArithmeticDomain,
        domain: HandleSpan<ProductOperandName>,
        domain_arguments: HandleSpan<Handle<ProductOperandType>>,
        form: language_core::cast_form::CastForm,
    },
    TypeExpression(Handle<ProductOperandType>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum ProductUnaryOperator {
    BitwiseNot,
    LogicalNot,
    Dereference,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum ProductBinaryOperator {
    CaseMembership,
    Add,
    And,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
    Divide,
    Equal,
    Greater,
    GreaterOrEqual,
    Less,
    LessOrEqual,
    Modulo,
    Multiply,
    NotEqual,
    Or,
    ShiftLeft,
    ShiftRight,
    Subtract,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductMatchSubject {
    pub subject: Handle<ProductOperandExpression>,
}
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductMatchArm {
    pub patterns: HandleSpan<ProductMatchPattern>,
    pub guard: Handle<ProductOperandExpression>,
    pub value: Handle<ProductOperandExpression>,
    pub source_span: SourceSpan,
}
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum ProductMatchPattern {
    #[default]
    Wildcard,
    Value(Handle<ProductOperandExpression>),
    Destructure {
        head: Handle<ProductOperandExpression>,
        fields: HandleSpan<ProductMatchField>,
        has_rest: bool,
        guard: Handle<ProductOperandExpression>,
        condition: Handle<ProductOperandExpression>,
        proof_selectors: HandleSpan<ProductProofSelector>,
    },
}
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductMatchField {
    pub component: language_core::PatternComponent,
    pub member: Handle<ProductOperandName>,
    pub action: ProductMatchFieldAction,
}
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum ProductMatchFieldAction {
    Bind(Handle<ProductOperandName>),
    Equal(Handle<ProductOperandExpression>),
    #[default]
    Waive,
}
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductProofSelector {
    pub output: Handle<ProductOperandName>,
    pub binding: Handle<ProductOperandName>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductStaticEnvironment {
    pub identity: Vec<u8>,
    pub template: Option<SourceSpan>,
    pub lexical_owner: Option<SourceSpan>,
    pub graph: ProductStaticOperandGraph,
    pub bindings: Arena<ProductStaticEnvironmentBinding>,
    pub lifetimes: Arena<ProductStaticEnvironmentLifetime>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductStaticEnvironmentBinding {
    pub parameter: SourceSpan,
    pub argument: Handle<ProductStaticOperand>,
    pub lexical_owner: SourceSpan,
    pub declared_type: Handle<ProductOperandType>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductStaticEnvironmentLifetime {
    pub parameter_owner: SourceSpan,
    pub parameter_ordinal: u32,
    pub argument: Handle<ProductOperandName>,
    pub lexical_owner: SourceSpan,
}

impl ProductStaticEnvironment {
    pub fn remap_source_spans(&mut self, mut remap: impl FnMut(SourceSpan) -> SourceSpan) {
        self.template = self.template.map(&mut remap);
        self.lexical_owner = self.lexical_owner.map(&mut remap);
        self.graph.remap_source_spans(&mut remap);
        self.bindings.for_each_mut(|_, binding| {
            binding.parameter = remap(binding.parameter);
            binding.lexical_owner = remap(binding.lexical_owner);
        });
        self.lifetimes.for_each_mut(|_, binding| {
            binding.parameter_owner = remap(binding.parameter_owner);
            binding.lexical_owner = remap(binding.lexical_owner);
        });
    }
}
impl ProductStaticOperandGraph {
    pub fn remap_source_spans(&mut self, mut remap: impl FnMut(SourceSpan) -> SourceSpan) {
        self.names.for_each_mut(|_, name| {
            name.source_span = remap(name.source_span);
            name.declaration = name.declaration.map(&mut remap);
        });
        self.operands.for_each_mut(|_, operand| {
            operand.declaration = operand.declaration.map(&mut remap);
        });
        self.expressions.for_each_mut(|_, expression| {
            expression.source_span = remap(expression.source_span);
            if let ProductExpressionKind::Membership {
                declaration,
                case_type,
                case,
                ..
            } = &mut expression.kind
            {
                *declaration = declaration.map(&mut remap);
                *case_type = case_type.map(&mut remap);
                *case = case.map(&mut remap);
            }
        });
        self.selections
            .for_each_mut(|_, selection| selection.source_span = remap(selection.source_span));
        self.match_arms
            .for_each_mut(|_, arm| arm.source_span = remap(arm.source_span));
    }

    /// A file-qualified argument requests a lookup in the scope that wrote it.
    /// Keep the first occurrence of each file alias in each authored source.
    pub fn file_qualifiers(&self) -> impl Iterator<Item = (SourceSpan, &str)> {
        let mut seen: Vec<(source_text::SourceId, &str)> = Vec::new();
        self.names.iter().filter_map(move |(_, name)| {
            let alias = semantic_vocabulary::SourceLocator::alias_component(&name.text)
                .or_else(|| semantic_vocabulary::SourceLocator::parse(&name.text)?.alias)?;
            let key = (name.source_span.source_id, alias);
            if seen.contains(&key) {
                return None;
            }
            seen.push(key);
            Some((name.source_span, alias))
        })
    }

    pub fn authored_operand_span(&self, leading: SourceSpan) -> SourceSpan {
        let mut end = leading.span.end;
        // Only extend across spans in the same source file at or after the
        // leading offset so imported declarations never distort the authored range.
        let mut include = |span: SourceSpan| {
            if span.source_id == leading.source_id && span.span.start >= leading.span.start {
                end = end.max(span.span.end);
            }
        };
        for (_, name) in self.names.iter() {
            include(name.source_span);
        }
        for (_, expression) in self.expressions.iter() {
            include(expression.source_span);
        }
        for (_, arm) in self.match_arms.iter() {
            include(arm.source_span);
        }
        SourceSpan::new(
            leading.source_id,
            source_text::Span::new(leading.span.start, end),
        )
    }
}
