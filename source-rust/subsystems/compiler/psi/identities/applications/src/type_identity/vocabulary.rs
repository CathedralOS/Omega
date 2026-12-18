// Central macro-generated tag vocabulary enums (`TypeForm`, `IndexForm`, `Label`, etc.) and their spelling audit.

pub trait Spelled: Copy {
    fn spelling(self) -> &'static str;
}

pub trait Vocabulary: Spelled + 'static {
    const ALL: &'static [Self];

    fn parse(spelling: &str) -> Option<Self>;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unadmitted {
    InvalidIdentity, // Syntax carries an error/unresolved marker that can never enter a valid artifact.
    ApplicationScope, // Syntax carries a local/elided/schema region outside an admitted declaration scope.
}

macro_rules! vocabulary {
    ($($(#[$enum_meta:meta])* $name:ident { $($(#[$variant_meta:meta])* $variant:ident = $spelling:literal,)+ })+) => {
        $(
            $(#[$enum_meta])*
            #[derive(Debug, Clone, Copy, PartialEq, Eq)]
            pub enum $name {
                $($(#[$variant_meta])* $variant,)+
            }

            impl Spelled for $name {
                fn spelling(self) -> &'static str {
                    match self {
                        $(Self::$variant => $spelling,)+
                    }
                }
            }

            impl Vocabulary for $name {
                const ALL: &'static [Self] = &[$(Self::$variant,)+];

                fn parse(spelling: &str) -> Option<Self> {
                    match spelling {
                        $($spelling => Some(Self::$variant),)+
                        _ => None,
                    }
                }
            }
        )+

        pub fn is_vocabulary_spelling(spelling: &str) -> bool {
            false $(|| $name::parse(spelling).is_some())+
        }

        #[cfg(test)]
        pub(crate) fn audit() {
            $(audit_enum::<$name>(stringify!($name));)+
        }
    };
}

// Verifies every variant spelling is unique within its enum and round-trips
// through `Reader::production` as a single token (ASCII lowercase, `-`, `_`).
#[cfg(test)]
fn audit_enum<F: Vocabulary + PartialEq + std::fmt::Debug>(name: &str) {
    let mut seen = Vec::new();
    for form in F::ALL {
        let spelling = form.spelling();
        assert!(!seen.contains(&spelling), "{name} repeats `{spelling}`");
        seen.push(spelling);
        assert_eq!(
            F::parse(spelling).as_ref(),
            Some(form),
            "{name} `{spelling}`"
        );
        let mut reader = super::framing::Reader::new(spelling);
        assert!(
            reader.production::<F>().as_ref() == Ok(form) && reader.finish().is_ok(),
            "{name} `{spelling}` must lex as one tag"
        );
    }
}

vocabulary! {
    TypeForm {
        Unit = "unit",
        Nominal = "nominal",
        CompilerType = "compiler-type",
        Reference = "ref",
        MutableReference = "ref-mut",
        WriteOnlyReference = "ref-write",
        Slice = "slice",
        Array = "array",
        Constrained = "constrained",
        Generic = "generic",
        Named = "named",

        IndexExpression = "index-expression",
        Callable = "callable",
    }

    CallableForm {
        Record = "callable-record",
        Atom = "callable-atom",
        Name = "callable-name",
        Type = "callable-type",
        Index = "callable-index",
    }

    NameForm {
        Nominal = "nominal",
        CompilerType = "compiler-type",
        DerivedApplication = "derived-application",
        PlacedField = "placed-field",
        PlacedOperation = "placed-operation",
        InvalidDerivedOrigin = "invalid-derived-origin",
    }

    OwnerForm {
        Package = "package-owner",
        ToolchainSource = "toolchain-source-owner",
        Toolchain = "toolchain-owner",
        Unresolved = "unresolved-owner",
    }

    ConstraintForm {
        ArithmeticDomain = "arithmetic-domain",
        DeclaredDomain = "declared-domain",
        CompilerDomain = "compiler-domain",
    }

    DomainFamily {
        Value = "value",
        OmegaLayout = "omega-layout",
    }

    ArrayLengthForm {
        Literal = "literal",
        ConstParameter = "const-parameter",
        ConstCall = "const-call",
        ConstExpression = "const-expression",
        InvalidExpression = "invalid-array-expression",
    }

    IndexForm {
        ConstName = "const-name",
        CanonicalConst = "canonical-const",
        IntegerConst = "integer-const",
        Integer = "integer",
        Boolean = "boolean",
        Float = "float",
        String = "string",
        UndeterminedNan = "undetermined-nan",
        BitwiseNot = "bitwise-not",
        LogicalNot = "logical-not",
        Dereference = "deref",
        Add = "add",
        And = "and",
        BitwiseAnd = "bitwise-and",
        BitwiseOr = "bitwise-or",
        BitwiseXor = "bitwise-xor",
        Divide = "divide",
        Equal = "equal",
        Greater = "greater",
        GreaterOrEqual = "greater-or-equal",
        Less = "less",
        LessOrEqual = "less-or-equal",
        Modulo = "modulo",
        Multiply = "multiply",
        NotEqual = "not-equal",
        Or = "or",
        ShiftLeft = "shift-left",
        ShiftRight = "shift-right",
        Subtract = "subtract",
        CaseMembership = "case_membership",
        Call = "call",
        RuntimeCall = "runtime-call",
        Cast = "cast",
        ArrayLiteral = "array-literal",
        Indexed = "indexed",
        Member = "member",
        Borrow = "borrow",
        MutableBorrow = "borrow-mut",
        WriteOnlyBorrow = "borrow-write",
        InclusiveRange = "range-inclusive",
        ExclusiveRange = "range-exclusive",
        StructLiteral = "struct-literal",
        TypeExpression = "type-expression",
        ZeroValue = "zero-value",
        Atomic = "atomic",
        Match = "match",
        SavedSubject = "saved-subject",
        /// `case-component(<index>)`: the case view of the same saved value.
        CaseComponent = "case-component",
        /// `static-application(<index>,<argument or lifetime(<text>)>*)`: a
        /// selected declaration with its static operands.
        StaticApplication = "static-application",
        MachineValue = "machine-value",
        UnsupportedConstSubstitution = "unsupported-const-substitution",
        UnboundMatchSubject = "unbound-match-subject",
    }

    RegionForm {
        Region = "region",
        Elided = "elided-region",
        Unresolved = "unresolved-region",
    }

    PatternForm {
        Wildcard = "wildcard",
        Destructure = "destructure",
        Components = "components",
        Guarded = "guarded",
    }

    FieldActionForm {
        Bind = "bind",
        BindCase = "bind-case",
        /// `equal(<index>)`
        Equal = "equal",
        Waive = "waive",
        WaiveCase = "waive-case",
    }

    Label {
        Name = "name",
        Path = "path",
        Atom = "atom",
        Type = "type",
        Encoding = "encoding",
        Family = "family",
        Domain = "domain",
        Grammar = "grammar",
        Schema = "schema",
        Target = "target",
        StaticArguments = "static-arguments",
        Operation = "operation",
        Symbol = "symbol",
        Lifetime = "lifetime",
        Ordering = "ordering",
        ResultCustody = "result-custody",
        Member = "member",
        Case = "case",
        Field = "field",
        Fields = "fields",
        Arm = "arm",
        Subjects = "subjects",
        NoGuard = "no-guard",
        Rest = "rest",
        ProofSelectors = "proof-selectors",
        ProofSelector = "proof-selector",
        Binding = "binding",
        Depth = "depth",
        Role = "role",
        Owner = "owner",
        Ordinal = "ordinal",
        Kind = "kind",
        Declaration = "declaration",
    }
}
