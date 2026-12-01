//! Structured refusal kinds attached to compiler diagnostics.
//!
//! Stages are migrated one refusal family at a time so negative tests can pin
//! the refusal kind and source span rather than matching prose wording.

/// Structured reason a compiler stage refused a program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum RefusalKind {
    Lex(LexRefusalKind),
    Parse(ParseRefusalKind),
    Resolution(ResolutionRefusalKind),
    Typing(TypingRefusalKind),
    Preparation(PreparationRefusalKind),
    Lowering(LoweringRefusalKind),
    Checking(CheckingRefusalKind),
    Publication(PublicationRefusalKind),
    Driver(DriverRefusalKind),
    Native(NativeRefusalKind),
    Build(BuildRefusalKind),
    Psi(PsiRefusalKind),
    Package(PackageRefusalKind),
    Cli(CliRefusalKind),
}

impl RefusalKind {
    /// Stable machine-readable identifier for this refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::Lex(kind) => kind.identity(),
            Self::Parse(kind) => kind.identity(),
            Self::Resolution(kind) => kind.identity(),
            Self::Typing(kind) => kind.identity(),
            Self::Preparation(kind) => kind.identity(),
            Self::Lowering(kind) => kind.identity(),
            Self::Checking(kind) => kind.identity(),
            Self::Publication(kind) => kind.identity(),
            Self::Driver(kind) => kind.identity(),
            Self::Native(kind) => kind.identity(),
            Self::Build(kind) => kind.identity(),
            Self::Psi(kind) => kind.identity(),
            Self::Package(kind) => kind.identity(),
            Self::Cli(kind) => kind.identity(),
        }
    }
}

impl From<LexRefusalKind> for RefusalKind {
    fn from(kind: LexRefusalKind) -> Self {
        Self::Lex(kind)
    }
}

impl From<ParseRefusalKind> for RefusalKind {
    fn from(kind: ParseRefusalKind) -> Self {
        Self::Parse(kind)
    }
}

impl From<ResolutionRefusalKind> for RefusalKind {
    fn from(kind: ResolutionRefusalKind) -> Self {
        Self::Resolution(kind)
    }
}

impl From<TypingRefusalKind> for RefusalKind {
    fn from(kind: TypingRefusalKind) -> Self {
        Self::Typing(kind)
    }
}

impl From<PreparationRefusalKind> for RefusalKind {
    fn from(kind: PreparationRefusalKind) -> Self {
        Self::Preparation(kind)
    }
}

impl From<LoweringRefusalKind> for RefusalKind {
    fn from(kind: LoweringRefusalKind) -> Self {
        Self::Lowering(kind)
    }
}

impl From<CheckingRefusalKind> for RefusalKind {
    fn from(kind: CheckingRefusalKind) -> Self {
        Self::Checking(kind)
    }
}

impl From<PublicationRefusalKind> for RefusalKind {
    fn from(kind: PublicationRefusalKind) -> Self {
        Self::Publication(kind)
    }
}

impl From<DriverRefusalKind> for RefusalKind {
    fn from(kind: DriverRefusalKind) -> Self {
        Self::Driver(kind)
    }
}

impl From<NativeRefusalKind> for RefusalKind {
    fn from(kind: NativeRefusalKind) -> Self {
        Self::Native(kind)
    }
}

impl From<BuildRefusalKind> for RefusalKind {
    fn from(kind: BuildRefusalKind) -> Self {
        Self::Build(kind)
    }
}

impl From<PsiRefusalKind> for RefusalKind {
    fn from(kind: PsiRefusalKind) -> Self {
        Self::Psi(kind)
    }
}

impl From<PackageRefusalKind> for RefusalKind {
    fn from(kind: PackageRefusalKind) -> Self {
        Self::Package(kind)
    }
}

impl From<CliRefusalKind> for RefusalKind {
    fn from(kind: CliRefusalKind) -> Self {
        Self::Cli(kind)
    }
}

/// The ways source text can fail lexical scanning in Stage 00 (`source-files-to-tokens`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum LexRefusalKind {
    /// A character, raw string prefix, raw newline in a string literal, or `\u` escape is outside the Omega lexical profile.
    OutsideLexicalProfile,
    /// A block comment reached end of input without matching `*/`.
    UnterminatedBlockComment,
    /// A quoted string literal reached end of input without a closing `"`.
    UnterminatedStringLiteral,
    /// A `\` escape in a string literal reached end of input.
    UnterminatedStringEscape,
    /// A `\x` hex escape in a string literal lacked two hex digits before end of input.
    UnterminatedHexEscape,
    /// A `\x` hex escape contained a non-hexadecimal character.
    InvalidHexEscapeDigit,
    /// A string literal contained an unrecognized `\` escape sequence.
    UnsupportedEscapeSequence,
}

impl LexRefusalKind {
    /// Stable machine-readable identifier for this lexical refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::OutsideLexicalProfile => "lex:outside_lexical_profile",
            Self::UnterminatedBlockComment => "lex:unterminated_block_comment",
            Self::UnterminatedStringLiteral => "lex:unterminated_string_literal",
            Self::UnterminatedStringEscape => "lex:unterminated_string_escape",
            Self::UnterminatedHexEscape => "lex:unterminated_hex_escape",
            Self::InvalidHexEscapeDigit => "lex:invalid_hex_escape_digit",
            Self::UnsupportedEscapeSequence => "lex:unsupported_escape_sequence",
        }
    }
}

/// The ways a token stream can fail to match the Omega grammar in Stage 01.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum ParseRefusalKind {
    /// A token appeared where the grammar does not allow it.
    UnexpectedToken,
    /// The source ended before the current construct completed.
    UnexpectedEnd,
    /// A retired surface syntax form was used where its replacement is required.
    RetiredSyntax,
    /// Two arms of a `match` or `transition` were written without `,` between them.
    MissingArmComma,
    /// An integer literal failed syntax or range validation.
    InvalidIntegerLiteral,
    /// A floating-point literal failed syntax validation.
    InvalidFloatLiteral,
    /// A string literal contained non-UTF-8 raw bytes where UTF-8 text is required.
    RawByteStringNotAllowed,
    /// An inclusive range (`..=`) lacked its end expression.
    InclusiveRangeMissingEnd,
    /// A declaration description (`Describe::<...>`) was called as an executable value.
    NonCallableDescription,
    /// An import declaration or file alias violated import syntax rules.
    InvalidImport,
    /// A constant declaration lacked both a type annotation and a typed initializer.
    UntypedAnonymousConstant,
    /// A named local declaration omitted its required `: Type` annotation.
    MissingLocalTypeAnnotation,
    /// A contract or declaration clause was duplicated or conflicted with another clause.
    InvalidClause,
    /// An inline assembly block violated assembly syntax rules.
    InvalidAssembly,
    /// A construct violated a structural grammar rule not covered by a narrower kind.
    InvalidSyntax,
}

impl ParseRefusalKind {
    /// Stable machine-readable identifier for this parse refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::UnexpectedToken => "parse:unexpected_token",
            Self::UnexpectedEnd => "parse:unexpected_end",
            Self::RetiredSyntax => "parse:retired_syntax",
            Self::MissingArmComma => "parse:missing_arm_comma",
            Self::InvalidIntegerLiteral => "parse:invalid_integer_literal",
            Self::InvalidFloatLiteral => "parse:invalid_float_literal",
            Self::RawByteStringNotAllowed => "parse:raw_byte_string_not_allowed",
            Self::InclusiveRangeMissingEnd => "parse:inclusive_range_missing_end",
            Self::NonCallableDescription => "parse:non_callable_description",
            Self::InvalidImport => "parse:invalid_import",
            Self::UntypedAnonymousConstant => "parse:untyped_anonymous_constant",
            Self::MissingLocalTypeAnnotation => "parse:missing_local_type_annotation",
            Self::InvalidClause => "parse:invalid_clause",
            Self::InvalidAssembly => "parse:invalid_assembly",
            Self::InvalidSyntax => "parse:invalid_syntax",
        }
    }
}

/// Structured name and symbol resolution refusals produced in Stage 02
/// (`syntax-trees-to-symbol-resolved-trees`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum ResolutionRefusalKind {
    /// A machine state declared two parameters with the same name.
    DuplicateParameter,
    /// A pattern binding conflicted with an existing visible parameter, local, or enclosing binding.
    BindingNameConflict,
    /// A package opening type binder conflicted with a type name already in scope.
    PackageOpeningNameConflict,
    /// Two members (case, nested data, or attached domain) shared one name in a data namespace.
    DuplicateMemberDeclaration,
    /// A type, trait, alias, or type binder reused the spelling of a builtin type.
    BuiltinTypeNameShadowing,
    /// A file import or directory namespace registration failed validation.
    InvalidImport,
    /// A public interface signature named a private declaration from the same package.
    PrivateDeclarationInPublicInterface,
    /// A membership target (`in Name`) matched both a domain and a case, or multiple cases.
    AmbiguousMembership,
    /// A static call qualifier (`Owner::member`) matched multiple eligible owners.
    AmbiguousStaticCallOwner,
    /// An assembly block used an instruction mnemonic not in the known-contract catalog.
    UnknownAssemblyMnemonic,
    /// An assembly instruction is deriver-only, unmodeled, disallowed in inline asm, or uses an unsupported register view.
    UnsupportedAssemblyInstruction,
    /// An assembly operand used bracketed `[...]` raw memory addressing instead of a typed Omega place.
    UnsupportedAssemblyAddressing,
    /// An assembly instruction had missing, extra, or invalid operands or incompatible target applicability.
    InvalidAssemblyOperand,
    /// An assembly `clobbers` clause did not exactly match the realized instruction clobbers.
    InvalidAssemblyClobber,
    /// An assembly block violated control-flow, label, adjacent transition, or fallthrough `ensures` rules.
    InvalidAssemblyControlFlow,
    /// A package opening marker (`some T`) occupied a non-`some` slot or exceeded declared slots.
    InvalidPackageOpening,
    /// A package type annotation supplied the wrong number of public arguments.
    PackageArgumentCountMismatch,
    /// A nested data path supplied the wrong number of type or lifetime arguments on a path member.
    NestedDataArgumentMismatch,
    /// A domain alias or field domain qualification did not name its carrier type binder.
    InvalidDomainCarrier,
    /// A user operator binding over primitive operands attempted to join a core-only primitive operator family.
    PrimitiveOperatorFamilyReserved,
    /// A direct operator token binding had no operand carrying its semantic or domain home.
    MissingOperatorDomainHome,
    /// A core `Content` projection did not name an owned domain or duplicated an exact qualification's projection.
    InvalidContentProjection,
    /// A machine declaration named a data declaration as its owner (`machine Data::operation`), which is retired under `no-data-code-attachment`.
    DataOwnedMachine,
    /// A compiler arithmetic domain policy was indexed or applied to a recast.
    InvalidArithmeticDomain,
    /// A trait `machine` requirement argument did not identify a callable declaration.
    NonCallableRequirementArgument,
    /// A machine with structural type equations was referenced outside a closed explicit call.
    UnsolvedStructuralEquationSelection,
    /// A structural `requires` equation conflicted with an explicit argument, kind, or value bound.
    StructuralEquationConflict,
    /// An anonymous const expression with an exact fractional intermediate attempted implicit integer landing.
    FractionalConstLanding,
    /// A closed conformance member was ambiguous across inherited traits, duplicated, or failed to match an overload.
    InvalidConformanceMember,
    /// A root-slot binding was malformed or appeared inside a block value.
    InvalidRootBinding,
    /// A computed measure lacked its single subject parameter or result type.
    InvalidComputedMeasure,
    /// A constant initializer, constructor, or receiving generic argument conflicted with its declared or receiving carrier.
    ConstantCarrierMismatch,
    /// A scalar, constrained, array, or nominal constant initializer failed evaluation or normalization.
    ConstantEvaluationInvalid,
    /// A constant declaration duplicated another constant or collided with a case or declaration in the same namespace.
    DuplicateConstantDeclaration,
    /// A constant reference selected a private declaration in another package.
    PrivateConstantAccess,
    /// A constant use, normalized argument, or receiving slot lost or drifted from its selected declaration or canonical value.
    ConstantCustodyInvalid,
    /// A nominal or scoped callable type or signature binder had invalid trait, lifetime, or member arguments.
    CallableTypeInvalid,
    /// A type path owner matched more than one visible declaration.
    AmbiguousTypePathOwner,
    /// A transparent type alias had an undeclared lifetime, missing body, arity mismatch, cycle, or unsupported operand.
    TypeAliasExpansionInvalid,
    /// A generic data or indexed domain const argument failed carrier, kind, range, or evaluation validation.
    InvalidConstGenericArgument,
    /// An indexed domain declaration had an invalid carrier, index parameter kind or order, arity, or duplicate family.
    InvalidIndexedDomainHeader,
    /// A width-indexed integer type application (`i<W>`, `u<W>`) had invalid width arguments.
    InvalidIntegerWidthApplication,
    /// An applied constructor or static type selection lacked a valid declared type path or had wrong static argument arity.
    InvalidConstructorApplication,
    /// A conformance supplied the wrong number of generic arguments for its target trait.
    ConformanceArgumentCountMismatch,
    /// A refinement postcondition lacked a complete base trait application or unique base requirement.
    InvalidRefinementPostcondition,
    /// A match row supplied a different number of patterns than subjects.
    MatchPatternArityMismatch,
    /// A float literal could not be parsed as a valid floating-point constant.
    InvalidFloatLiteral,
    /// A proposition declaration used a binder kind not permitted on propositions.
    InvalidPropositionBinder,
    /// A nested machine violated private-lexical rules or was called from outside its enclosing machine.
    InvalidNestedMachine,
    /// A bare bodyless or sealed compiler-catalog machine declaration failed catalog matching.
    InvalidCompilerMachineDeclaration,
    /// An outcome-specific `ensures` clause did not name a valid result sum or case on a top-level machine.
    InvalidOutcomeEnsures,
    /// A fixed array extent was not a nonnegative host-sized integer.
    InvalidArrayExtent,
    /// A machine `satisfies` target named an ordinary machine, a transparent refinement, or no exact requirement.
    InvalidSatisfactionTarget,
    /// A transparent refinement refined another refinement or appeared as a conformance target.
    InvalidTraitRefinement,
    /// A domain access policy appeared on a domain alias or resolved to zero or multiple implementations.
    InvalidDomainAccessPolicy,
    /// A domain establishment route was authored on an alias, failed resolution, or did not name the domain.
    InvalidDomainEstablishmentRoute,
    /// Two declarations bound the same fixed operator token for the same owner and operand shape.
    DuplicateOperatorBinding,
    /// A direct operator token binding named a semantic home owned by another package.
    ForeignOperatorBinding,
    /// A signature-free or applied requirement reference was invalid, overloaded, or unresolved.
    InvalidRequirementReference,
    /// A `reaches` clause named an unknown, unapplied, duplicate, or invalid boundary service.
    InvalidServiceReach,
    /// An internal symbol-resolution table, continuation, or lowering invariant failed.
    ResolutionStateDefect,
}

impl ResolutionRefusalKind {
    /// Stable machine-readable identifier for this resolution refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::DuplicateParameter => "resolution:duplicate_parameter",
            Self::BindingNameConflict => "resolution:binding_name_conflict",
            Self::PackageOpeningNameConflict => "resolution:package_opening_name_conflict",
            Self::DuplicateMemberDeclaration => "resolution:duplicate_member_declaration",
            Self::BuiltinTypeNameShadowing => "resolution:builtin_type_name_shadowing",
            Self::InvalidImport => "resolution:invalid_import",
            Self::PrivateDeclarationInPublicInterface => {
                "resolution:private_declaration_in_public_interface"
            }
            Self::AmbiguousMembership => "resolution:ambiguous_membership",
            Self::AmbiguousStaticCallOwner => "resolution:ambiguous_static_call_owner",
            Self::UnknownAssemblyMnemonic => "resolution:unknown_assembly_mnemonic",
            Self::UnsupportedAssemblyInstruction => "resolution:unsupported_assembly_instruction",
            Self::UnsupportedAssemblyAddressing => "resolution:unsupported_assembly_addressing",
            Self::InvalidAssemblyOperand => "resolution:invalid_assembly_operand",
            Self::InvalidAssemblyClobber => "resolution:invalid_assembly_clobber",
            Self::InvalidAssemblyControlFlow => "resolution:invalid_assembly_control_flow",
            Self::InvalidPackageOpening => "resolution:invalid_package_opening",
            Self::PackageArgumentCountMismatch => "resolution:package_argument_count_mismatch",
            Self::NestedDataArgumentMismatch => "resolution:nested_data_argument_mismatch",
            Self::InvalidDomainCarrier => "resolution:invalid_domain_carrier",
            Self::PrimitiveOperatorFamilyReserved => {
                "resolution:primitive_operator_family_reserved"
            }
            Self::MissingOperatorDomainHome => "resolution:missing_operator_domain_home",
            Self::InvalidContentProjection => "resolution:invalid_content_projection",
            Self::DataOwnedMachine => "resolution:data_owned_machine",
            Self::InvalidArithmeticDomain => "resolution:invalid_arithmetic_domain",
            Self::NonCallableRequirementArgument => "resolution:non_callable_requirement_argument",
            Self::UnsolvedStructuralEquationSelection => {
                "resolution:unsolved_structural_equation_selection"
            }
            Self::StructuralEquationConflict => "resolution:structural_equation_conflict",
            Self::FractionalConstLanding => "resolution:fractional_const_landing",
            Self::InvalidConformanceMember => "resolution:invalid_conformance_member",
            Self::InvalidRootBinding => "resolution:invalid_root_binding",
            Self::InvalidComputedMeasure => "resolution:invalid_computed_measure",
            Self::ConstantCarrierMismatch => "resolution:constant_carrier_mismatch",
            Self::ConstantEvaluationInvalid => "resolution:constant_evaluation_invalid",
            Self::DuplicateConstantDeclaration => "resolution:duplicate_constant_declaration",
            Self::PrivateConstantAccess => "resolution:private_constant_access",
            Self::ConstantCustodyInvalid => "resolution:constant_custody_invalid",
            Self::CallableTypeInvalid => "resolution:callable_type_invalid",
            Self::AmbiguousTypePathOwner => "resolution:ambiguous_type_path_owner",
            Self::TypeAliasExpansionInvalid => "resolution:type_alias_expansion_invalid",
            Self::InvalidConstGenericArgument => "resolution:invalid_const_generic_argument",
            Self::InvalidIndexedDomainHeader => "resolution:invalid_indexed_domain_header",
            Self::InvalidIntegerWidthApplication => "resolution:invalid_integer_width_application",
            Self::InvalidConstructorApplication => "resolution:invalid_constructor_application",
            Self::ConformanceArgumentCountMismatch => {
                "resolution:conformance_argument_count_mismatch"
            }
            Self::InvalidRefinementPostcondition => "resolution:invalid_refinement_postcondition",
            Self::MatchPatternArityMismatch => "resolution:match_pattern_arity_mismatch",
            Self::InvalidFloatLiteral => "resolution:invalid_float_literal",
            Self::InvalidPropositionBinder => "resolution:invalid_proposition_binder",
            Self::InvalidNestedMachine => "resolution:invalid_nested_machine",
            Self::InvalidCompilerMachineDeclaration => {
                "resolution:invalid_compiler_machine_declaration"
            }
            Self::InvalidOutcomeEnsures => "resolution:invalid_outcome_ensures",
            Self::InvalidArrayExtent => "resolution:invalid_array_extent",
            Self::InvalidSatisfactionTarget => "resolution:invalid_satisfaction_target",
            Self::InvalidTraitRefinement => "resolution:invalid_trait_refinement",
            Self::InvalidDomainAccessPolicy => "resolution:invalid_domain_access_policy",
            Self::InvalidDomainEstablishmentRoute => {
                "resolution:invalid_domain_establishment_route"
            }
            Self::DuplicateOperatorBinding => "resolution:duplicate_operator_binding",
            Self::ForeignOperatorBinding => "resolution:foreign_operator_binding",
            Self::InvalidRequirementReference => "resolution:invalid_requirement_reference",
            Self::InvalidServiceReach => "resolution:invalid_service_reach",
            Self::ResolutionStateDefect => "resolution:resolution_state_defect",
        }
    }
}

/// Structured typing refusals produced in Stage 03 (`symbol-resolved-trees-to-typed-trees`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum TypingRefusalKind {
    /// A named data pattern referenced a field that the record does not declare.
    PatternFieldNotFound,
    /// A named data pattern matched more than one declared field on the record.
    PatternFieldAmbiguous,
    /// A positional data pattern had too few or too many components for the record.
    PatternArityMismatch,
    /// A positional, rest, or record pattern was applied to a non-record, sum, or undeclared subject.
    PatternSubjectNotRecord,
    /// A `let` data pattern head did not name a declared record (e.g. a sum, case, or non-record type).
    PatternHeadNotRecord,
    /// A `let` data pattern named a different record than its subject holds.
    PatternRecordMismatch,
    /// A `match` or `transition` dispatch did not cover all possible values or cases of its subject.
    DispatchUncoveredSubject,
    /// A `match` or `transition` relied on arms the compiler cannot count without a `_` arm.
    DispatchUncountableArms,
    /// A `transition` pattern matrix exceeded the exhaustiveness proof size bound.
    DispatchMatrixTooLarge,
    /// An operator occurrence matched multiple declarations or static implementation binders.
    OperatorAmbiguous,
    /// A builtin operator received a domain-qualified operand with no declared overload.
    OperatorQualifiedBuiltinOperand,
    /// An operator occurrence lost or contradicted its authored declaration selection or context.
    OperatorSelectionConflict,
    /// An operator's static arguments or result type application failed during typing.
    OperatorApplicationInvalid,
    /// A trait relation family did not end in the foundation `Type` declaration with elided universe.
    InvalidRelationFamily,
    /// A transparent trait refinement clause named an invalid base, requirement, or widening axis.
    InvalidTraitRefinement,
    /// A machine type parameter contract was inferred, unresolved, or lost its authored path.
    InvalidMachineParameterContract,
    /// An installed static interrupt call lacked or violated its registrar/timer slot requirements.
    InvalidInstalledInterrupt,
    /// A const generic argument violated its declared carrier, static value requirement, or custody.
    InvalidConstArgument,
    /// A width-indexed integer type used a runtime value instead of a static width.
    NonStaticIntegerWidth,
    /// A package field had a witness-dependent inline layout, unsized element, or calling convention.
    PackageFieldLayoutDependent,
    /// A package field owned hidden state without declaring the package `[linear]`.
    PackageFieldRequiresLinearity,
    /// A package literal lacked its declaration, public arguments, valid field ownership, or substitution.
    PackageConstructionInvalid,
    /// A package literal did not determine one of its hidden `some` type witnesses.
    PackageWitnessUndetermined,
    /// A package literal selected an unsized witness type.
    PackageWitnessUnsized,
    /// Constructor or call operands inferred conflicting generic or witness arguments.
    ConflictingGenericArguments,
    /// Constructor or borrow type inference encountered a cyclic expression or invalid lifetime/callable contract.
    ConstructorInferenceInvalid,
    /// Complete argument types selected more than one declared machine overload.
    CallOverloadAmbiguous,
    /// Opening or projecting a package value encountered conflicting openings, invalid receiver/field, or a cycle.
    PackageOpeningInvalid,
    /// A package witness escaped through a return type, returned value, block result, local erasure, or external assignment.
    PackageWitnessEscape,
    /// A dependent package field update did not preserve the package's current witness.
    PackageDependentFieldMismatch,
    /// Replacing a whole package invalidated a live dependent projection.
    PackageOpeningInvalidated,
    /// An `==` or `!=` comparison received operands of different data types.
    EqualityOperandTypeMismatch,
    /// A compared data type or structural field lacked a visible `Equatable` implementation.
    EqualityNotImplemented,
    /// A compared data type had multiple visible `Equatable` implementations.
    EqualityAmbiguous,
    /// Synthesizing structural equality or its law failed (float field, recursion, erased fields, or lost metadata).
    EqualitySynthesisInvalid,
    /// Quotient equality required a named lifted operation with its checked equivalence decision law.
    QuotientEqualityRequiresLiftedLaw,
    /// A payload-carrying case name was used bare in equality instead of `in` or a constructed value.
    PayloadCaseUsedAsValue,
    /// A proposition application had no declaration, wrong binder/value arity, or invalid binder argument.
    PropositionApplicationInvalid,
    /// An atomic operation used an unrecognized or illegal memory ordering.
    AtomicOrderingInvalid,
    /// An atomic cell operation had invalid operands, arity, result usage, or conflicting selection.
    AtomicOperationInvalid,
    /// Typing could not establish a required declaration, type, or occurrence to complete a check.
    UnavailableJudgment,
    /// An unannotated constant had no determined initializer type or had a cyclic initializer dependency.
    ConstantTypeUndetermined,
    /// A constant initializer failed evaluation, lost its retained or materialized initializer, or failed type application.
    ConstantInitializerInvalid,
    /// A domain name matched more than one visible domain declaration.
    DomainAmbiguous,
    /// A domain family or alias received the wrong number of index arguments.
    DomainIndexArityMismatch,
    /// No visible domain accepted the carrier's qualifications, or the selected domain did not qualify the carrier.
    DomainCarrierIncompatible,
    /// A domain alias expanded cyclically.
    DomainAliasCycle,
    /// A domain alias had no constituents or lost a member's carrier, application, or declaration.
    DomainAliasInvalid,
    /// A domain membership contract or expression had conflicting carrier contexts, no carrier owner, or lost its declaration or fact custody.
    DomainMembershipInvalid,
    /// A conformance targeted a transparent trait refinement instead of a base trait.
    RefinementCannotBeImplemented,
    /// A conformance, machine `satisfies`, cleanup application, or supplied operand had an invalid, missing, or out-of-range lifetime.
    InvalidLifetimeArgument,
    /// A type alias's actual expansion disagreed with its asserted classification.
    TypeAliasExpansionMismatch,
    /// A type alias use had a stale or lost declaration head, wrong argument count or kind, or failed its parameter bounds.
    TypeAliasApplicationInvalid,
    /// A generic data application failed its type, lifetime, or conformance argument requirements.
    DataApplicationInvalid,
    /// A machine declaration lost its entry state, generic derivation, inherited parameter, `satisfies` custody, or invocation parameter limit.
    MachineDeclarationInvalid,
    /// A progress premise did not name an identity-preserving parameter or field path, or lost its matching parameter position.
    ProgressPremiseInvalid,
    /// A binding conflicted with an existing visible static value parameter.
    StaticValueNameConflict,
    /// An applied boundary service or refined service ceiling failed scope, lineage, or inherited-contract validation.
    BoundaryServiceInvalid,
    /// A fixed-array extent was non-constant, non-integer, negative or out of range, or lacked a resolved evaluated constant.
    InvalidFixedArrayExtent,
    /// A quoted byte literal could not initialize a fixed array because of element type, non-constant width, or length mismatch.
    InvalidByteArrayLiteral,
    /// A sort application (`Type`, `Prop`) received the wrong number of universe level arguments.
    InvalidSortUniverseArity,
    /// A value name spelled like a builtin width-indexed integer was used as a type.
    InvalidBuiltinTypeSpelling,
    /// A proof-output binding was not a direct call, lacked a name-path receiver, or lost its single call selection.
    ProofOutputBindingInvalid,
    /// A block value appeared outside a dispatch arm of an executable body or lost its lowered statements.
    BlockValuePositionInvalid,
    /// An assembly block exceeded u32 statement limits, jumped outside its graph, or lacked its enclosing statement window.
    AssemblyLoweringInvalid,
    /// Local type tracking referenced an unavailable, undeclared, or duplicate binder.
    LocalTypeBindingInvalid,
    /// A proof-only proposition or `F::ensures(...)` relation appeared in an executable position or lacked a valid callback binder.
    ProofOnlyInRuntimePosition,
    /// A Build selection, Product query, or test-group application had invalid operands, boundary requirement, unsafe atom, or protocol custody.
    BuildSelectionInvalid,
    /// Typing could not retain, verify, or finalize an authored declaration, call, member, type-reference, or static-argument selection.
    AuthoredSelectionCustodyInvalid,
    /// A source activation or authored-body completion diverged from its retained resolved or typed predecessor.
    SeededContinuationMismatch,
    /// A sealed borrowed `View` prototype or target lacked its unique live declaration or required shape.
    SealedViewPrototypeInvalid,
    /// A value, expression, or const argument fell outside supported product typing routes.
    NoProductRoute,
    /// An internal typing table, inventory, type-reference origin, or lowering invariant failed.
    TypingStateDefect,
    /// A suffixed integer literal fell outside its explicit carrier type's range.
    IntegerLiteralOutOfRange,
    /// A suffixed arithmetic policy operator appeared outside executable machine code, contracts, and mathematical definitions.
    PolicyOperatorPositionUnsupported,
    /// A quotient `zero_value`, `lift`, or `define` operation had invalid receiver, arity, role order, or theorem evidence.
    QuotientOperationInvalid,
    /// A `size_of`, `align_of`, `code_layout`, or `layout_plan_place_private` query had invalid operands or lost core declarations.
    LayoutQueryInvalid,
    /// A late-selected receiver method retained an undischarged structural type equation.
    LateSelectedMethodEquationUnsolved,
    /// A collection projection named a member the collection does not declare.
    CollectionMemberNotFound,
    /// A runtime callable type, named machine value, boundary-slot view, or indirect callee violated callable rules.
    RuntimeCallableInvalid,
    /// Two declarations bound the same fixed operator token for the same owner and operand shape.
    DuplicateOperatorBinding,
    /// Two callable declarations shared the same path, parameter signature, and normalized result-domain set.
    DuplicateCallableOverload,
    /// An indexed domain argument had an ineligible binder, invalid substitution, non-const expression, or mismatched declaration value.
    DomainIndexArgumentInvalid,
    /// An indexed domain const argument had a different canonical type than its declared parameter.
    DomainIndexTypeMismatch,
    /// An indexed domain const argument did not resolve to any declaration.
    DomainIndexUnresolved,
    /// A sealed compiler primitive lacked exact declaration custody or drifted from its required signature or contract.
    SealedCompilerPrimitiveInvalid,
    /// A compiler-owned native binding locator vocabulary, carrier shape, or byte-width application failed validation.
    NativeLocatorInvalid,
    /// A prepared service catalog or provider inventory was queried against another source snapshot or dependency scope.
    ServiceCatalogOwnerMismatch,
    /// A prepared service catalog had duplicate, conflicting, missing, or unowned service schemas or unpublished trust declarations.
    ServiceCatalogInvalid,
    /// An admitted declaration lacked an exact normalized declaration identity.
    ServiceDeclarationIdentityInvalid,
    /// Projecting a boundary service contract or checking its ordered source correspondence failed.
    ServiceProjectionInvalid,
    /// A boundary trait's `Calling<Policy>` relationship, policy arguments, or applied signatures failed validation.
    BoundaryCallingPolicyInvalid,
    /// A sealed placement lifecycle, placed accessor primitive, scalar accessor declaration, or access-field projection failed validation.
    AccessViewInvalid,
}

impl TypingRefusalKind {
    /// Stable machine-readable identifier for this typing refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::PatternFieldNotFound => "typing:pattern_field_not_found",
            Self::PatternFieldAmbiguous => "typing:pattern_field_ambiguous",
            Self::PatternArityMismatch => "typing:pattern_arity_mismatch",
            Self::PatternSubjectNotRecord => "typing:pattern_subject_not_record",
            Self::PatternHeadNotRecord => "typing:pattern_head_not_record",
            Self::PatternRecordMismatch => "typing:pattern_record_mismatch",
            Self::DispatchUncoveredSubject => "typing:dispatch_uncovered_subject",
            Self::DispatchUncountableArms => "typing:dispatch_uncountable_arms",
            Self::DispatchMatrixTooLarge => "typing:dispatch_matrix_too_large",
            Self::OperatorAmbiguous => "typing:operator_ambiguous",
            Self::OperatorQualifiedBuiltinOperand => "typing:operator_qualified_builtin_operand",
            Self::OperatorSelectionConflict => "typing:operator_selection_conflict",
            Self::OperatorApplicationInvalid => "typing:operator_application_invalid",
            Self::InvalidRelationFamily => "typing:invalid_relation_family",
            Self::InvalidTraitRefinement => "typing:invalid_trait_refinement",
            Self::InvalidMachineParameterContract => "typing:invalid_machine_parameter_contract",
            Self::InvalidInstalledInterrupt => "typing:invalid_installed_interrupt",
            Self::InvalidConstArgument => "typing:invalid_const_argument",
            Self::NonStaticIntegerWidth => "typing:non_static_integer_width",
            Self::PackageFieldLayoutDependent => "typing:package_field_layout_dependent",
            Self::PackageFieldRequiresLinearity => "typing:package_field_requires_linearity",
            Self::PackageConstructionInvalid => "typing:package_construction_invalid",
            Self::PackageWitnessUndetermined => "typing:package_witness_undetermined",
            Self::PackageWitnessUnsized => "typing:package_witness_unsized",
            Self::ConflictingGenericArguments => "typing:conflicting_generic_arguments",
            Self::ConstructorInferenceInvalid => "typing:constructor_inference_invalid",
            Self::CallOverloadAmbiguous => "typing:call_overload_ambiguous",
            Self::PackageOpeningInvalid => "typing:package_opening_invalid",
            Self::PackageWitnessEscape => "typing:package_witness_escape",
            Self::PackageDependentFieldMismatch => "typing:package_dependent_field_mismatch",
            Self::PackageOpeningInvalidated => "typing:package_opening_invalidated",
            Self::EqualityOperandTypeMismatch => "typing:equality_operand_type_mismatch",
            Self::EqualityNotImplemented => "typing:equality_not_implemented",
            Self::EqualityAmbiguous => "typing:equality_ambiguous",
            Self::EqualitySynthesisInvalid => "typing:equality_synthesis_invalid",
            Self::QuotientEqualityRequiresLiftedLaw => {
                "typing:quotient_equality_requires_lifted_law"
            }
            Self::PayloadCaseUsedAsValue => "typing:payload_case_used_as_value",
            Self::PropositionApplicationInvalid => "typing:proposition_application_invalid",
            Self::AtomicOrderingInvalid => "typing:atomic_ordering_invalid",
            Self::AtomicOperationInvalid => "typing:atomic_operation_invalid",
            Self::UnavailableJudgment => "typing:unavailable_judgment",
            Self::ConstantTypeUndetermined => "typing:constant_type_undetermined",
            Self::ConstantInitializerInvalid => "typing:constant_initializer_invalid",
            Self::DomainAmbiguous => "typing:domain_ambiguous",
            Self::DomainIndexArityMismatch => "typing:domain_index_arity_mismatch",
            Self::DomainCarrierIncompatible => "typing:domain_carrier_incompatible",
            Self::DomainAliasCycle => "typing:domain_alias_cycle",
            Self::DomainAliasInvalid => "typing:domain_alias_invalid",
            Self::DomainMembershipInvalid => "typing:domain_membership_invalid",
            Self::RefinementCannotBeImplemented => "typing:refinement_cannot_be_implemented",
            Self::InvalidLifetimeArgument => "typing:invalid_lifetime_argument",
            Self::TypeAliasExpansionMismatch => "typing:type_alias_expansion_mismatch",
            Self::TypeAliasApplicationInvalid => "typing:type_alias_application_invalid",
            Self::DataApplicationInvalid => "typing:data_application_invalid",
            Self::MachineDeclarationInvalid => "typing:machine_declaration_invalid",
            Self::ProgressPremiseInvalid => "typing:progress_premise_invalid",
            Self::StaticValueNameConflict => "typing:static_value_name_conflict",
            Self::BoundaryServiceInvalid => "typing:boundary_service_invalid",
            Self::InvalidFixedArrayExtent => "typing:invalid_fixed_array_extent",
            Self::InvalidByteArrayLiteral => "typing:invalid_byte_array_literal",
            Self::InvalidSortUniverseArity => "typing:invalid_sort_universe_arity",
            Self::InvalidBuiltinTypeSpelling => "typing:invalid_builtin_type_spelling",
            Self::ProofOutputBindingInvalid => "typing:proof_output_binding_invalid",
            Self::BlockValuePositionInvalid => "typing:block_value_position_invalid",
            Self::AssemblyLoweringInvalid => "typing:assembly_lowering_invalid",
            Self::LocalTypeBindingInvalid => "typing:local_type_binding_invalid",
            Self::ProofOnlyInRuntimePosition => "typing:proof_only_in_runtime_position",
            Self::BuildSelectionInvalid => "typing:build_selection_invalid",
            Self::AuthoredSelectionCustodyInvalid => "typing:authored_selection_custody_invalid",
            Self::SeededContinuationMismatch => "typing:seeded_continuation_mismatch",
            Self::SealedViewPrototypeInvalid => "typing:sealed_view_prototype_invalid",
            Self::NoProductRoute => "typing:no_product_route",
            Self::TypingStateDefect => "typing:typing_state_defect",
            Self::IntegerLiteralOutOfRange => "typing:integer_literal_out_of_range",
            Self::PolicyOperatorPositionUnsupported => {
                "typing:policy_operator_position_unsupported"
            }
            Self::QuotientOperationInvalid => "typing:quotient_operation_invalid",
            Self::LayoutQueryInvalid => "typing:layout_query_invalid",
            Self::LateSelectedMethodEquationUnsolved => {
                "typing:late_selected_method_equation_unsolved"
            }
            Self::CollectionMemberNotFound => "typing:collection_member_not_found",
            Self::RuntimeCallableInvalid => "typing:runtime_callable_invalid",
            Self::DuplicateOperatorBinding => "typing:duplicate_operator_binding",
            Self::DuplicateCallableOverload => "typing:duplicate_callable_overload",
            Self::DomainIndexArgumentInvalid => "typing:domain_index_argument_invalid",
            Self::DomainIndexTypeMismatch => "typing:domain_index_type_mismatch",
            Self::DomainIndexUnresolved => "typing:domain_index_unresolved",
            Self::SealedCompilerPrimitiveInvalid => "typing:sealed_compiler_primitive_invalid",
            Self::NativeLocatorInvalid => "typing:native_locator_invalid",
            Self::ServiceCatalogOwnerMismatch => "typing:service_catalog_owner_mismatch",
            Self::ServiceCatalogInvalid => "typing:service_catalog_invalid",
            Self::ServiceDeclarationIdentityInvalid => {
                "typing:service_declaration_identity_invalid"
            }
            Self::ServiceProjectionInvalid => "typing:service_projection_invalid",
            Self::BoundaryCallingPolicyInvalid => "typing:boundary_calling_policy_invalid",
            Self::AccessViewInvalid => "typing:access_view_invalid",
        }
    }
}

/// Structured preparation refusals produced in Stage 04 (`typed-trees-to-prepared-typed-trees`)
/// and `prepared-source` input validation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum PreparationRefusalKind {
    /// Settling a closed builtin integer-family application (`i<W>`, `u<W>`) failed.
    IntegerFamilyPreparationFailed,
    /// Applying evaluated static-argument callable signatures failed.
    AppliedCallableSignatureFailed,
    /// Binding value reads inside a copied trait default failed.
    DefaultArgumentBindingFailed,
    /// Closing a concrete conformance requirement header failed.
    ConformanceHeaderPreparationFailed,
    /// Preparing substituted data-application views failed.
    DataApplicationPreparationFailed,
    /// Settling applied service lineage failed.
    ServiceLineageSettlementFailed,
    /// Preparing a Build-selected provider failed.
    SelectedProviderPreparationFailed,
    /// Preparing a Build-selected entry application failed.
    SelectedEntryPreparationFailed,
    /// A static application, reflected field, or proposition closing request was rejected.
    StaticApplicationRejected,
    /// A static application hit an internal preparation defect.
    StaticApplicationDefect,
    /// A selected boundary or conformance method declared a different static parameter count than its requirement.
    SelectedMethodParameterCountMismatch,
    /// Specializing a selected boundary or conformance method failed.
    SelectedMethodSpecializationFailed,
    /// A selected boundary or conformance method still had an open argument in a closed requirement.
    SelectedMethodOpenArgument,
    /// Prepared value inputs belonged to a different source program identity.
    ForeignPreparedValueInputs,
    /// A prepared static argument lost its declaration, expression, carrier, or deferred evaluation context.
    InvalidPreparedStaticArgument,
    /// Source preparation lost a demanded constant declaration.
    MissingDemandedConstant,
}

impl PreparationRefusalKind {
    /// Stable machine-readable identifier for this preparation refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::IntegerFamilyPreparationFailed => "preparation:integer_family_preparation_failed",
            Self::AppliedCallableSignatureFailed => "preparation:applied_callable_signature_failed",
            Self::DefaultArgumentBindingFailed => "preparation:default_argument_binding_failed",
            Self::ConformanceHeaderPreparationFailed => {
                "preparation:conformance_header_preparation_failed"
            }
            Self::DataApplicationPreparationFailed => {
                "preparation:data_application_preparation_failed"
            }
            Self::ServiceLineageSettlementFailed => "preparation:service_lineage_settlement_failed",
            Self::SelectedProviderPreparationFailed => {
                "preparation:selected_provider_preparation_failed"
            }
            Self::SelectedEntryPreparationFailed => "preparation:selected_entry_preparation_failed",
            Self::StaticApplicationRejected => "preparation:static_application_rejected",
            Self::StaticApplicationDefect => "preparation:static_application_defect",
            Self::SelectedMethodParameterCountMismatch => {
                "preparation:selected_method_parameter_count_mismatch"
            }
            Self::SelectedMethodSpecializationFailed => {
                "preparation:selected_method_specialization_failed"
            }
            Self::SelectedMethodOpenArgument => "preparation:selected_method_open_argument",
            Self::ForeignPreparedValueInputs => "preparation:foreign_prepared_value_inputs",
            Self::InvalidPreparedStaticArgument => "preparation:invalid_prepared_static_argument",
            Self::MissingDemandedConstant => "preparation:missing_demanded_constant",
        }
    }
}

/// Structured lowering refusals produced directly as diagnostics in Stage 05
/// (`prepared-typed-trees-to-lowered-program`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum LoweringRefusalKind {
    /// Computing entry installation service reach from the lowered module failed.
    InstallationReachAnalysisFailed,
    /// A primitive or access-lifecycle publisher lost its exact catalog declaration, hosted operation, or custody.
    BoundaryIntrinsicCatalogMismatch,
    /// A boundary or primitive declaration lacked its exact owning trait/requirement, machine/operator declaration, entry state, or callable identity.
    InvalidBoundaryOwner,
    /// A boundary declaration lacked its complete applied static telescope.
    IncompleteBoundaryTelescope,
    /// A boundary or primitive declaration lacked a published crash ceiling.
    MissingBoundaryCrashCeiling,
    /// A boundary or primitive declaration lacked an exact source, nominal, semantic, or signature-type identity.
    MissingBoundarySourceIdentity,
    /// A hosted primitive had a missing, duplicate, undeclared, or mismatched satisfied service requirement.
    InvalidPrimitiveServiceRequirement,
    /// Publishing a boundary trait requirement or contract commitment failed.
    BoundaryContractPublicationFailed,
}

impl LoweringRefusalKind {
    /// Stable machine-readable identifier for this lowering refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::InstallationReachAnalysisFailed => "lowering:installation_reach_analysis_failed",
            Self::BoundaryIntrinsicCatalogMismatch => {
                "lowering:boundary_intrinsic_catalog_mismatch"
            }
            Self::InvalidBoundaryOwner => "lowering:invalid_boundary_owner",
            Self::IncompleteBoundaryTelescope => "lowering:incomplete_boundary_telescope",
            Self::MissingBoundaryCrashCeiling => "lowering:missing_boundary_crash_ceiling",
            Self::MissingBoundarySourceIdentity => "lowering:missing_boundary_source_identity",
            Self::InvalidPrimitiveServiceRequirement => {
                "lowering:invalid_primitive_service_requirement"
            }
            Self::BoundaryContractPublicationFailed => {
                "lowering:boundary_contract_publication_failed"
            }
        }
    }
}

/// Structured checking refusals produced in Stage 06 (`lowered-program-to-checked-program`)
/// and callable-formation diagnostics in `terminal-check-tables`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum CheckingRefusalKind {
    /// A bound callable implementation had no executable entry state.
    CallableFormationNoEntry,
    /// A bound callable implementation did not match its requirement's calling shape.
    CallableFormationShapeMismatch,
    /// A bound callable implementation lacked supplied evidence for a requirement contract.
    CallableFormationUnsuppliedEvidence,
    /// A retained domain membership obligation was not proved.
    UnprovedDomainMembership,
    /// A positive integer width obligation was not proved.
    UnprovedIntegerWidthPositive,
    /// An operation safety obligation was not proved.
    UnprovedOperationSafety,
    /// A supplied theorem premise obligation was not proved.
    UnprovedTheoremRequirement,
    /// A callee `requires` obligation was not proved at a call site.
    UnprovedCallRequirement,
    /// A machine `ensures` guarantee obligation was not proved.
    UnprovedGuarantee,
    /// A data type default-domain `requires` obligation was not proved.
    UnprovedDataDomain,
    /// A block arrival invariant obligation was not proved.
    UnprovedArrivalInvariant,
    /// A crash coverage obligation was not proved.
    UnprovedCrashCoverage,
    /// A termination well-foundedness or rank-comparison obligation was not proved.
    UnprovedTermination,
    /// A conserved ownership, loan, restoration-window, domain-debt, or establishment-debt obligation was not proved.
    UnprovedConservedObligation,
    /// A same-family record index compatibility obligation was not proved.
    UnprovedRecordIndexCompatibility,
    /// A value was consumed while an enclosing default-domain invariant window remained unclosed.
    UnclosedInvariantWindow,
    /// Companion diagnostic naming the write that opened an unclosed invariant window.
    InvariantWindowOpening,
    /// Storage was used before every path established its gated domain or active case payload.
    UnestablishedStorage,
    /// A language rule checked on the lowered form was violated.
    RuleViolation,
    /// A call exceeded the enclosing machine's published service reach ceiling.
    ExceededServiceReach,
    /// A call exceeded the enclosing machine's published synchronous invocation ceiling.
    ExceededSynchronousInvocation,
    /// A call exceeded the enclosing machine's suspension ceiling.
    ExceededSuspensionCeiling,
    /// A call exceeded the enclosing machine's blocking ceiling.
    ExceededBlockingCeiling,
    /// A call exceeded the enclosing machine's termination ceiling.
    ExceededTerminationCeiling,
    /// A borrow or storage use conflicted with another live loan.
    ConflictingLoan,
    /// A mathematical law in a signature was not proved.
    UnprovedLaw,
    /// Proof search for a mathematical law exhausted its budget without a verdict.
    IncompleteLawProof,
    /// The lowered-form checker encountered a construct it does not support yet.
    UnsupportedConstruct,
    /// Proof search stopped at a coverage or step-budget limit without a verdict.
    IncompleteProof,
    /// An elaboration-level obligation was not proved.
    UnprovedElaborationObligation,
    /// The lowered-form checker hit an internal consistency defect and refused conservatively.
    CheckerDefect,
    /// Computing identity or execution records for Psi optimization publication failed.
    OptimizationPublicationFailed,
    /// A requested source Psi optimization pass has no implemented pass.
    UnsupportedOptimizationPass,
}

impl CheckingRefusalKind {
    /// Stable machine-readable identifier for this checking refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::CallableFormationNoEntry => "checking:callable_formation_no_entry",
            Self::CallableFormationShapeMismatch => "checking:callable_formation_shape_mismatch",
            Self::CallableFormationUnsuppliedEvidence => {
                "checking:callable_formation_unsupplied_evidence"
            }
            Self::UnprovedDomainMembership => "checking:unproved_domain_membership",
            Self::UnprovedIntegerWidthPositive => "checking:unproved_integer_width_positive",
            Self::UnprovedOperationSafety => "checking:unproved_operation_safety",
            Self::UnprovedTheoremRequirement => "checking:unproved_theorem_requirement",
            Self::UnprovedCallRequirement => "checking:unproved_call_requirement",
            Self::UnprovedGuarantee => "checking:unproved_guarantee",
            Self::UnprovedDataDomain => "checking:unproved_data_domain",
            Self::UnprovedArrivalInvariant => "checking:unproved_arrival_invariant",
            Self::UnprovedCrashCoverage => "checking:unproved_crash_coverage",
            Self::UnprovedTermination => "checking:unproved_termination",
            Self::UnprovedConservedObligation => "checking:unproved_conserved_obligation",
            Self::UnprovedRecordIndexCompatibility => {
                "checking:unproved_record_index_compatibility"
            }
            Self::UnclosedInvariantWindow => "checking:unclosed_invariant_window",
            Self::InvariantWindowOpening => "checking:invariant_window_opening",
            Self::UnestablishedStorage => "checking:unestablished_storage",
            Self::RuleViolation => "checking:rule_violation",
            Self::ExceededServiceReach => "checking:exceeded_service_reach",
            Self::ExceededSynchronousInvocation => "checking:exceeded_synchronous_invocation",
            Self::ExceededSuspensionCeiling => "checking:exceeded_suspension_ceiling",
            Self::ExceededBlockingCeiling => "checking:exceeded_blocking_ceiling",
            Self::ExceededTerminationCeiling => "checking:exceeded_termination_ceiling",
            Self::ConflictingLoan => "checking:conflicting_loan",
            Self::UnprovedLaw => "checking:unproved_law",
            Self::IncompleteLawProof => "checking:incomplete_law_proof",
            Self::UnsupportedConstruct => "checking:unsupported_construct",
            Self::IncompleteProof => "checking:incomplete_proof",
            Self::UnprovedElaborationObligation => "checking:unproved_elaboration_obligation",
            Self::CheckerDefect => "checking:checker_defect",
            Self::OptimizationPublicationFailed => "checking:optimization_publication_failed",
            Self::UnsupportedOptimizationPass => "checking:unsupported_optimization_pass",
        }
    }
}

/// Structured publication refusals produced in Stage 07 (`checked-program-to-psi`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum PublicationRefusalKind {
    /// Publishing or validating a Build companion descriptor or operand failed.
    BuildCompanionRefused,
    /// A native binding locator had an invalid declaration, carrier, or storage shape.
    InvalidNativeLocator,
    /// Publishing an accepted Terminal program, correspondence, or service identity table failed.
    AcceptedPublicationFailed,
    /// Resolving or publishing a Build provider backing declaration failed.
    BuildProviderPublicationFailed,
    /// Determining the executable boundary supply for a checked module failed.
    BoundarySupplyDeterminationFailed,
    /// Closed provider demand belonged to another source judgment or deployment target.
    ForeignProviderDemand,
    /// A selected deployment target or unscoped invocation lacked its executable entry machine.
    MissingTargetEntry,
    /// A boundary requirement was reached without an explicit deployment target.
    BoundaryRequiresExplicitTarget,
    /// Package review could not retain numeric requirements or native binding applications.
    PackageReviewRefused,
    /// Target provider validation refused an unplanned demand, boundary, or numeric primitive.
    TargetProviderValidationFailed,
    /// A canonical float operation had no realization on the selected target.
    UnsupportedTargetNumericOperation,
    /// Source publication or roster preparation was queried out of lifecycle order or without an accepted roster.
    PublicationLifecycleViolation,
    /// Producing or admitting the portable Psi artifact failed.
    PortableArtifactPublicationFailed,
    /// Terminal publication requested different Psi optimizations than the Product's fixed selection.
    OptimizationSelectionMismatch,
    /// Declaration-selection admission failed during source publication.
    DeclarationSelectionAdmissionFailed,
    /// A selected declaration lacked retained source or package provenance.
    DeclarationSelectionMissingProvenance,
    /// A selected local binding was referenced outside its actual lexical context.
    DeclarationSelectionOutsideLexicalContext,
    /// A declared invocation differed from its exact source selection.
    DeclarationSelectionTargetMismatch,
    /// A requirement call lost its exact caller, public header, and body association.
    RequirementCallAssociationLost,
    /// A requirement call changed its retained record parameter or schema.
    RequirementCallRecordSchemaChanged,
    /// A requirement call changed its retained implementation operand, supplier, or parameter selection.
    RequirementCallOperandChanged,
    /// A locked root Build attempted to grant a dependency's claims through its own source.
    LockedRootGrantInvalid,
    /// A published target program lacked a unique checked service, method, or nominal declaration identity.
    RuntimePermissionDeclarationInvalid,
}

impl PublicationRefusalKind {
    /// Stable machine-readable identifier for this publication refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::BuildCompanionRefused => "publication:build_companion_refused",
            Self::InvalidNativeLocator => "publication:invalid_native_locator",
            Self::AcceptedPublicationFailed => "publication:accepted_publication_failed",
            Self::BuildProviderPublicationFailed => "publication:build_provider_publication_failed",
            Self::BoundarySupplyDeterminationFailed => {
                "publication:boundary_supply_determination_failed"
            }
            Self::ForeignProviderDemand => "publication:foreign_provider_demand",
            Self::MissingTargetEntry => "publication:missing_target_entry",
            Self::BoundaryRequiresExplicitTarget => "publication:boundary_requires_explicit_target",
            Self::PackageReviewRefused => "publication:package_review_refused",
            Self::TargetProviderValidationFailed => "publication:target_provider_validation_failed",
            Self::UnsupportedTargetNumericOperation => {
                "publication:unsupported_target_numeric_operation"
            }
            Self::PublicationLifecycleViolation => "publication:publication_lifecycle_violation",
            Self::PortableArtifactPublicationFailed => {
                "publication:portable_artifact_publication_failed"
            }
            Self::OptimizationSelectionMismatch => "publication:optimization_selection_mismatch",
            Self::DeclarationSelectionAdmissionFailed => {
                "publication:declaration_selection_admission_failed"
            }
            Self::DeclarationSelectionMissingProvenance => {
                "publication:declaration_selection_missing_provenance"
            }
            Self::DeclarationSelectionOutsideLexicalContext => {
                "publication:declaration_selection_outside_lexical_context"
            }
            Self::DeclarationSelectionTargetMismatch => {
                "publication:declaration_selection_target_mismatch"
            }
            Self::RequirementCallAssociationLost => "publication:requirement_call_association_lost",
            Self::RequirementCallRecordSchemaChanged => {
                "publication:requirement_call_record_schema_changed"
            }
            Self::RequirementCallOperandChanged => "publication:requirement_call_operand_changed",
            Self::LockedRootGrantInvalid => "publication:locked_root_grant_invalid",
            Self::RuntimePermissionDeclarationInvalid => {
                "publication:runtime_permission_declaration_invalid"
            }
        }
    }
}

/// Structured source-driver refusals produced by `source-to-psi` orchestration,
/// Build policy admission, provider settlement, native binding custody, and registered tests.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum DriverRefusalKind {
    /// A compilation stage was invoked without a root source file.
    MissingRootSource,
    /// A stage's primary or root source was outside its selected source map.
    UnselectedStageRoot,
    /// Source-batch parsing overflowed the 32-bit syntax page directory.
    SourcePageOverflow,
    /// A parsed or reused syntax unit lost or disagreed with its selected source occurrence.
    ParsedSourceMismatch,
    /// A Build file import had no admitted logical file or supplied source.
    MissingBuildImport,
    /// Retained frontend state had a poisoned owner, deferred body, or unjoinable selection ledger.
    RetainedSourceStateInvalid,
    /// Source-completion accounting charges or constant materialization receipts failed validation.
    AccountingValidationFailed,
    /// Observing declaration-usage advisories for Build or Product failed.
    DeclarationUsageObservationFailed,
    /// Package review, Build provider production, or dependency handoff lacked a named package subject.
    MissingNamedPackage,
    /// Requested deployment or test target was not among the compilation's selected calling targets.
    UnselectedDeploymentTarget,
    /// A target profile name or root-slot owner did not match any known canonical target profile.
    UnknownTargetProfile,
    /// A Build entry activation failed to rejoin or lacked an admitted source occurrence.
    BuildActivationInvalid,
    /// An inspected machine path matched zero or multiple declarations or failed subject containment.
    InspectionTargetInvalid,
    /// A root binding slot was malformed, unsupported, missing, duplicated for a target, or mismatched.
    RootBindingSlotInvalid,
    /// The same root entry slot was bound more than once.
    RootBindingDuplicateSlot,
    /// A root entry binding named an unknown, invisible, or unjoinable machine.
    RootBindingTargetNotFound,
    /// A root entry binding matched multiple visible machines within its package.
    RootBindingTargetAmbiguous,
    /// A root entry binding's Build source was absent from the selected source context.
    RootBindingSourceUnselected,
    /// A target's physical entry contract, boundary schema, or arrival shape failed validation.
    EntryContractInvalid,
    /// A declared or executed Build request lost or did not match its authored source occurrence.
    BuildRequestOccurrenceMissing,
    /// An executed Build request had no authoritative completed Build activation.
    BuildRequestActivationMissing,
    /// A Build request had a missing, non-Build, unresolvable, or ambiguous lexical author.
    BuildRequestAuthorInvalid,
    /// A Build request had an invalid shape, operand, evaluated argument, composition mode, or configuration.
    BuildRequestOperandInvalid,
    /// Build selected more than one opaque representation for the same boundary-opaque datum.
    DuplicateOpaqueRepresentation,
    /// Build requested a Product declaration operation without a supported product route.
    UnsupportedBuildOperation,
    /// A native binding request, locator, application, signature, or completed evaluation failed validation.
    NativeBindingInvalid,
    /// Two native bindings from the same supplier bound conflicting locators for the same requirement and target.
    NativeBindingConflict,
    /// A captured native requirement changed its dependency scope or was not visible under its package and temporal scope.
    CapturedNativeScopeInvalid,
    /// A captured native requirement lost its signature custody or changed its retained requirement identity.
    CapturedNativeIdentityMismatch,
    /// A retained declaration, source inventory, or captured application source was absent or changed.
    RetainedDeclarationMissing,
    /// A retained application, provider constant, operator family, or declaration role changed from capture.
    RetainedApplicationMismatch,
    /// A provider selection named a data type or boundary-slot view instead of a named implementation record.
    ProviderNotNamedImplementation,
    /// A provider selection did not satisfy the selected slot application or omitted required static arguments.
    ProviderApplicationMismatch,
    /// Multiple competing providers were declared for the same slot and target at equal precedence.
    ConflictingProviders,
    /// A selected or exported provider did not cover every required operation or operator overload.
    ProviderCoverageIncomplete,
    /// An authored `provider_defaults` machine or deferred default layout selection failed validation.
    ProviderDefaultInvalid,
    /// A provider selection, export, operator family, or settlement roster failed validation.
    ProviderSelectionInvalid,
    /// A registered test or test adapter failed selection, rejoin, parameter, or control-flow validation.
    RegisteredTestInvalid,
    /// A test adapter did not invoke or could return without invoking the selected test machine.
    TestAdapterInvocationUnproved,
    /// Preparing, checking, or running a compile-time source invocation failed.
    CompileTimeInvocationFailed,
    /// Demanded compile-time values formed a dependency cycle with no first step.
    CompileTimeEvaluationCycle,
    /// Evaluating a compile-time const generic argument or computed array extent failed.
    ConstArgumentEvaluationFailed,
    /// A constant computation's checked boundary provider selection was missing, conflicting, or non-checked.
    ConstantProviderInvalid,
    /// Preparing or recording a domain access policy evaluation failed.
    DomainAccessPlanInvalid,
    /// A fixed-layout target scope contained pre-existing plans, conflicting target facts, or invalid demand roots.
    FixedLayoutScopeInvalid,
    /// Evaluating a fixed-layout policy invocation failed or lost its semantic type.
    FixedLayoutEvaluationFailed,
    /// A deferred source evaluation request or unevaluated constant use had no supported product route.
    DeferredEvaluationUnsupported,
    /// A retained typed-source continuation was used before rejoining the current source authority.
    SourceAuthorityNotRejoined,
    /// Top-level compiler request orchestration or outcome handling failed.
    CompilerOrchestrationFailed,
    /// Runtime consent validation or authorization failed.
    RuntimeConsentInvalid,
}

impl DriverRefusalKind {
    /// Stable machine-readable identifier for this driver refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::MissingRootSource => "driver:missing_root_source",
            Self::UnselectedStageRoot => "driver:unselected_stage_root",
            Self::SourcePageOverflow => "driver:source_page_overflow",
            Self::ParsedSourceMismatch => "driver:parsed_source_mismatch",
            Self::MissingBuildImport => "driver:missing_build_import",
            Self::RetainedSourceStateInvalid => "driver:retained_source_state_invalid",
            Self::AccountingValidationFailed => "driver:accounting_validation_failed",
            Self::DeclarationUsageObservationFailed => {
                "driver:declaration_usage_observation_failed"
            }
            Self::MissingNamedPackage => "driver:missing_named_package",
            Self::UnselectedDeploymentTarget => "driver:unselected_deployment_target",
            Self::UnknownTargetProfile => "driver:unknown_target_profile",
            Self::BuildActivationInvalid => "driver:build_activation_invalid",
            Self::InspectionTargetInvalid => "driver:inspection_target_invalid",
            Self::RootBindingSlotInvalid => "driver:root_binding_slot_invalid",
            Self::RootBindingDuplicateSlot => "driver:root_binding_duplicate_slot",
            Self::RootBindingTargetNotFound => "driver:root_binding_target_not_found",
            Self::RootBindingTargetAmbiguous => "driver:root_binding_target_ambiguous",
            Self::RootBindingSourceUnselected => "driver:root_binding_source_unselected",
            Self::EntryContractInvalid => "driver:entry_contract_invalid",
            Self::BuildRequestOccurrenceMissing => "driver:build_request_occurrence_missing",
            Self::BuildRequestActivationMissing => "driver:build_request_activation_missing",
            Self::BuildRequestAuthorInvalid => "driver:build_request_author_invalid",
            Self::BuildRequestOperandInvalid => "driver:build_request_operand_invalid",
            Self::DuplicateOpaqueRepresentation => "driver:duplicate_opaque_representation",
            Self::UnsupportedBuildOperation => "driver:unsupported_build_operation",
            Self::NativeBindingInvalid => "driver:native_binding_invalid",
            Self::NativeBindingConflict => "driver:native_binding_conflict",
            Self::CapturedNativeScopeInvalid => "driver:captured_native_scope_invalid",
            Self::CapturedNativeIdentityMismatch => "driver:captured_native_identity_mismatch",
            Self::RetainedDeclarationMissing => "driver:retained_declaration_missing",
            Self::RetainedApplicationMismatch => "driver:retained_application_mismatch",
            Self::ProviderNotNamedImplementation => "driver:provider_not_named_implementation",
            Self::ProviderApplicationMismatch => "driver:provider_application_mismatch",
            Self::ConflictingProviders => "driver:conflicting_providers",
            Self::ProviderCoverageIncomplete => "driver:provider_coverage_incomplete",
            Self::ProviderDefaultInvalid => "driver:provider_default_invalid",
            Self::ProviderSelectionInvalid => "driver:provider_selection_invalid",
            Self::RegisteredTestInvalid => "driver:registered_test_invalid",
            Self::TestAdapterInvocationUnproved => "driver:test_adapter_invocation_unproved",
            Self::CompileTimeInvocationFailed => "driver:compile_time_invocation_failed",
            Self::CompileTimeEvaluationCycle => "driver:compile_time_evaluation_cycle",
            Self::ConstArgumentEvaluationFailed => "driver:const_argument_evaluation_failed",
            Self::ConstantProviderInvalid => "driver:constant_provider_invalid",
            Self::DomainAccessPlanInvalid => "driver:domain_access_plan_invalid",
            Self::FixedLayoutScopeInvalid => "driver:fixed_layout_scope_invalid",
            Self::FixedLayoutEvaluationFailed => "driver:fixed_layout_evaluation_failed",
            Self::DeferredEvaluationUnsupported => "driver:deferred_evaluation_unsupported",
            Self::SourceAuthorityNotRejoined => "driver:source_authority_not_rejoined",
            Self::CompilerOrchestrationFailed => "driver:compiler_orchestration_failed",
            Self::RuntimeConsentInvalid => "driver:runtime_consent_invalid",
        }
    }
}

/// Structured reasons the native compiler (`psi-to-native`) refused a program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum NativeRefusalKind {
    /// A program admitted for contained interpretation tried to call components or emit native code.
    ContainedEmissionForbidden,
    /// Native emission or runtime admission required producer authorization that was absent.
    ProducerAuthorizationRequired,
    /// Saved Psi lacked a source Build policy for a reachable unsafe/native-borrow operation.
    SavedPsiPolicyMissing,
    /// Executable or runtime admission lacked a required checked program entry root.
    EntryRootMissing,
    /// Runtime host/entry provision planning or finalization failed.
    RuntimeProvisionFailed,
    /// A private entry RAM initializer was missing a declared position or failed admission.
    PrivateEntryRamInvalid,
    /// An installation environment assumption did not match the reviewed program, target, or entry.
    InstallationAssumptionInvalid,
    /// Native constant / scalar application checking failed.
    ScalarApplicationFailed,
    /// Component supplier discovery, cycle checking, verification, binding, or settlement failed.
    ComponentSupplyInvalid,
    /// Native provider demand admission or portable component description failed.
    NativeInputAdmissionFailed,
    /// A selected native optimization is not implemented for the target architecture.
    UnimplementedOptimization,
    /// A selected native optimization failed validation in the verified physical pipeline.
    SelectedOptimizationFailed,
    /// Physical body planning, encoding, layout, or replay custody failed.
    PhysicalBodyPipelineFailed,
    /// Fragment object publication or placement failed.
    ObjectPublicationFailed,
    /// Native execution scope or reachability validation failed.
    ExecutionScopeInvalid,
    /// A target calling policy selection or application failed validation.
    CallingPolicyInvalid,
    /// A native `ProgramEntry` root contract, binding, or layout failed validation.
    ProgramEntryInvalid,
    /// Native target provider supply, realization, or installation reach failed validation.
    TargetSupplyInvalid,
    /// Native target binding, published application, or selected execution failed validation.
    TargetBindingInvalid,
    /// A behavior exclusion declaration, closure, receipt, or physical check failed.
    BehaviorExclusionInvalid,
    /// A target numeric intrinsic admission or direct lowering check failed.
    NumericIntrinsicInvalid,
    /// Published object verification or replay custody failed.
    PublishedObjectInvalid,
    /// A native stage validator check failed.
    StageValidationFailed,
    /// Target provider composition or synchronous invocation admission failed.
    TargetProviderInvalid,
    /// Provider correspondence, body grant, callback root, or intrinsic selection failed.
    ProviderCorrespondenceInvalid,
    /// Native provider admission, authority, builtin binding, entry, or access lifecycle check failed.
    ProviderAdmissionInvalid,
    /// Target profile or explicit target set validation failed.
    TargetProfileInvalid,
    /// Target-specific instruction or hosted sequence encoding failed.
    TargetSequenceEncodingFailed,
    /// Native realization proposal, provider demand, or verified optimization input failed validation.
    NativeProposalInvalid,
    /// Physical entry planning, stack switching, encoding, or entry layout failed.
    EntryPlanningFailed,
    /// ELF executable or shared component image emission failed.
    ElfImageEmissionFailed,
    /// Mach-O executable or shared component image emission failed.
    MachoImageEmissionFailed,
    /// PE/COFF executable or shared component image emission failed.
    PeImageEmissionFailed,
    /// Image relocation, symbol patching, region extent, or slot thunk layout failed.
    ImageRelocationOrLayoutFailed,
    /// Final native image validation, entry assembly, or object composition failed.
    ImageEmissionFailed,
}

impl NativeRefusalKind {
    /// Stable machine-readable identifier for this native compiler refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::ContainedEmissionForbidden => "native:contained_emission_forbidden",
            Self::ProducerAuthorizationRequired => "native:producer_authorization_required",
            Self::SavedPsiPolicyMissing => "native:saved_psi_policy_missing",
            Self::EntryRootMissing => "native:entry_root_missing",
            Self::RuntimeProvisionFailed => "native:runtime_provision_failed",
            Self::PrivateEntryRamInvalid => "native:private_entry_ram_invalid",
            Self::InstallationAssumptionInvalid => "native:installation_assumption_invalid",
            Self::ScalarApplicationFailed => "native:scalar_application_failed",
            Self::ComponentSupplyInvalid => "native:component_supply_invalid",
            Self::NativeInputAdmissionFailed => "native:native_input_admission_failed",
            Self::UnimplementedOptimization => "native:unimplemented_optimization",
            Self::SelectedOptimizationFailed => "native:selected_optimization_failed",
            Self::PhysicalBodyPipelineFailed => "native:physical_body_pipeline_failed",
            Self::ObjectPublicationFailed => "native:object_publication_failed",
            Self::ExecutionScopeInvalid => "native:execution_scope_invalid",
            Self::CallingPolicyInvalid => "native:calling_policy_invalid",
            Self::ProgramEntryInvalid => "native:program_entry_invalid",
            Self::TargetSupplyInvalid => "native:target_supply_invalid",
            Self::TargetBindingInvalid => "native:target_binding_invalid",
            Self::BehaviorExclusionInvalid => "native:behavior_exclusion_invalid",
            Self::NumericIntrinsicInvalid => "native:numeric_intrinsic_invalid",
            Self::PublishedObjectInvalid => "native:published_object_invalid",
            Self::StageValidationFailed => "native:stage_validation_failed",
            Self::TargetProviderInvalid => "native:target_provider_invalid",
            Self::ProviderCorrespondenceInvalid => "native:provider_correspondence_invalid",
            Self::ProviderAdmissionInvalid => "native:provider_admission_invalid",
            Self::TargetProfileInvalid => "native:target_profile_invalid",
            Self::TargetSequenceEncodingFailed => "native:target_sequence_encoding_failed",
            Self::NativeProposalInvalid => "native:native_proposal_invalid",
            Self::EntryPlanningFailed => "native:entry_planning_failed",
            Self::ElfImageEmissionFailed => "native:elf_image_emission_failed",
            Self::MachoImageEmissionFailed => "native:macho_image_emission_failed",
            Self::PeImageEmissionFailed => "native:pe_image_emission_failed",
            Self::ImageRelocationOrLayoutFailed => "native:image_relocation_or_layout_failed",
            Self::ImageEmissionFailed => "native:image_emission_failed",
        }
    }
}

/// Structured Build evaluation, input assembly, package review, and product planning refusals
/// produced under `source-rust/subsystems/compiler/build/`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum BuildRefusalKind {
    /// Evaluating a Build program, activating its value, or decoding its result failed.
    BuildEvaluationInvalid,
    /// Admitting a Build program, host tool, or provider execution failed.
    BuildAdmissionInvalid,
    /// Executing a Build action or activating a Build-produced value failed.
    BuildExecutionInvalid,
    /// Preparing or validating a Build filesystem scope or authority boundary failed.
    FilesystemScopeInvalid,
    /// Validating Build output custody, snapshot requests, or staged/captured trees failed.
    OutputCustodyInvalid,
    /// Constructing a package input, provider default, or provider selection failed.
    PackageConstructionInvalid,
    /// Loading, importing, binding, or consuming Build source inputs failed.
    SourceImportInvalid,
    /// Assembling Build source checkpoints, scoped sources, or toolchain inputs failed.
    SourceAssemblyInvalid,
    /// Reviewing package boundaries, exports, or dependency compatibility failed.
    PackageReviewInvalid,
    /// Planning a Product, Build source recheck, or project build target failed.
    ProductPlanningInvalid,
}

impl BuildRefusalKind {
    /// Stable machine-readable identifier for this Build refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::BuildEvaluationInvalid => "build:evaluation_invalid",
            Self::BuildAdmissionInvalid => "build:admission_invalid",
            Self::BuildExecutionInvalid => "build:execution_invalid",
            Self::FilesystemScopeInvalid => "build:filesystem_scope_invalid",
            Self::OutputCustodyInvalid => "build:output_custody_invalid",
            Self::PackageConstructionInvalid => "build:package_construction_invalid",
            Self::SourceImportInvalid => "build:source_import_invalid",
            Self::SourceAssemblyInvalid => "build:source_assembly_invalid",
            Self::PackageReviewInvalid => "build:package_review_invalid",
            Self::ProductPlanningInvalid => "build:product_planning_invalid",
        }
    }
}

/// Structured Psi artifact codec and provider-reach refusals produced under
/// `source-rust/subsystems/compiler/psi/`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum PsiRefusalKind {
    /// Decoding, validating, or applying a canonical Psi artifact or entry receipt failed.
    ArtifactCodecInvalid,
    /// Validating logical or dependency provider reach for Psi execution inputs failed.
    ProviderReachInvalid,
}

impl PsiRefusalKind {
    /// Stable machine-readable identifier for this Psi refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::ArtifactCodecInvalid => "psi:artifact_codec_invalid",
            Self::ProviderReachInvalid => "psi:provider_reach_invalid",
        }
    }
}

/// Structured package manager project, review, permission, and transaction refusals
/// produced under `source-rust/subsystems/package-manager/`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum PackageRefusalKind {
    /// Loading, validating, or checking a project manifest, workspace, or service declaration failed.
    ProjectConfigurationInvalid,
    /// Reviewing a candidate package, occurrence, or restricted build grant failed.
    PackageReviewInvalid,
    /// Verifying permission acceptance evidence for a package failed.
    PermissionAcceptanceInvalid,
    /// Validating a restricted build grant in a package transaction failed.
    TransactionGrantInvalid,
}

impl PackageRefusalKind {
    /// Stable machine-readable identifier for this package manager refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::ProjectConfigurationInvalid => "package:project_configuration_invalid",
            Self::PackageReviewInvalid => "package:review_invalid",
            Self::PermissionAcceptanceInvalid => "package:permission_acceptance_invalid",
            Self::TransactionGrantInvalid => "package:transaction_grant_invalid",
        }
    }
}

/// Structured CLI application refusals produced under `source-rust/application/`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum CliRefusalKind {
    /// Executing a CLI build command failed.
    BuildCommandFailed,
    /// Compiling a program for CLI execution failed.
    ExecutionCompilationFailed,
    /// Loading, decoding, or validating a saved program input failed.
    SavedProgramInvalid,
}

impl CliRefusalKind {
    /// Stable machine-readable identifier for this CLI refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::BuildCommandFailed => "cli:build_command_failed",
            Self::ExecutionCompilationFailed => "cli:execution_compilation_failed",
            Self::SavedProgramInvalid => "cli:saved_program_invalid",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Diagnostic, write_diagnostics};

    #[test]
    fn lex_refusal_kind_attaches_with_stable_identity_and_unchanged_text() {
        let plain = Diagnostic::error("unterminated block comment");
        let structured = Diagnostic::error("unterminated block comment")
            .with_refusal_kind(LexRefusalKind::UnterminatedBlockComment);
        assert_eq!(
            structured.refusal_kind,
            Some(RefusalKind::Lex(LexRefusalKind::UnterminatedBlockComment))
        );
        assert_eq!(
            structured.refusal_kind.unwrap().identity(),
            "lex:unterminated_block_comment"
        );

        let mut plain_text = String::new();
        let mut structured_text = String::new();
        write_diagnostics(&mut plain_text, &[plain]).unwrap();
        write_diagnostics(&mut structured_text, &[structured]).unwrap();
        assert_eq!(plain_text, structured_text);
    }

    #[test]
    fn diagnostic_attaches_refusal_kind_without_changing_rendered_text() {
        let plain = Diagnostic::error("expected `:`");
        assert_eq!(plain.refusal_kind, None);

        let structured =
            Diagnostic::error("expected `:`").with_refusal_kind(ParseRefusalKind::UnexpectedToken);
        assert_eq!(
            structured.refusal_kind,
            Some(RefusalKind::Parse(ParseRefusalKind::UnexpectedToken))
        );
        assert_eq!(
            structured.refusal_kind.unwrap().identity(),
            "parse:unexpected_token"
        );

        let mut plain_text = String::new();
        let mut structured_text = String::new();
        write_diagnostics(&mut plain_text, &[plain]).unwrap();
        write_diagnostics(&mut structured_text, &[structured]).unwrap();
        assert_eq!(plain_text, structured_text);
    }

    #[test]
    fn resolution_refusal_kind_attaches_with_stable_identity_and_unchanged_text() {
        let plain = Diagnostic::error("ambiguous membership `Player::Valid`");
        let structured = Diagnostic::error("ambiguous membership `Player::Valid`")
            .with_refusal_kind(ResolutionRefusalKind::AmbiguousMembership);
        assert_eq!(
            structured.refusal_kind,
            Some(RefusalKind::Resolution(
                ResolutionRefusalKind::AmbiguousMembership
            ))
        );
        assert_eq!(
            structured.refusal_kind.unwrap().identity(),
            "resolution:ambiguous_membership"
        );

        let mut plain_text = String::new();
        let mut structured_text = String::new();
        write_diagnostics(&mut plain_text, &[plain]).unwrap();
        write_diagnostics(&mut structured_text, &[structured]).unwrap();
        assert_eq!(plain_text, structured_text);
    }

    #[test]
    fn typing_refusal_kind_attaches_with_stable_identity_and_unchanged_text() {
        let plain = Diagnostic::error("`Pair` has no field `missing`");
        let structured = Diagnostic::error("`Pair` has no field `missing`")
            .with_refusal_kind(TypingRefusalKind::PatternFieldNotFound);
        assert_eq!(
            structured.refusal_kind,
            Some(RefusalKind::Typing(TypingRefusalKind::PatternFieldNotFound))
        );
        assert_eq!(
            structured.refusal_kind.unwrap().identity(),
            "typing:pattern_field_not_found"
        );

        let mut plain_text = String::new();
        let mut structured_text = String::new();
        write_diagnostics(&mut plain_text, &[plain]).unwrap();
        write_diagnostics(&mut structured_text, &[structured]).unwrap();
        assert_eq!(plain_text, structured_text);
    }

    #[test]
    fn preparation_refusal_kind_attaches_with_stable_identity_and_unchanged_text() {
        let plain = Diagnostic::error("prepared value inputs belong to another source program");
        let structured =
            Diagnostic::error("prepared value inputs belong to another source program")
                .with_refusal_kind(PreparationRefusalKind::ForeignPreparedValueInputs);
        assert_eq!(
            structured.refusal_kind,
            Some(RefusalKind::Preparation(
                PreparationRefusalKind::ForeignPreparedValueInputs
            ))
        );
        assert_eq!(
            structured.refusal_kind.unwrap().identity(),
            "preparation:foreign_prepared_value_inputs"
        );

        let mut plain_text = String::new();
        let mut structured_text = String::new();
        write_diagnostics(&mut plain_text, &[plain]).unwrap();
        write_diagnostics(&mut structured_text, &[structured]).unwrap();
        assert_eq!(plain_text, structured_text);
    }

    #[test]
    fn lowering_refusal_kind_attaches_with_stable_identity_and_unchanged_text() {
        let plain = Diagnostic::error("boundary declaration has no published crash ceiling");
        let structured = Diagnostic::error("boundary declaration has no published crash ceiling")
            .with_refusal_kind(LoweringRefusalKind::MissingBoundaryCrashCeiling);
        assert_eq!(
            structured.refusal_kind,
            Some(RefusalKind::Lowering(
                LoweringRefusalKind::MissingBoundaryCrashCeiling
            ))
        );
        assert_eq!(
            structured.refusal_kind.unwrap().identity(),
            "lowering:missing_boundary_crash_ceiling"
        );

        let mut plain_text = String::new();
        let mut structured_text = String::new();
        write_diagnostics(&mut plain_text, &[plain]).unwrap();
        write_diagnostics(&mut structured_text, &[structured]).unwrap();
        assert_eq!(plain_text, structured_text);
    }

    #[test]
    fn checking_refusal_kind_attaches_with_stable_identity_and_unchanged_text() {
        let plain = Diagnostic::error("cannot prove requires contract");
        let structured = Diagnostic::error("cannot prove requires contract")
            .with_refusal_kind(CheckingRefusalKind::UnprovedCallRequirement);
        assert_eq!(
            structured.refusal_kind,
            Some(RefusalKind::Checking(
                CheckingRefusalKind::UnprovedCallRequirement
            ))
        );
        assert_eq!(
            structured.refusal_kind.unwrap().identity(),
            "checking:unproved_call_requirement"
        );

        let mut plain_text = String::new();
        let mut structured_text = String::new();
        write_diagnostics(&mut plain_text, &[plain]).unwrap();
        write_diagnostics(&mut structured_text, &[structured]).unwrap();
        assert_eq!(plain_text, structured_text);
    }

    #[test]
    fn publication_refusal_kind_attaches_with_stable_identity_and_unchanged_text() {
        let plain = Diagnostic::error(
            "Terminal publication differs from the Product's fixed Psi optimization selection",
        );
        let structured = Diagnostic::error(
            "Terminal publication differs from the Product's fixed Psi optimization selection",
        )
        .with_refusal_kind(PublicationRefusalKind::OptimizationSelectionMismatch);
        assert_eq!(
            structured.refusal_kind,
            Some(RefusalKind::Publication(
                PublicationRefusalKind::OptimizationSelectionMismatch
            ))
        );
        assert_eq!(
            structured.refusal_kind.unwrap().identity(),
            "publication:optimization_selection_mismatch"
        );

        let mut plain_text = String::new();
        let mut structured_text = String::new();
        write_diagnostics(&mut plain_text, &[plain]).unwrap();
        write_diagnostics(&mut structured_text, &[structured]).unwrap();
        assert_eq!(plain_text, structured_text);
    }

    #[test]
    fn driver_refusal_kind_attaches_with_stable_identity_and_unchanged_text() {
        let plain = Diagnostic::error("Product stage has no root source");
        let structured = Diagnostic::error("Product stage has no root source")
            .with_refusal_kind(DriverRefusalKind::MissingRootSource);
        assert_eq!(
            structured.refusal_kind,
            Some(RefusalKind::Driver(DriverRefusalKind::MissingRootSource))
        );
        assert_eq!(
            structured.refusal_kind.unwrap().identity(),
            "driver:missing_root_source"
        );

        let mut plain_text = String::new();
        let mut structured_text = String::new();
        write_diagnostics(&mut plain_text, &[plain]).unwrap();
        write_diagnostics(&mut structured_text, &[structured]).unwrap();
        assert_eq!(plain_text, structured_text);
    }

    #[test]
    fn native_refusal_kind_attaches_with_stable_identity_and_unchanged_text() {
        let plain = Diagnostic::error("executable admission requires a ProgramEntry root");
        let structured = Diagnostic::error("executable admission requires a ProgramEntry root")
            .with_refusal_kind(NativeRefusalKind::EntryRootMissing);
        assert_eq!(
            structured.refusal_kind,
            Some(RefusalKind::Native(NativeRefusalKind::EntryRootMissing))
        );
        assert_eq!(
            structured.refusal_kind.unwrap().identity(),
            "native:entry_root_missing"
        );

        let mut plain_text = String::new();
        let mut structured_text = String::new();
        write_diagnostics(&mut plain_text, &[plain]).unwrap();
        write_diagnostics(&mut structured_text, &[structured]).unwrap();
        assert_eq!(plain_text, structured_text);
    }

    #[test]
    fn build_refusal_kind_attaches_with_stable_identity_and_unchanged_text() {
        let plain = Diagnostic::error("Build filesystem scope escapes the workspace root");
        let structured = Diagnostic::error("Build filesystem scope escapes the workspace root")
            .with_refusal_kind(BuildRefusalKind::FilesystemScopeInvalid);
        assert_eq!(
            structured.refusal_kind,
            Some(RefusalKind::Build(BuildRefusalKind::FilesystemScopeInvalid))
        );
        assert_eq!(
            structured.refusal_kind.unwrap().identity(),
            "build:filesystem_scope_invalid"
        );

        let mut plain_text = String::new();
        let mut structured_text = String::new();
        write_diagnostics(&mut plain_text, &[plain]).unwrap();
        write_diagnostics(&mut structured_text, &[structured]).unwrap();
        assert_eq!(plain_text, structured_text);
    }

    #[test]
    fn psi_package_and_cli_refusal_kinds_attach_with_stable_identities_and_unchanged_text() {
        for (plain_msg, kind, expected_id) in [
            (
                "invalid Psi artifact header",
                RefusalKind::Psi(PsiRefusalKind::ArtifactCodecInvalid),
                "psi:artifact_codec_invalid",
            ),
            (
                "project workspace configuration invalid",
                RefusalKind::Package(PackageRefusalKind::ProjectConfigurationInvalid),
                "package:project_configuration_invalid",
            ),
            (
                "saved program file is unreadable",
                RefusalKind::Cli(CliRefusalKind::SavedProgramInvalid),
                "cli:saved_program_invalid",
            ),
        ] {
            let plain = Diagnostic::error(plain_msg);
            let structured = Diagnostic::error(plain_msg).with_refusal_kind(kind);
            assert_eq!(structured.refusal_kind, Some(kind));
            assert_eq!(structured.refusal_kind.unwrap().identity(), expected_id);

            let mut plain_text = String::new();
            let mut structured_text = String::new();
            write_diagnostics(&mut plain_text, &[plain]).unwrap();
            write_diagnostics(&mut structured_text, &[structured]).unwrap();
            assert_eq!(plain_text, structured_text);
        }
    }
}
