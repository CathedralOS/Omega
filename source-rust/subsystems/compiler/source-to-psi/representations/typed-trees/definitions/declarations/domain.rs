use crate::source_state::TypedTrees;
use crate::source_state::name::Identifier;
use crate::source_state::type_identity::{IndexIdentityArgument, normalized_index_identity};
use crate::source_state::types::TypeReferenceHandle;
use crate::source_state::types::TypeReferenceNode::Named;
use arena::HandleSpan;
use diagnostics::{Diagnostic, TypingRefusalKind};
use symbols::SymbolHandle;

/// Access policy selected by `access Policy` (`wiki/spec/language/domains.md`,
/// "Domain-owned read and write authority"): names the implementation whose
/// `plan` decides who can add the domain and read or write governed storage.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct DomainAccessPolicy {
    /// Exact application, including each owner's type, const, lifetime, and member arguments.
    pub selection: crate::source_state::expression::StaticMachineArgument,
    /// Span where the policy is named.
    pub source_span: source_text::SourceSpan,
    /// Result of evaluating the policy at Build time (only demanded domains run).
    pub plan: AccessPlanJudgment,
}

/// Result of evaluating the selected access policy on its semantic schema.
/// A checked plan describes demands before any call supplies backing or reach.
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum AccessPlanJudgment {
    /// Policy has not run yet (domain not demanded or application unsupported).
    #[default]
    Unevaluated,
    Checked(CheckedDomainAccessPlan),
    /// Build ran the policy and could not validate it (evaluation error, wrong
    /// schema, unresolved route, or invalid rules). The domain can still pass
    /// whole through formals, results, and fields.
    Unjudged(String),
}

impl DomainAccessPolicy {
    /// Returns the checked plan if it needs no external backing or boundary
    /// reach; ordinary value operations have loans but no independent supply.
    pub fn plan_without_supply(&self) -> Result<&CheckedDomainAccessPlan, &str> {
        match &self.plan {
            AccessPlanJudgment::Unevaluated => {
                Err("the selected access plan has not been evaluated")
            }
            AccessPlanJudgment::Unjudged(reason) => Err(reason),
            AccessPlanJudgment::Checked(plan) if plan.normalized.requires_observation_backing() => {
                Err("a field observation requiring backing supply")
            }
            AccessPlanJudgment::Checked(plan) if plan.normalized.reach.services().len() != 0 => {
                Err("an access plan that requires boundary reach")
            }
            AccessPlanJudgment::Checked(plan) => Ok(plan),
        }
    }

    pub fn implementation(&self) -> SymbolHandle {
        self.selection.symbol
    }
}

/// Validated result of evaluating `AccessPolicy::plan`
/// (`wiki/spec/resources/access.md`, "Plans and admitted supply").
///
/// Evaluation verifies the schema, declarations, and caller applications.
/// Operation checking then enforces the read/write rules at each use; backing
/// observations and boundary reach require independent evidence.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct CheckedDomainAccessPlan {
    /// Policy member whose body returned the plan.
    pub plan_machine: SymbolHandle,
    /// Normalized plan rules kept on this domain; alone they grant no permissions.
    pub normalized: access_admission::AccessPlan,
    /// Issuer declarations only; read/write rules also check static arguments.
    pub issuance: CheckedIssuance,
}

/// The plan's issuer choice. `Only` with no routes permits nobody; it is
/// never read as `Unrestricted`.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum CheckedIssuance {
    Only(Vec<source_declarations::DomainEstablishmentRoute>),
    Unrestricted,
}

/// Who may introduce a domain, as far as its declaration decides it
/// (`wiki/spec/resources/access.md`, "Plans and admitted supply").
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DomainIssuance<'domain> {
    /// No policy and no route list: qualification needs the predicates
    /// and nothing else.
    Unrestricted,
    /// Exactly these origins: written on the declaration with the
    /// retired `established by` clause, or returned by the selected
    /// policy's evaluated plan (`CheckedDomainAccessPlan`).
    Only(&'domain [source_declarations::DomainEstablishmentRoute]),
    /// This use still needs the selected plan or the independent backing
    /// and reach it demands. No origin may issue on that basis alone.
    Planned(&'domain DomainAccessPolicy),
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct DomainDefinition {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub subject_name: Identifier,
    pub subject_symbol: SymbolHandle,
    pub type_parameters: HandleSpan<crate::source_state::data::TypeParameter>,
    pub target_type: TypeReferenceHandle,
    pub index_arguments: Vec<TypeReferenceHandle>,
    pub is_public: bool,
    pub cleanup_selection: Option<CleanupSelection>,
    pub alias: Option<DomainAliasDefinition>,
    pub classification: Option<language_core::DomainClassification>,
    pub predicate_presence: language_core::DomainPredicatePresence,
    pub facts: HandleSpan<ProofFact>,
    pub operators: HandleSpan<crate::source_state::operator::OperatorDefinition>,
    pub semantic_id: semantic_vocabulary::SemanticDomainId,
    pub semantic_roles: source_declarations::DomainSemanticRoles,
    /// Authored core Content projections must be checked against their applied owner and algebra.
    pub content_projections: Vec<SymbolHandle>,
    pub access_policy: Option<DomainAccessPolicy>,
}

impl DomainDefinition {
    /// The selected domain's meaning on a checked carrier and index tuple.
    pub fn applied_constraint(
        &self,
        name: Identifier,
        arguments: Vec<TypeReferenceHandle>,
        semantic_id: semantic_vocabulary::SemanticDomainId,
    ) -> crate::source_state::types::DomainConstraint {
        use crate::source_state::types::{DomainConstraint, DomainConstraintSubject};
        DomainConstraint {
            name,
            arguments,
            subject: DomainConstraintSubject::Declared,
            symbol: self.symbol,
            semantic_id,
            classification: self.classification,
            predicate_presence: self.predicate_presence,
            semantic_roles: source_declarations::DomainSemanticRoles {
                arithmetic_policy: self.semantic_roles.arithmetic_policy.map(|_| semantic_id),
            },
            establishment_routes: match self.issuance() {
                DomainIssuance::Only(routes) => routes.to_vec(),
                DomainIssuance::Unrestricted | DomainIssuance::Planned(_) => Vec::new(),
            },
            source_selection: None,
            product_input: None,
            names_no_visible_domain: false,
        }
    }

    /// Who may introduce this domain. The one question every reader of
    /// an `as +D` asks.
    pub fn issuance(&self) -> DomainIssuance<'_> {
        match &self.access_policy {
            Some(policy) => match policy.plan_without_supply() {
                Ok(plan) => match &plan.issuance {
                    CheckedIssuance::Only(routes) => DomainIssuance::Only(routes),
                    CheckedIssuance::Unrestricted => DomainIssuance::Unrestricted,
                },
                Err(_) => DomainIssuance::Planned(policy),
            },
            None => DomainIssuance::Unrestricted,
        }
    }
}

impl DomainDefinition {
    /// Returns true if all predicate clauses can be translated; issuer and
    /// access rules are checked separately.
    pub fn has_complete_predicate_theory(&self) -> bool {
        (self.predicate_presence == language_core::DomainPredicatePresence::Absent
            || !self.facts.is_empty())
            && self.operators.is_empty()
            && self.alias.is_none()
            && self.classification.is_none()
            && self.semantic_roles.is_empty()
            && self.cleanup_selection.is_none()
    }

    /// A normal-return promise for this domain must preserve membership on
    /// the actual returned value, independently of its predicate clauses.
    pub fn requires_result_membership(&self) -> bool {
        !self.content_projections.is_empty() || self.access_policy.is_some()
    }

    /// An empty theory has nothing about contents left to translate.
    /// No proposition alone does not prove the declaration is empty.
    pub fn has_complete_empty_theory(&self) -> bool {
        self.has_complete_predicate_theory()
            && self.predicate_presence == language_core::DomainPredicatePresence::Absent
            && self.facts.is_empty()
    }

    /// Forgetting qualification must not hide access rules. An unjudged
    /// policy cannot establish that no such rules remain.
    pub fn requires_access_retention(&self) -> bool {
        self.access_policy
            .as_ref()
            .is_some_and(|policy| match &policy.plan {
                AccessPlanJudgment::Checked(plan) => plan.normalized.has_operation_rules(),
                AccessPlanJudgment::Unevaluated | AccessPlanJudgment::Unjudged(_) => true,
            })
    }
}

#[cfg(test)]
#[test]
fn issuer_clauses_do_not_make_an_empty_content_theory_nonempty() {
    let mut definition = DomainDefinition::default();
    assert!(definition.has_complete_empty_theory());
    definition.access_policy = Some(DomainAccessPolicy {
        selection: Default::default(),
        source_span: Default::default(),
        plan: AccessPlanJudgment::Unevaluated,
    });
    assert!(
        definition.has_complete_empty_theory(),
        "parsed issuance has its own authority check, separate from predicate completeness"
    );
    definition.predicate_presence = language_core::DomainPredicatePresence::Present;
    assert!(!definition.has_complete_empty_theory());
    assert!(
        !definition.has_complete_predicate_theory(),
        "a declared predicate without retained clauses is unavailable, not true"
    );
    definition.predicate_presence = language_core::DomainPredicatePresence::Absent;
    definition.alias = Some(DomainAliasDefinition {
        constituents: Vec::new(),
    });
    assert!(!definition.has_complete_empty_theory());
    assert!(!definition.has_complete_predicate_theory());
}

impl Default for DomainDefinition {
    fn default() -> Self {
        Self {
            symbol: SymbolHandle::invalid(),
            name: Identifier::default(),
            subject_name: Identifier::default(),
            subject_symbol: SymbolHandle::invalid(),
            type_parameters: HandleSpan::empty(),
            target_type: TypeReferenceHandle::invalid(),
            index_arguments: Vec::new(),
            is_public: false,
            cleanup_selection: None,
            alias: None,
            classification: None,
            predicate_presence: language_core::DomainPredicatePresence::Absent,
            facts: HandleSpan::empty(),
            operators: HandleSpan::empty(),
            semantic_id: semantic_vocabulary::SemanticDomainId::NULL,
            semantic_roles: source_declarations::DomainSemanticRoles::default(),
            content_projections: Vec::new(),
            access_policy: None,
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DomainAliasDefinition {
    pub constituents: Vec<DomainAliasConstituent>,
}

#[derive(Debug, Clone, Default, Copy, PartialEq, Eq, record_storage::Record)]
pub struct DomainAliasConstituent {
    pub domain: HandleSpan<Identifier>,
    pub domain_symbol: SymbolHandle,
    /// The member's exact application on the declaring alias's carrier.
    pub semantic_domain: semantic_vocabulary::SemanticDomainId,
}

pub fn indexed_domain_instance_name(
    program: &TypedTrees,
    domain: &DomainDefinition,
    parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    arguments: &[TypeReferenceHandle],
) -> Result<String, Diagnostic> {
    indexed_domain_instance_name_with_substitutions(program, domain, parameters, arguments, &[])
}

pub fn indexed_domain_instance_name_with_substitutions(
    program: &TypedTrees,
    domain: &DomainDefinition,
    parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    arguments: &[TypeReferenceHandle],
    substitutions: &[(SymbolHandle, IndexIdentityArgument<'_>)],
) -> Result<String, Diagnostic> {
    if parameters.len() != arguments.len() {
        return Err(Diagnostic::error(
            "indexed-domain argument arity does not match its declaration",
        )
        .with_refusal_kind(TypingRefusalKind::DomainIndexArityMismatch));
    }
    let base = program
        .semantic_domains
        .name(domain.semantic_id)
        .unwrap_or(domain.name.as_str());
    if arguments.is_empty() {
        return Ok(base.to_owned());
    }
    let mut rendered = String::with_capacity(base.len() + 2 + arguments.len() * 12);
    rendered.push_str(base);
    rendered.push('<');
    for (index, (parameter, argument)) in parameters.iter().zip(arguments).enumerate() {
        if index > 0 {
            rendered.push(',');
        }
        match parameter.kind {
            crate::source_state::data::TypeParameterKind::Type => {
                rendered.push_str("type:");
                rendered.push_str(&substituted_type_identity_text(
                    program,
                    *argument,
                    substitutions,
                )?);
            }
            crate::source_state::data::TypeParameterKind::Const { type_reference } => {
                let resolved_type = {
                    let base = program
                        .type_reference_table
                        .unconstrained_type_reference(type_reference);
                    match program.type_reference_table.type_reference(base) {
                        crate::source_state::types::TypeReferenceNode::Named { symbol, .. } => {
                            parameters
                                .iter()
                                .zip(arguments)
                                .find(|(param, _)| {
                                    param.symbol == *symbol
                                        && matches!(
                                            param.kind,
                                            crate::source_state::data::TypeParameterKind::Type
                                        )
                                })
                                .map(|(_, actual)| *actual)
                                .unwrap_or(type_reference)
                        }
                        _ => type_reference,
                    }
                };
                let expected = const_index_type_name(program, resolved_type)?;
                rendered.push_str(&closed_domain_argument_identity(
                    program,
                    *argument,
                    &expected,
                    substitutions,
                )?);
            }
            _ => {
                return Err(Diagnostic::error(format!(
                    "domain family `{}` has an ineligible index binder `{}`",
                    domain.name, parameter.name
                ))
                .with_refusal_kind(TypingRefusalKind::DomainIndexArgumentInvalid));
            }
        }
    }
    rendered.push('>');
    Ok(rendered)
}

fn substituted_type_identity_text(
    program: &TypedTrees,
    argument: TypeReferenceHandle,
    substitutions: &[(SymbolHandle, IndexIdentityArgument<'_>)],
) -> Result<String, Diagnostic> {
    normalized_index_identity(
        program,
        IndexIdentityArgument::TypeArgument(argument),
        substitutions,
    )
    .ok_or_else(|| {
        Diagnostic::error("indexed-domain argument has no valid substitution identity")
            .with_refusal_kind(TypingRefusalKind::DomainIndexArgumentInvalid)
    })
}

/// How a domain family's leading parameter binds to its base type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DomainCarrierBinding {
    /// `domain<T, ...> T::D<...>` — leading `Type` parameter bound to the
    /// unconstrained base type.
    GenericType,
    /// `domain<const N: u64, ...> u<N>::D<...>` or `i<N>::D<...>` — leading
    /// `const N: u64` parameter bound to the fixed integer's bit width.
    IntegerWidth(numerics::integer_carrier::IntegerSign),
}

pub fn carrier_binding(
    program: &TypedTrees,
    domain: &DomainDefinition,
) -> Option<DomainCarrierBinding> {
    let parameter = program.domain_type_parameters(domain).first()?;
    if !domain.target_type.is_valid() || !program.contains_type_reference(domain.target_type) {
        return None;
    }
    let target = program
        .type_reference_table
        .unconstrained_type_reference(domain.target_type);
    match parameter.kind {
        crate::source_state::data::TypeParameterKind::Type => {
            let Named { symbol, .. } = program.type_reference_node(target) else {
                return None;
            };
            (symbol.is_valid() && *symbol == parameter.symbol)
                .then_some(DomainCarrierBinding::GenericType)
        }
        crate::source_state::data::TypeParameterKind::Const { type_reference } => {
            let Named {
                symbol: width_type, ..
            } = program.type_reference_node(type_reference)
            else {
                return None;
            };
            if program.symbols.builtin_type_atom(*width_type) != Some(symbols::BuiltinTypeAtom::U64)
            {
                return None;
            }
            let crate::source_state::types::TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                arguments,
                ..
            } = program.type_reference_node(target)
            else {
                return None;
            };
            if !lifetime_arguments.is_empty() {
                return None;
            }
            let sign = program.symbols.integer_family(*base_symbol)?;
            let [width_arg] = program
                .type_reference_table
                .type_reference_handles(*arguments)
            else {
                return None;
            };
            let Named { symbol, .. } = program.type_reference_node(*width_arg) else {
                return None;
            };
            (symbol.is_valid() && *symbol == parameter.symbol)
                .then_some(DomainCarrierBinding::IntegerWidth(sign))
        }
        _ => None,
    }
}

pub fn has_generic_carrier(program: &TypedTrees, domain: &DomainDefinition) -> bool {
    carrier_binding(program, domain) == Some(DomainCarrierBinding::GenericType)
}

pub fn has_carrier_parameter(program: &TypedTrees, domain: &DomainDefinition) -> bool {
    carrier_binding(program, domain).is_some()
}

pub fn carrier_matches_integer_width(
    program: &TypedTrees,
    mut carrier: TypeReferenceHandle,
    expected_sign: numerics::integer_carrier::IntegerSign,
) -> bool {
    let plain = loop {
        if !carrier.is_valid() || !program.contains_type_reference(carrier) {
            return false;
        }
        let plain = program
            .type_reference_table
            .unconstrained_type_reference(carrier);
        if let Some(laid) = program.layout_storage_arguments(plain) {
            carrier = laid.semantic_type;
            continue;
        }
        break plain;
    };
    match program.type_reference_node(plain) {
        Named { symbol, .. } => matches!(
            program.symbols.builtin_type_atom(*symbol),
            Some(symbols::BuiltinTypeAtom::Integer(fixed)) if fixed.sign() == expected_sign
        ),
        crate::source_state::types::TypeReferenceNode::Generic {
            base_symbol,
            lifetime_arguments,
            arguments,
            ..
        } => {
            lifetime_arguments.is_empty()
                && program.symbols.integer_family(*base_symbol) == Some(expected_sign)
                && program
                    .type_reference_table
                    .type_reference_handles(*arguments)
                    .len()
                    == 1
        }
        _ => false,
    }
}

pub fn extract_carrier_argument(
    program: &mut TypedTrees,
    domain: &DomainDefinition,
    carrier: TypeReferenceHandle,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    match carrier_binding(program, domain) {
        None => Ok(None),
        Some(DomainCarrierBinding::GenericType) => Ok(Some(
            program
                .type_reference_table
                .unconstrained_type_reference(carrier),
        )),
        Some(DomainCarrierBinding::IntegerWidth(expected_sign)) => {
            extract_integer_width_argument(program, carrier, expected_sign).map(Some)
        }
    }
}

fn extract_integer_width_argument(
    program: &mut TypedTrees,
    mut carrier: TypeReferenceHandle,
    expected_sign: numerics::integer_carrier::IntegerSign,
) -> Result<TypeReferenceHandle, Diagnostic> {
    let plain = loop {
        let plain = program
            .type_reference_table
            .unconstrained_type_reference(carrier);
        if let Some(laid) = program.layout_storage_arguments(plain) {
            carrier = laid.semantic_type;
            continue;
        }
        break plain;
    };
    let width_bits = match program.type_reference_node(plain) {
        Named { symbol, .. } => match program.symbols.builtin_type_atom(*symbol) {
            Some(symbols::BuiltinTypeAtom::Integer(fixed)) if fixed.sign() == expected_sign => {
                Some(fixed.width())
            }
            _ => None,
        },
        crate::source_state::types::TypeReferenceNode::Generic {
            base_symbol,
            lifetime_arguments,
            arguments,
            ..
        } if lifetime_arguments.is_empty()
            && program.symbols.integer_family(*base_symbol) == Some(expected_sign) =>
        {
            let [width_arg] = program
                .type_reference_table
                .type_reference_handles(*arguments)
            else {
                return Err(Diagnostic::error(
                    "width-indexed integer carrier must carry one width argument",
                )
                .with_refusal_kind(TypingRefusalKind::DomainCarrierIncompatible));
            };
            return Ok(*width_arg);
        }
        _ => None,
    };
    let Some(bits) = width_bits else {
        return Err(Diagnostic::error(
            "domain carrier does not match its declared width-indexed integer family",
        )
        .with_refusal_kind(TypingRefusalKind::DomainCarrierIncompatible));
    };
    let literal = crate::source_state::expression::ExpressionNode::Integer(
        numeric_literals::IntegerLiteral::from_integer(bignum::BigInt::from(bits)).with_landing(
            numeric_literals::IntegerLanding {
                landed_type: numeric_literals::LandedIntegerType::U64,
                domain: numerics::arithmetic::ArithmeticDomain::Exact,
            },
        ),
    );
    let expression = program.expression_table.insert(literal);
    Ok(program
        .type_reference_table
        .insert(crate::source_state::types::TypeReferenceNode::ConstExpression(expression)))
}

pub fn index_parameters<'program>(
    program: &'program TypedTrees,
    domain: &DomainDefinition,
) -> arena::RootRows<'program, crate::source_state::data::TypeParameter> {
    let parameters = program.domain_type_parameters(domain);
    if has_carrier_parameter(program, domain) {
        parameters.slice(1..parameters.len())
    } else {
        parameters
    }
}

/// Returns true if the family's index list names its index binders in order.
/// Nontrivial index patterns require their own check and cannot be erased.
pub fn has_direct_index_telescope(program: &TypedTrees, domain: &DomainDefinition) -> bool {
    let parameters = index_parameters(program, domain);
    parameters.len() == domain.index_arguments.len()
        && parameters
            .iter()
            .zip(&domain.index_arguments)
            .all(|(parameter, argument)| {
                matches!(program.type_reference_table.type_reference(*argument),
                Named { symbol, .. } if symbol.is_valid() && *symbol == parameter.symbol)
            })
}

pub fn domain_accepts_carrier(
    program: &TypedTrees,
    domain: &DomainDefinition,
    carrier: TypeReferenceHandle,
    arguments: &[TypeReferenceHandle],
) -> bool {
    domain_target_matches_carrier(program, domain, domain.target_type, carrier, arguments)
}

/// Compares underlying base types when a cast or type combines qualifications;
/// the final type must still carry every domain the declaration requires.
pub fn domain_accepts_underlying_carrier(
    program: &TypedTrees,
    domain: &DomainDefinition,
    carrier: TypeReferenceHandle,
    arguments: &[TypeReferenceHandle],
) -> bool {
    if !domain.target_type.is_valid() {
        return false;
    }
    let target = program
        .type_reference_table
        .unconstrained_type_reference(domain.target_type);
    domain_target_matches_carrier(program, domain, target, carrier, arguments)
}

fn domain_target_matches_carrier(
    program: &TypedTrees,
    domain: &DomainDefinition,
    target: TypeReferenceHandle,
    carrier: TypeReferenceHandle,
    arguments: &[TypeReferenceHandle],
) -> bool {
    use crate::source_state::type_identity::TypeIdentityRequest;

    if !carrier.is_valid() || !target.is_valid() {
        return false;
    }
    let binding = carrier_binding(program, domain);
    match binding {
        Some(DomainCarrierBinding::GenericType) => return true,
        Some(DomainCarrierBinding::IntegerWidth(expected_sign)) => {
            if !carrier_matches_integer_width(program, carrier, expected_sign) {
                return false;
            }
            if program
                .type_reference_table
                .unconstrained_type_reference(target)
                == target
            {
                return true;
            }
        }
        None => {}
    }
    if carrier == target && arguments.is_empty() {
        return true;
    }
    let substitutions = if arguments.is_empty() {
        Vec::new()
    } else {
        let all_params = program.domain_type_parameters(domain);
        let index_params = if binding.is_some() {
            all_params.slice(1..all_params.len())
        } else {
            all_params
        };
        index_params
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| (parameter.symbol, *argument))
            .collect::<Vec<_>>()
    };
    let target = program.type_identity_with_simultaneous_substitutions(TypeIdentityRequest {
        substitutions: &substitutions,
        ..TypeIdentityRequest::package_qualified(target)
    });
    // An additional qualification can apply to an already qualified
    // value. A qualification on the declared target is still required.
    let matches_with_underlying = |supplied, underlying| {
        program.package_qualified_type_identity(supplied) == target
            || (underlying != supplied
                && program.package_qualified_type_identity(underlying) == target)
    };
    // `LayoutStorage<T, L>` stores `T` in `L`'s layout rather than wrapping it
    // (plans.md, "Representation applications"), so its base type is `T`
    // (`RegisterStorage in Registers::Placed` qualifies `Registers`). Keep the
    // layout on the application without erasing anything else about `T`.
    let unconstrained_carrier = program
        .type_reference_table
        .unconstrained_type_reference(carrier);
    matches_with_underlying(carrier, unconstrained_carrier)
        || program
            .layout_storage_arguments(unconstrained_carrier)
            .is_some_and(|laid| {
                let underlying = program
                    .type_reference_table
                    .unconstrained_type_reference(laid.semantic_type);
                matches_with_underlying(laid.semantic_type, underlying)
            })
}

/// Nominal domains a declaration inherits from its parent and base type.
pub fn inherited_domain_applications(
    program: &TypedTrees,
    domain: &DomainDefinition,
) -> Vec<(SymbolHandle, semantic_vocabulary::SemanticDomainId)> {
    use crate::source_state::{
        operator::declared_domain_constraints, types::DomainConstraintSubject,
    };
    let mut required = Vec::new();
    if let Some(parent) = refinement_parent(program, domain) {
        required.push((parent.domain_symbol, parent.semantic_domain));
    }
    if program.contains_type_reference(domain.target_type) {
        required.extend(
            declared_domain_constraints(program, domain.target_type)
                .into_iter()
                .filter(|constraint| constraint.subject == DomainConstraintSubject::Declared)
                .map(|constraint| (constraint.symbol, constraint.semantic_id)),
        );
    }
    required
}

/// Flattens a transparent alias to its applied domains, including domains on
/// its base type even when referenced via a broader base type (deduplicated).
pub fn expanded_alias_members(
    program: &TypedTrees,
    symbol: SymbolHandle,
) -> Result<Vec<(&DomainDefinition, semantic_vocabulary::SemanticDomainId)>, &'static str> {
    use crate::source_state::{
        operator::declared_domain_constraints, types::DomainConstraintSubject,
    };
    use semantic_vocabulary::SemanticDomainId;
    enum Edge {
        Enter(SymbolHandle, SemanticDomainId),
        Finish(usize),
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Visit {
        Unseen,
        Active,
        Complete,
    }
    let root = program
        .domain_definition(symbol)
        .ok_or("domain alias without a declaration")?;
    if root.alias.is_none() {
        let identity = root.semantic_id;
        if program
            .domain_arguments_for_instance(root.symbol, identity)
            .is_none()
        {
            return Err("domain alias constituent without its complete application");
        }
        return Ok(vec![(root, identity)]);
    }
    let mut edges = vec![Edge::Enter(root.symbol, root.semantic_id)];
    let mut visited = vec![Visit::Unseen; program.domain_definitions().len()];
    let mut leaves: Vec<(&DomainDefinition, SemanticDomainId)> = Vec::new();
    while let Some(edge) = edges.pop() {
        let (symbol, identity) = match edge {
            Edge::Enter(symbol, identity) => (symbol, identity),
            Edge::Finish(position) => {
                visited[position] = Visit::Complete;
                continue;
            }
        };
        let position = program
            .domain_position_by_symbol(symbol)
            .ok_or("domain alias constituent without a resolved declaration")?;
        let definition = program.domain_definitions().at(position);
        if let Some(alias) = &definition.alias {
            match visited[position] {
                Visit::Complete => continue,
                Visit::Active => return Err("domain alias cycle"),
                Visit::Unseen => visited[position] = Visit::Active,
            }
            if alias.constituents.is_empty() {
                return Err("domain alias without a constituent");
            }
            edges.push(Edge::Finish(position));
            if program.contains_type_reference(definition.target_type) {
                edges.extend(
                    declared_domain_constraints(program, definition.target_type)
                        .into_iter()
                        .rev()
                        .filter(|constraint| {
                            constraint.subject == DomainConstraintSubject::Declared
                        })
                        .map(|constraint| Edge::Enter(constraint.symbol, constraint.semantic_id)),
                );
            }
            if let Some(parent) = refinement_parent(program, definition) {
                edges.push(Edge::Enter(parent.domain_symbol, parent.semantic_domain));
            }
            edges.extend(
                alias
                    .constituents
                    .iter()
                    .rev()
                    .map(|member| Edge::Enter(member.domain_symbol, member.semantic_domain)),
            );
            continue;
        }
        let identity = if !identity.is_valid() && definition.type_parameters.is_empty() {
            definition.semantic_id
        } else {
            identity
        };
        if program
            .domain_arguments_for_instance(symbol, identity)
            .is_none()
        {
            return Err("domain alias constituent without its complete application");
        }
        if !leaves.iter().any(|&(existing_def, existing_id)| {
            existing_def.symbol == symbol && existing_id == identity
        }) {
            leaves.push((definition, identity));
        }
    }
    Ok(leaves)
}

pub fn domain_by_symbol(program: &TypedTrees, symbol: SymbolHandle) -> Option<&DomainDefinition> {
    let position = program.domain_position_by_symbol(symbol)?;
    program.domain_definitions().get(position)
}

fn const_index_type_name(
    program: &TypedTrees,
    mut type_reference: TypeReferenceHandle,
) -> Result<String, Diagnostic> {
    use crate::source_state::types::TypeReferenceNode;
    loop {
        match program.type_reference_table.type_reference(type_reference) {
            TypeReferenceNode::Named { .. } => {
                return Ok(program
                    .primitive_type_reference(type_reference)
                    .map_or_else(
                        || program.normalized_type_identity_text(type_reference),
                        |primitive| primitive.name(),
                    ));
            }
            TypeReferenceNode::FixedArray { .. }
                if program.closed_fixed_array_length(type_reference).is_some() =>
            {
                return Ok(program.normalized_type_identity_text(type_reference));
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                type_reference = *base_type;
            }
            TypeReferenceNode::Unit => return Ok("()".to_owned()),
            _ => {
                return Err(Diagnostic::error(
                    "indexed-domain const parameter types must have canonical structural identity",
                )
                .with_refusal_kind(TypingRefusalKind::DomainIndexArgumentInvalid));
            }
        }
    }
}

fn closed_domain_argument_identity(
    program: &TypedTrees,
    argument: TypeReferenceHandle,
    expected: &str,
    substitutions: &[(SymbolHandle, IndexIdentityArgument<'_>)],
) -> Result<String, Diagnostic> {
    let reference = program.type_reference_table.type_reference(argument);
    // A literal has no declaration. Named substitutions and selected
    // constants below still have to agree with their declaration.
    if !matches!(reference, Named { symbol, .. } if symbol.is_valid())
        && let Some(value) = crate::source_state::canonical_const_argument_value(program, argument)
    {
        return canonical_domain_const_identity(&value, expected);
    }
    let Named { symbol, name } = reference else {
        if let crate::source_state::types::TypeReferenceNode::ConstExpression(expression) =
            reference
        {
            if program.expression_table.binary_node(*expression).is_some()
                && let Some(identity) =
                    crate::source_state::type_identity::normalized_const_index_expression_identity(
                        program,
                        *expression,
                    )
                && let Some(value) = integer_atom_text(&identity)
            {
                return Ok(format!("integer:{expected}:{value}"));
            }
            return Ok(format!(
                "expression:{expected}:{}",
                substituted_type_identity_text(program, argument, substitutions)?
            ));
        }
        return Err(Diagnostic::error(
            "indexed-domain arguments must be canonical const values, direct const binders, or supported open const expressions",
        )
        .with_refusal_kind(TypingRefusalKind::DomainIndexArgumentInvalid));
    };
    if let Some((_, replacement)) = substitutions.iter().find(|(binder, _)| binder == symbol) {
        return match replacement {
            IndexIdentityArgument::TypeReference(reference)
            | IndexIdentityArgument::TypeArgument(reference) => {
                closed_domain_argument_identity(program, *reference, expected, &[])
            }
            IndexIdentityArgument::Subject(subject) if subject.is_valid() => Ok(format!(
                "binder:{}:{expected}",
                program.symbols.display_path(*subject, "::")
            )),
            _ => Err(Diagnostic::error(
                "indexed-domain const argument requires a type reference or exact subject",
            )
            .with_refusal_kind(TypingRefusalKind::DomainIndexArgumentInvalid)),
        };
    }
    if let Some(value) = crate::source_state::canonical_const_declaration_value(program, *symbol) {
        if value.type_name != expected {
            return Err(Diagnostic::error(format!(
                "indexed-domain selected constant has canonical type `{}`, expected `{expected}`",
                value.type_name
            ))
            .with_refusal_kind(TypingRefusalKind::DomainIndexTypeMismatch));
        }
        if let Some(retained) =
            application_identity::const_value::CanonicalConstValue::from_atom(name.as_str())
            && retained.encoding != value.encoding
        {
            return Err(Diagnostic::error(
                "indexed-domain constant differs from its selected declaration value",
            )
            .with_refusal_kind(TypingRefusalKind::DomainIndexArgumentInvalid));
        }
        return canonical_domain_const_identity(&value, expected);
    }
    if let Some(value) =
        application_identity::const_value::CanonicalConstValue::from_atom(name.as_str())
    {
        return canonical_domain_const_identity(&value, expected);
    }
    if name.as_str().parse::<i128>().is_ok() {
        return Ok(format!("integer:{expected}:{}", name.as_str()));
    }
    if !symbol.is_valid() {
        return Err(Diagnostic::error(format!(
            "indexed-domain const argument `{name}` has no resolved declaration"
        ))
        .with_refusal_kind(TypingRefusalKind::DomainIndexUnresolved));
    }
    let declared_type = match program
        .data_type_parameter_by_symbol(*symbol)
        .map(|parameter| &parameter.kind)
    {
        Some(crate::source_state::data::TypeParameterKind::Const { type_reference }) => {
            Some(*type_reference)
        }
        Some(_) => None,
        None => program
            .const_declaration_by_symbol(*symbol)
            .map(|declaration| declaration.declared_type),
    }
    .ok_or_else(|| {
        Diagnostic::error(format!(
            "indexed-domain const argument `{name}` must name a constant or a const parameter"
        ))
        .with_refusal_kind(TypingRefusalKind::DomainIndexArgumentInvalid)
    })?;
    let actual = const_index_type_name(program, declared_type)?;
    if actual != expected {
        return Err(Diagnostic::error(format!(
            "indexed-domain const argument `{name}` has type `{actual}`, expected `{expected}`"
        ))
        .with_refusal_kind(TypingRefusalKind::DomainIndexTypeMismatch));
    }
    Ok(format!(
        "binder:{}:{expected}",
        program.symbols.display_path(*symbol, "::")
    ))
}

#[cfg(test)]
#[test]
fn a_const_domain_index_uses_its_binders_declared_carrier() {
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use symbols::{SymbolKind, SymbolNameRef};

    let mut symbols = crate::source_symbols::SymbolTableBuilder::new();
    let binder = symbols.insert_root(SymbolKind::TypeParameter, SymbolNameRef::Static("K"));
    let named_type = symbols.insert_root(SymbolKind::BuiltinType, SymbolNameRef::Static("bool"));
    let mut trees = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let carrier = trees
        .type_reference_table
        .insert(crate::source_state::types::TypeReferenceNode::Unit);
    trees.data_type_parameters.insert(TypeParameter {
        symbol: binder,
        kind: TypeParameterKind::Const {
            type_reference: carrier,
        },
        ..Default::default()
    });
    let argument = trees.type_reference_table.insert(Named {
        symbol: binder,
        name: Identifier::from("K"),
    });
    assert!(closed_domain_argument_identity(&trees, argument, "()", &[]).is_ok());
    let wrong = closed_domain_argument_identity(&trees, argument, "u8", &[]).unwrap_err();
    assert_eq!(
        wrong.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            TypingRefusalKind::DomainIndexTypeMismatch
        ))
    );
    let argument = trees.type_reference_table.insert(Named {
        symbol: named_type,
        name: Identifier::from("bool"),
    });
    let wrong = closed_domain_argument_identity(&trees, argument, "u8", &[]).unwrap_err();
    assert_eq!(
        wrong.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            TypingRefusalKind::DomainIndexArgumentInvalid
        ))
    );
}

#[cfg(test)]
#[test]
fn an_unresolved_const_index_cannot_supply_a_binder_identity() {
    let mut trees = TypedTrees::default();
    let argument = trees.type_reference_table.insert(Named {
        symbol: SymbolHandle::invalid(),
        name: Identifier::from("Missing"),
    });
    let refusal = closed_domain_argument_identity(&trees, argument, "Unit", &[]).unwrap_err();
    assert_eq!(
        refusal.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            TypingRefusalKind::DomainIndexUnresolved
        ))
    );
}

#[cfg(test)]
#[test]
fn boolean_domain_indices_use_the_same_value_in_literal_and_expression_form() {
    use crate::source_state::{expression::ExpressionNode, types::TypeReferenceNode};
    use application_identity::const_value::CanonicalConstValue;

    let mut trees = TypedTrees::default();
    for (spelling, value) in [("false", false), ("true", true)] {
        let literal = trees.type_reference_table.insert(Named {
            symbol: SymbolHandle::invalid(),
            name: Identifier::from(spelling),
        });
        let expression = trees
            .expression_table
            .insert(ExpressionNode::Boolean(value));
        let expression = trees
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(expression));
        let expected =
            canonical_domain_const_identity(&CanonicalConstValue::boolean(value), "bool").unwrap();
        for reference in [literal, expression] {
            assert_eq!(
                closed_domain_argument_identity(&trees, reference, "bool", &[]).unwrap(),
                expected
            );
            let error = closed_domain_argument_identity(&trees, reference, "u8", &[]).unwrap_err();
            assert_eq!(
                error.refusal_kind,
                Some(diagnostics::RefusalKind::Typing(
                    TypingRefusalKind::DomainIndexTypeMismatch
                ))
            );
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum ProofFact {
    Expression(crate::source_state::expression::ExpressionHandle),
    Membership(ProofMembershipFact),
    Proposition(crate::source_state::proposition::PropositionApplication),
}

impl ProofFact {
    pub fn as_expression(&self) -> Option<&crate::source_state::expression::ExpressionHandle> {
        let ProofFact::Expression(expression) = self else {
            return None;
        };
        Some(expression)
    }

    pub fn as_membership(&self) -> Option<&ProofMembershipFact> {
        let ProofFact::Membership(membership) = self else {
            return None;
        };
        Some(membership)
    }
}

impl Default for ProofFact {
    fn default() -> Self {
        Self::Expression(crate::source_state::expression::ExpressionHandle::invalid())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct ProofMembershipFact {
    pub value: crate::source_state::expression::ExpressionHandle,
    pub domain: HandleSpan<Identifier>,
    pub domain_symbol: SymbolHandle,
    pub domain_arguments: HandleSpan<TypeReferenceHandle>,
    pub semantic_domain: semantic_vocabulary::SemanticDomainId,
    pub authored_domain_selection:
        Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
}

impl Default for ProofMembershipFact {
    fn default() -> Self {
        Self {
            value: crate::source_state::expression::ExpressionHandle::invalid(),
            domain: HandleSpan::empty(),
            domain_symbol: SymbolHandle::invalid(),
            domain_arguments: HandleSpan::empty(),
            semantic_domain: semantic_vocabulary::SemanticDomainId::NULL,
            authored_domain_selection: None,
        }
    }
}

pub fn domain_subject_reference(
    program: &TypedTrees,
    domain: &DomainDefinition,
    expression: crate::source_state::expression::ExpressionHandle,
) -> bool {
    if !domain.subject_symbol.is_valid()
        || !program.expression_table.expression_is_valid(expression)
    {
        return false;
    }
    let crate::source_state::expression::ExpressionNode::Name(path) =
        program.expression_table.expression(expression)
    else {
        return false;
    };
    if path.symbol != domain.subject_symbol
        || path.head_symbol != domain.subject_symbol
        || path.members.count() != 1
        || program
            .expression_table
            .name_path_member_symbols(path.member_symbols)
            != [domain.subject_symbol]
    {
        return false;
    }
    let subject = program.symbols.get(domain.subject_symbol);
    if subject.kind != symbols::SymbolKind::Parameter {
        return false;
    }
    if subject.parent == domain.symbol {
        return true;
    }
    program
        .domain_application(domain.symbol, domain.semantic_id)
        .is_some_and(|application| {
            application
                .theory
                .as_ref()
                .and_then(|theory| theory.as_ref().ok())
                .is_some_and(|theory| theory.subject_symbol == domain.subject_symbol)
                && program
                    .domain_definition(domain.symbol)
                    .is_some_and(|declared| {
                        program.symbols.authored_origin(domain.subject_symbol)
                            == declared.subject_symbol
                    })
        })
}

pub fn subject_membership_facts<'a>(
    program: &'a TypedTrees,
    domain: &'a DomainDefinition,
) -> impl Iterator<Item = &'a ProofMembershipFact> + 'a {
    program
        .proof_facts(domain)
        .iter()
        .filter_map(|fact| match fact {
            ProofFact::Membership(membership) => {
                domain_subject_reference(program, domain, membership.value).then_some(membership)
            }
            _ => None,
        })
}

/// The parent in a written refinement path, at the membership application
/// retained for this declaration's own subject.
pub fn refinement_parent<'a>(
    program: &'a TypedTrees,
    domain: &'a DomainDefinition,
) -> Option<&'a ProofMembershipFact> {
    let (parent, _) = domain.name.as_str().rsplit_once("::")?;
    subject_membership_facts(program, domain).find(|membership| {
        program
            .domain_definition(membership.domain_symbol)
            .is_some_and(|declaration| declaration.name.as_str() == parent)
    })
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct CleanupSelection {
    pub application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub authorization: Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
    pub subject: TypeReferenceHandle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct AppliedDataCleanupSelection {
    pub declaration: SymbolHandle,
    pub selection: CleanupSelection,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AppliedDomainApplication {
    pub declaration: SymbolHandle,
    pub identity: semantic_vocabulary::SemanticDomainId,
    /// Full parameter list for this declaration, including any generic base type.
    pub arguments: Vec<TypeReferenceHandle>,
    /// True when no free value or type binders remain in this application.
    pub is_closed: bool,
    /// Prepared domain theory (`None` while pending; `Some(Err(..))` records a
    /// preparation failure on this application rather than an empty predicate).
    pub theory: Option<Result<DomainDefinition, String>>,
}

type DomainApplicationIndex = crate::declaration_tables_and_index::flat_handle_index::FlatKeyMap<
    (SymbolHandle, semantic_vocabulary::SemanticDomainId),
    usize,
>;

/// Keeps rows in preparation order; the lookup map is rebuilt on load and
/// never serialized as a second source of truth.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AppliedDomainApplications {
    rows: arena::RetainedRows<AppliedDomainApplication>,
    by_application: Option<std::sync::Arc<DomainApplicationIndex>>,
}

impl AppliedDomainApplications {
    pub fn iter(&self) -> arena::RetainedRowsIter<'_, AppliedDomainApplication> {
        self.rows.iter()
    }

    pub fn get(&self, position: usize) -> Option<&AppliedDomainApplication> {
        self.rows.get(position)
    }

    pub(crate) fn find(
        &self,
        declaration: SymbolHandle,
        identity: semantic_vocabulary::SemanticDomainId,
    ) -> Option<&AppliedDomainApplication> {
        self.by_application
            .as_ref()?
            .get(&(declaration, identity))
            .and_then(|position| self.rows.get(*position))
    }

    pub(crate) fn insert(&mut self, application: AppliedDomainApplication) -> bool {
        let key = (application.declaration, application.identity);
        if self
            .by_application
            .as_ref()
            .is_some_and(|index| index.get(&key).is_some())
        {
            return false;
        }
        let index = self
            .by_application
            .get_or_insert_with(|| std::sync::Arc::new(DomainApplicationIndex::new()));
        std::sync::Arc::make_mut(index).insert(key, self.rows.len());
        self.rows.push(application);
        true
    }

    pub fn set_theory(&mut self, position: usize, theory: Result<DomainDefinition, String>) {
        self.rows[position].theory = Some(theory);
    }
}

impl record_storage::Record for AppliedDomainApplications {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.rows.write(output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let rows = arena::RetainedRows::<AppliedDomainApplication>::read(input)?;
        if rows.is_empty() {
            return Ok(Self {
                rows,
                by_application: None,
            });
        }
        let entry_allocation = rows
            .len()
            .checked_mul(std::mem::size_of::<(
                (SymbolHandle, semantic_vocabulary::SemanticDomainId),
                usize,
            )>())
            .ok_or_else(|| input.error("domain application index allocation overflow"))?;
        let bucket_capacity = rows
            .len()
            .saturating_mul(10)
            .div_ceil(7)
            .max(8)
            .next_power_of_two();
        let bucket_allocation = bucket_capacity
            .checked_mul(std::mem::size_of::<u32>())
            .ok_or_else(|| input.error("domain application bucket allocation overflow"))?;
        let owner = record_storage::shared_allocation_bytes(std::alloc::Layout::new::<
            DomainApplicationIndex,
        >())
        .ok_or_else(|| input.error("domain application index owner allocation overflow"))?;
        input.allocate(
            entry_allocation
                .checked_add(bucket_allocation)
                .and_then(|bytes| bytes.checked_add(owner))
                .ok_or_else(|| input.error("domain application index allocation overflow"))?,
        )?;
        let mut by_application = DomainApplicationIndex::new();
        by_application.reserve(rows.len());
        for (position, row) in rows.iter().enumerate() {
            if by_application
                .insert((row.declaration, row.identity), position)
                .is_some()
            {
                return Err(input.error("duplicate exact domain application"));
            }
        }
        Ok(Self {
            rows,
            by_application: Some(std::sync::Arc::new(by_application)),
        })
    }
}

impl TypedTrees {
    pub fn domain_application(
        &self,
        symbol: SymbolHandle,
        identity: semantic_vocabulary::SemanticDomainId,
    ) -> Option<&AppliedDomainApplication> {
        self.applied_domain_applications.find(symbol, identity)
    }

    pub fn domain_arguments_for_instance(
        &self,
        symbol: SymbolHandle,
        identity: semantic_vocabulary::SemanticDomainId,
    ) -> Option<&[TypeReferenceHandle]> {
        let declared = self.domain_definition(symbol)?;
        if self.domain_type_parameters(declared).is_empty() && declared.semantic_id == identity {
            return Some(&[]);
        }
        self.domain_application(symbol, identity)
            .map(|application| application.arguments.as_slice())
    }

    /// Join additional declarations from a later cohort without changing any
    /// projection already retained on the original domain.
    pub fn extend_retained_domain_projections(
        &mut self,
        domain: SymbolHandle,
        projections: &[SymbolHandle],
    ) -> Result<(), &'static str> {
        let position = self
            .domain_position_by_symbol(domain)
            .ok_or("content projection lost its retained declaring domain")?;
        let previous = &self.domain_definitions().at(position).content_projections;
        if !projections.starts_with(previous) {
            return Err("content projection changed a retained declaring domain's publications");
        }
        if projections.len() != previous.len() {
            self.tables
                .domain_definitions
                .get_mut(self.roots.domain_definitions.handle_at(position as u32))
                .content_projections = projections.to_vec();
        }
        Ok(())
    }

    pub fn domain_definition_for_instance(
        &self,
        symbol: SymbolHandle,
        identity: semantic_vocabulary::SemanticDomainId,
    ) -> Option<&DomainDefinition> {
        let declared = self.domain_definition(symbol)?;
        if self.domain_type_parameters(declared).is_empty() && declared.semantic_id == identity {
            return Some(declared);
        }
        self.domain_application(symbol, identity)
            .and_then(|application| application.theory.as_ref()?.as_ref().ok())
    }
}

pub fn index_argument_is_closed(
    program: &TypedTrees,
    reference: crate::source_state::types::TypeReferenceHandle,
) -> bool {
    index_argument_is_closed_with_substitutions(program, reference, &[])
}

struct StaticArgumentClosure<'a> {
    program: &'a TypedTrees,
    substitutions: &'a [(
        symbols::SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )],
    scope_starts: &'a [usize],
    rigid_parameters: &'a [symbols::SymbolHandle],
    types: crate::storage::HandleSet<crate::source_state::types::TypeReferenceNode>,
    expressions: crate::storage::HandleSet<crate::source_state::expression::ExpressionNode>,
    open: bool,
}
impl Extend<symbols::SymbolHandle> for StaticArgumentClosure<'_> {
    fn extend<T: IntoIterator<Item = symbols::SymbolHandle>>(&mut self, symbols: T) {
        if self.open {
            return;
        }
        for symbol in symbols {
            if !symbol.is_valid() {
                continue;
            }
            if !self.program.symbols.symbols().nodes().is_valid(symbol) {
                self.open = true;
                return;
            }
            let binding = if self.substitutions.is_empty() {
                None
            } else {
                let matches = |(_, (formal, _)): &(
                    usize,
                    &(
                        symbols::SymbolHandle,
                        crate::source_state::types::TypeReferenceHandle,
                    ),
                )| *formal == symbol;
                // The original unscoped query substitutes one simultaneous
                // tuple. An applied scope reads an actual before its own
                // tuple, retaining the caller's preceding arguments.
                if self.scope_starts.is_empty() {
                    self.substitutions.iter().enumerate().find(matches)
                } else {
                    self.substitutions.iter().enumerate().rev().find(matches)
                }
            };
            if let Some((position, (_, actual))) = binding {
                let (substitutions, starts) = match self
                    .scope_starts
                    .partition_point(|start| *start <= position)
                    .checked_sub(1)
                {
                    Some(frame) => (
                        &self.substitutions[..self.scope_starts[frame]],
                        &self.scope_starts[..frame],
                    ),
                    None => (&[][..], &[][..]),
                };
                if !index_argument_is_in_scope(
                    self.program,
                    *actual,
                    substitutions,
                    starts,
                    self.rigid_parameters,
                ) {
                    self.open = true;
                    return;
                }
            } else {
                let kind = self.program.symbols.get(symbol).kind;
                let opens = match kind {
                    symbols::SymbolKind::TypeParameter | symbols::SymbolKind::MachineParameter => {
                        !self.rigid_parameters.contains(&symbol)
                    }
                    symbols::SymbolKind::ConformanceParameter
                    | symbols::SymbolKind::PropositionParameter
                    | symbols::SymbolKind::Parameter
                    | symbols::SymbolKind::Local => true,
                    _ => false,
                };
                if opens {
                    self.open = true;
                    return;
                }
            }
        }
    }
}
impl crate::source_state::references::TypedReferences for StaticArgumentClosure<'_> {
    fn type_reference(
        &mut self,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> bool {
        if self.open {
            return false;
        }
        if !self.program.contains_type_reference(reference) {
            self.open = true;
            return false;
        }
        self.types.insert(reference)
    }
    fn expression(
        &mut self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> bool {
        if self.open {
            return false;
        }
        if !self
            .program
            .expression_table
            .expression_is_valid(expression)
        {
            self.open = true;
            return false;
        }
        self.expressions.insert(expression)
    }
}

/// Callable operands close under the same declaration-based test as type
/// indices, including every nested static application argument.
pub fn static_argument_is_closed(
    program: &TypedTrees,
    argument: &crate::source_state::expression::StaticMachineArgument,
) -> bool {
    let mut closure = StaticArgumentClosure {
        program,
        substitutions: &[],
        scope_starts: &[],
        rigid_parameters: &[],
        types: Default::default(),
        expressions: Default::default(),
        open: false,
    };
    crate::source_state::references::visit_static_argument(program, &mut closure, argument);
    !closure.open
}

pub fn index_argument_is_closed_with_substitutions(
    program: &TypedTrees,
    reference: crate::source_state::types::TypeReferenceHandle,
    substitutions: &[(
        symbols::SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )],
) -> bool {
    index_argument_is_in_scope(program, reference, substitutions, &[], &[])
}

/// Checks that every free input is bound in the supplied generic scope;
/// verifies type-argument availability only, not layout or access rights.
pub fn index_argument_is_in_scope(
    program: &TypedTrees,
    reference: crate::source_state::types::TypeReferenceHandle,
    substitutions: &[(
        symbols::SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )],
    scope_starts: &[usize],
    rigid_parameters: &[symbols::SymbolHandle],
) -> bool {
    if !program.contains_type_reference(reference)
        || scope_starts.first().is_some_and(|start| *start != 0)
        || scope_starts
            .last()
            .is_some_and(|start| *start > substitutions.len())
        || scope_starts.windows(2).any(|pair| pair[0] > pair[1])
    {
        return false;
    }
    let mut closure = StaticArgumentClosure {
        program,
        substitutions,
        scope_starts,
        rigid_parameters,
        types: Default::default(),
        expressions: Default::default(),
        open: false,
    };
    crate::source_state::references::visit_type_reference(program, &mut closure, reference);
    !closure.open
}

fn integer_atom_text(identity: &str) -> Option<&str> {
    let value = identity.strip_prefix("integer(")?.strip_suffix(')')?;
    let digits = value.strip_prefix('-').unwrap_or(value);
    (!digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit())).then_some(value)
}

fn canonical_domain_const_identity(
    value: &application_identity::const_value::CanonicalConstValue,
    expected: &str,
) -> Result<String, Diagnostic> {
    if value.type_name != expected {
        return Err(Diagnostic::error(format!(
            "indexed-domain argument has canonical type `{}`, expected `{expected}`",
            value.type_name
        ))
        .with_refusal_kind(TypingRefusalKind::DomainIndexTypeMismatch));
    }
    if let Some(application_identity::const_value::DecodedCanonicalConstValue::Integer {
        value,
        ..
    }) = value.decode_encoding()
    {
        return Ok(format!("integer:{expected}:{value}"));
    }
    Ok(format!(
        "const:{expected}:{}:{}",
        value.encoding.len(),
        value.encoding
    ))
}
