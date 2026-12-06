/*
Keep carrier conversion separate from changes to a value's qualification.
Domain-only casts preserve the same value and carrier, with shared accounting
for executable expressions and contract terms. Adding a domain owes its issuer
and predicate checks. Removal keeps ownership and cannot erase access, cleanup
or borrowed restoration obligations.

Carrier casts start with an unqualified operand and perform an exact scalar
conversion before adding a policy. Float widening uses the authenticated Core
conversion whose entire input format is exactly representable in its result.
Collection recasts retain their written reference type and use collection-view
formation. Other storage recasts require an explicit reference formation.
*/

use crate::qualifications::explain_policy_refusal;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, TableCastExpression};
use crate::source_state::types::TypeReferenceNode;
use language_core::ReferenceAccess;
use semantic_vocabulary::{MachineId, ScalarType};
use terminal_check_tables::{Checked, Construct};

use crate::body::{
    DomainInstance, DomainSet, Expression, ExpressionKind, Policy, Qualification, ValueType,
};
use crate::read::{Program, Slot};
use crate::{SourceOrigin, reject};

fn foreign(id: MachineId, what: impl Into<String>) -> terminal_check_tables::Refusal {
    terminal_check_tables::Refusal {
        reason: terminal_check_tables::RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(id, Construct::Machine),
        source_span: None,
        detail: what.into(),
        obligation: None,
    }
}

#[derive(Clone, Copy)]
pub(in crate::read) enum CastContext<'a> {
    Body(&'a [Slot]),
    Clause,
}

pub(in crate::read) struct DomainCast {
    pub(in crate::read) value: ExpressionHandle,
    pub(in crate::read) input: ValueType,
    pub(in crate::read) result: ValueType,
    added: DomainSet,
    tests: Vec<(Expression, DomainInstance)>,
    pub(in crate::read) removed: Vec<(DomainInstance, SourceOrigin)>,
    slice_element: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SliceElementCarrier {
    Scalar(ScalarType),
    Record(semantic_vocabulary::StructuralTypeId),
}

#[derive(Clone, Copy)]
struct SliceViewParts {
    element_carrier: SliceElementCarrier,
    element_qualification: Qualification,
    slice_qualification: Qualification,
    access: Option<terminal_psi::StructuralAccess>,
}

impl Program<'_> {
    pub(in crate::read) fn cast(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        cast: &TableCastExpression,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        if let Some(entry) = cast.form.entry() {
            return self.domain_entry(id, slots, handle, cast, entry, source);
        }
        if let Some(access) = cast.form.recast_access() {
            // A view of `N` elements casts directly to `@mutable [T; N]` over
            // the same backing without deferred setup. Other exclusive
            // collection re-views need setup/handback evidence; stage 06 checks
            // sized exclusive value recasts for layout and two-way validity.
            let fixed_window = access == ReferenceAccess::Mutable
                && self
                    .typed
                    .type_reference_table
                    .contains_type_reference(cast.target_type)
                && matches!(
                    self.typed
                        .type_reference_table
                        .type_reference(cast.target_type),
                    TypeReferenceNode::FixedArray { .. }
                );
            let reference = self
                .typed
                .expression_table
                .constructed_value_type_reference(handle);
            if !self
                .typed
                .type_reference_table
                .contains_type_reference(reference)
            {
                return Err(foreign(id, "storage view outside reference formation"));
            }
            let TypeReferenceNode::Reference {
                referee,
                access: retained,
                ..
            } = *self.typed.type_reference_table.type_reference(reference)
            else {
                return Err(foreign(
                    id,
                    "storage view differs from its retained reference type",
                ));
            };
            let same_referee = referee == cast.target_type
                || (self.typed.normalized_type_identity(referee).is_valid()
                    && self.typed.normalized_type_identity(referee)
                        == self.typed.normalized_type_identity(cast.target_type))
                || matches!(
                    (
                        self.value_type(id, referee),
                        self.value_type(id, cast.target_type),
                    ),
                    (Ok(left), Ok(right)) if left == right
                );
            if retained != access || !same_referee {
                return Err(foreign(
                    id,
                    "storage view differs from its retained reference type",
                ));
            }
            if let Some(view) = self.view_type(id, reference)? {
                if access != ReferenceAccess::Shared {
                    return Err(reject(
                        id,
                        source,
                        "exclusive storage view without establishment and handback evidence",
                    ));
                }
                return self.collection_recast(id, slots, cast, reference, view, source);
            }
            let expected = self.value_type(id, reference)?;
            if let Some(fixed) = self.view_fixed_array(id, slots, cast, expected, source)? {
                return Ok(fixed);
            }
            if let Some(window) = self.window_recast(id, slots, cast, expected, source)? {
                return Ok(window);
            }
            if fixed_window {
                return Err(reject(
                    id,
                    source,
                    "exclusive storage view without establishment and handback evidence",
                ));
            }
            return self.borrow_value(id, slots, handle, expected, source);
        }
        if cast.semantic_domain_symbol.is_valid() || !cast.semantic_domain.is_empty() {
            return Err(reject(id, source, "cast naming a domain"));
        }
        // A represented scalar conversion carries its target and policy separately.
        use numerics::arithmetic::ArithmeticDomain;
        let named = Policy::of_domain(cast.domain);
        let target_type = self.value_type(id, cast.target_type)?;
        let quotient = self
            .quotient_of(target_type)
            .filter(|_| self.mathematical)
            .map(|row| (ValueType::record(row.carrier), Some(row.record)))
            .or_else(|| {
                self.executable_quotient_of(target_type)
                    .map(|row| (row.carrier, None))
            });
        if named.is_none()
            && let Some((carrier, mathematical)) = quotient
        {
            if cast.result_type.is_valid() && self.value_type(id, cast.result_type)? != target_type
            {
                return Err(foreign(id, "cast result type"));
            }
            let operand = self.expression(id, slots, cast.value, Some(carrier))?;
            if operand.result != Some(carrier) {
                return Err(reject(
                    id,
                    source,
                    "this quotient cast's operand does not match the quotient's declared carrier",
                ));
            }
            let kind = match mathematical {
                Some(record) => ExpressionKind::Applied {
                    head: crate::body::AppliedHead::Project(record),
                    machines: Vec::new(),
                    arguments: vec![operand],
                },
                None => ExpressionKind::Record {
                    mutable_omission: None,
                    package_witnesses: Vec::new(),
                    fields: vec![(0, operand)],
                    erased: Vec::new(),
                },
            };
            return Ok(Expression {
                call_context: None,
                kind,
                result: Some(target_type),
                source,
            });
        }
        let target = match (target_type, named) {
            (
                ValueType::Scalar(carrier @ ScalarType::Integer(integer), Qualification::NONE),
                Some(policy),
            ) if !integer.is_unbounded() => {
                ValueType::Scalar(carrier, Qualification::of_policy(policy))
            }
            (target @ ValueType::Scalar(..), None) => target,
            (ValueType::Scalar(..), Some(_)) => {
                return Err(reject(
                    id,
                    source,
                    "this cast names an arithmetic policy for a type that cannot carry one: \
                     arithmetic policies apply only to fixed-width integers",
                ));
            }
            (ValueType::Record(_, _, _) | ValueType::Rigid(_), _) => {
                if named.is_none()
                    && let Ok(operand) = self.expression(id, slots, cast.value, None)
                    && let Some(source_type) = operand.result
                    && !source_type.qualification().is_none()
                {
                    return Err(reject(
                        id,
                        source,
                        format!(
                            "this cast names a carrier and its operand's type carries {}: the \
                             operand of a carrier cast carries no domain, so each domain is \
                             removed by name first (`value as -D as T`)",
                            self.domains_named(source_type.qualification()),
                        ),
                    ));
                }
                return Err(reject(
                    id,
                    source,
                    "this carrier cast targets a non-scalar type: carrier casts convert between \
                     exact scalar carriers or construct a quotient",
                ));
            }
        };
        if cast.result_type.is_valid() && self.value_type(id, cast.result_type)? != target {
            return Err(foreign(id, "cast result type"));
        }
        // Explicit target types supply the landing type for anonymous numeric
        // operands, including the base-type step before a named domain.
        let landing = target
            .scalar()
            .filter(|_| self.wholly_anonymous(cast.value));
        let operand = match landing {
            // `as` to a computational integer type lands the complete
            // anonymous operand, fractional intermediates included.
            Some(integer @ ScalarType::Integer(_))
                if !matches!(
                    self.typed.expression_table.expression(cast.value),
                    crate::source_state::expression::ExpressionNode::Integer(_)
                ) =>
            {
                let (kind, integer, operators) = self.anonymous_expression_value(
                    id,
                    cast.value,
                    Some(integer),
                    crate::read::types::AnonymousLanding::ExplicitAs,
                )?;
                let owner = self.machine_symbol(id)?;
                self.complete_anonymous_operators(id, owner, &operators)?;
                Expression {
                    call_context: None,
                    kind,
                    result: Some(ValueType::plain(ScalarType::Integer(integer))),
                    source: SourceOrigin::of(self.typed.expression_table.source_span(cast.value)),
                }
            }
            _ => self.expression(id, slots, cast.value, landing.map(ValueType::plain))?,
        };
        let source_type = match operand.result {
            Some(source_type @ ValueType::Scalar(..)) => source_type,
            Some(ValueType::Record(_, _, _) | ValueType::Rigid(_)) | None => {
                return Err(reject(
                    id,
                    source,
                    "this carrier cast's operand is not a scalar: carrier casts convert scalar \
                     values",
                ));
            }
        };
        // domains.md, "Carrier casts": "The operand of a carrier cast must
        // carry no domain" and "Rejected: each of these changes the carrier of
        // a qualified value". Declared domains change only via `domain_entry`.
        if !source_type.qualification().is_none() {
            return Err(reject(
                id,
                source,
                format!(
                    "this cast names a carrier and its operand's type carries {}: the operand \
                     of a carrier cast carries no domain, so each domain is removed by name \
                     first (`value as -D as T`)",
                    self.domains_named(source_type.qualification()),
                ),
            ));
        }
        if !target.qualification().domains.is_empty() {
            return Err(reject(
                id,
                source,
                format!(
                    "this carrier cast targets a type carrying {}: carrier cast targets cannot \
                     spell a declared domain, so convert the carrier first and add the domain \
                     explicitly (`(value as T) as +D`)",
                    self.domains_named(target.qualification()),
                ),
            ));
        }
        // Convert the base type first: identical types are a no-op; distinct
        // types use the exact conversion before applying any policy ("`plain as
        // i64 +Km` abbreviates `(plain as i64) as +Km`"). Policies never
        // truncate or clamp ("`as` never calls user code, rounds, saturates, traps").
        let converted = if matches!(
            (source_type.scalar(), target.scalar()),
            (Some(from), Some(to)) if from == to
        ) {
            operand
        } else if let (Some(ScalarType::Boolean), Some(ScalarType::Integer(to))) =
            (source_type.scalar(), target.scalar())
        {
            if to.is_address() {
                return Err(reject(id, source, "cast to or from an address"));
            }
            let result = Some(ValueType::plain(ScalarType::Integer(to)));
            let integer = |value| Expression {
                call_context: None,
                kind: ExpressionKind::Integer(value),
                result,
                source,
            };
            Expression {
                call_context: None,
                kind: ExpressionKind::Match {
                    subjects: Vec::new(),
                    arms: vec![(crate::body::Selector::Guard(operand), integer(to.one()))],
                    default: Some(Box::new(integer(to.zero()))),
                },
                result,
                source,
            }
        } else if let (Some(ScalarType::IeeeFloat(from)), Some(ScalarType::IeeeFloat(to))) =
            (source_type.scalar(), target.scalar())
        {
            use numerics::intrinsics::NumericIntrinsic;
            use numerics::intrinsics::NumericType;
            let numeric = |format| match format {
                semantic_vocabulary::IeeeFloatFormat::Binary32 => NumericType::F32,
                semantic_vocabulary::IeeeFloatFormat::Binary64 => NumericType::F64,
            };
            let operand = if from.can_exactly_widen_to(to) {
                operand
            } else {
                // This check refers only to the source value before conversion.
                // An existing fact must prove the roundtrip; the goal cannot prove itself.
                let source_term = semantic_vocabulary::ScalarTerm::value(
                    semantic_vocabulary::ValueId::new(1).expect("fixed predicate formal"),
                    ScalarType::IeeeFloat(from),
                );
                let clause = semantic_vocabulary::ClauseIdentity::float_conversion_roundtrip(
                    source_term,
                    to,
                )
                .map_err(|detail| foreign(id, detail))?;
                Expression {
                    result: operand.result,
                    kind: ExpressionKind::Establish {
                        operand: Box::new(operand),
                        clauses: vec![semantic_vocabulary::Proposition::DeclarationIdentity(clause)],
                        const_values: Vec::new(),
                        stated: terminal_check_tables::program::EstablishedCondition::ExactRepresentation(
                            format!(
                                "the float value is exactly representable in {}",
                                match to {
                                    semantic_vocabulary::IeeeFloatFormat::Binary32 => "f32",
                                    semantic_vocabulary::IeeeFloatFormat::Binary64 => "f64",
                                }
                            ),
                        ),
                    },
                    call_context: None,
                    source,
                }
            };
            self.exact_numeric_conversion(
                id,
                NumericIntrinsic::Conversion {
                    source: numeric(from),
                    target: numeric(to),
                    domain: ArithmeticDomain::Exact,
                },
                operand,
                handle,
            )?
        } else if let (Some(ScalarType::IeeeFloat(from)), Some(ScalarType::Integer(to))) =
            (source_type.scalar(), target.scalar())
        {
            use numerics::intrinsics::NumericIntrinsic;
            use numerics::intrinsics::NumericType;
            let carrier = semantic_vocabulary::fixed_integer_type(to)
                .map_err(|detail| reject(id, source, detail))?;
            let source_term = semantic_vocabulary::ScalarTerm::value(
                semantic_vocabulary::ValueId::new(1).expect("fixed predicate formal"),
                ScalarType::IeeeFloat(from),
            );
            let operand = Expression {
                result: operand.result,
                kind: ExpressionKind::Establish {
                    operand: Box::new(operand),
                    clauses: vec![semantic_vocabulary::Proposition::IeeeFloatIntegerExact {
                        source: source_term,
                        target: to,
                    }],
                    const_values: Vec::new(),
                    stated:
                        terminal_check_tables::program::EstablishedCondition::ExactRepresentation(
                            format!("the float value is exactly representable in {carrier}"),
                        ),
                },
                call_context: None,
                source,
            };
            self.exact_numeric_conversion(
                id,
                NumericIntrinsic::Conversion {
                    source: match from {
                        semantic_vocabulary::IeeeFloatFormat::Binary32 => NumericType::F32,
                        semantic_vocabulary::IeeeFloatFormat::Binary64 => NumericType::F64,
                    },
                    target: NumericType::Integer(carrier),
                    domain: ArithmeticDomain::Exact,
                },
                operand,
                handle,
            )?
        } else if let (Some(ScalarType::Integer(from)), Some(ScalarType::IeeeFloat(to))) =
            (source_type.scalar(), target.scalar())
        {
            use numerics::intrinsics::NumericIntrinsic;
            use numerics::intrinsics::NumericType;
            let carrier = semantic_vocabulary::fixed_integer_type(from)
                .map_err(|detail| reject(id, source, detail))?;
            let source_term = semantic_vocabulary::ScalarTerm::value(
                semantic_vocabulary::ValueId::new(1).expect("fixed predicate formal"),
                ScalarType::Integer(from),
            );
            let operand = Expression {
                result: operand.result,
                kind: ExpressionKind::Establish {
                    operand: Box::new(operand),
                    clauses: vec![semantic_vocabulary::Proposition::IntegerIeeeFloatExact {
                        source: source_term,
                        target: to,
                    }],
                    const_values: Vec::new(),
                    stated:
                        terminal_check_tables::program::EstablishedCondition::ExactRepresentation(
                            format!(
                                "the integer value is exactly representable in {}",
                                match to {
                                    semantic_vocabulary::IeeeFloatFormat::Binary32 => "f32",
                                    semantic_vocabulary::IeeeFloatFormat::Binary64 => "f64",
                                }
                            ),
                        ),
                },
                call_context: None,
                source,
            };
            self.exact_numeric_conversion(
                id,
                NumericIntrinsic::Conversion {
                    source: NumericType::Integer(carrier),
                    target: match to {
                        semantic_vocabulary::IeeeFloatFormat::Binary32 => NumericType::F32,
                        semantic_vocabulary::IeeeFloatFormat::Binary64 => NumericType::F64,
                    },
                    domain: ArithmeticDomain::Exact,
                },
                operand,
                handle,
            )?
        } else {
            let (Some(ScalarType::Integer(from)), Some(carrier @ ScalarType::Integer(to))) =
                (source_type.scalar(), target.scalar())
            else {
                return Err(reject(
                    id,
                    source,
                    "this carrier cast has no exact conversion between its operand and target \
                     scalar types",
                ));
            };
            if !from.can_widen_to(to) && !from.can_exact_cast_to(to) {
                return Err(reject(
                    id,
                    source,
                    "this carrier cast has no exact conversion between its operand and target \
                     scalar types",
                ));
            }
            Expression {
                call_context: None,
                kind: ExpressionKind::Cast(Box::new(operand)),
                result: Some(ValueType::Scalar(carrier, Qualification::NONE)),
                source,
            }
        };
        // Then the policy. Adding or removing one keeps the value:
        // numeric_values.md, "Adding and removing a policy domain ...
        // change future operations, not existing payloads".
        if converted.result == Some(target) {
            return Ok(converted);
        }
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Requalify(Box::new(converted)),
            result: Some(target),
            source,
        })
    }

    /// Cast formation establishes exactness before this call. Publication and
    /// lowering retain the canonical operation's complete equation, source
    /// identity and target controls, just as for an ordinary numeric call.
    fn exact_numeric_conversion(
        &mut self,
        id: MachineId,
        meaning: numerics::intrinsics::NumericIntrinsic,
        operand: Expression,
        handle: ExpressionHandle,
    ) -> Checked<Expression> {
        let span = self.typed.expression_table.source_span(handle);
        let source = self.authored_node(
            id,
            crate::source_state::SourceNode::Expression(handle),
            span,
        )?;
        let unavailable = |detail| foreign(id, detail);
        let declaration = terminal_semantics::numeric_primitives::declaration_path(meaning)
            .map_err(unavailable)?;
        let target = self.typed.symbols
            .find_top_level_by_name_and_kinds_from_source_matching(
                &declaration,
                &[symbols::SymbolKind::Machine, symbols::SymbolKind::Operator],
                source.span().unwrap_or_default(),
                |symbol| {
                    self.typed.symbols.sealed_intrinsic(symbol)
                        == Some(language_core::sealed_intrinsics::SealedIntrinsic::FloatOperationRequirement)
                        && self.typed.numeric_intrinsic_execution(symbol) == Some(meaning)
                },
            ).ok_or_else(|| unavailable("exact carrier conversion has no canonical declaration"))?;
        let boundary = self.boundary_declaration(id, target)?;
        let signature = self
            .boundaries
            .signature(boundary)
            .ok_or_else(|| unavailable("exact carrier conversion lost its signature"))?;
        if signature.parameters.len() != 1
            || operand.result != signature.parameters.first().copied()
        {
            return Err(unavailable(
                "exact carrier conversion changes its operand format",
            ));
        }
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Call {
                callee: crate::body::CallTarget::Boundary {
                    boundary,
                    installed_interrupt: None,
                },
                required_contract: None,
                static_reach_binding: None,
                static_reach_arguments: Vec::new(),
                forwarded_binders: Vec::new(),
                proof_arguments: Vec::new(),
                arguments: vec![operand],
                designated: None,
            },
            result: signature.result,
            source,
        })
    }
}

impl Program<'_> {
    /// Interpret the source value once. All entries of this cast share one
    /// result and one proof site, including entries written in reverse order.
    fn domain_entry(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        cast: &TableCastExpression,
        entry: language_core::cast_form::CastEntry,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let elision =
            std::mem::replace(&mut self.elision, crate::read::regions::Elision::Variables);
        let run = self.read_domain_cast(id, CastContext::Body(slots), handle, cast, entry);
        self.elision = elision;
        let DomainCast {
            value,
            input,
            mut result,
            added,
            tests,
            removed,
            slice_element,
        } = run?;
        let landing =
            if self.reference_referent(id, result)?.is_some() || self.is_borrowed_view(result) {
                Some(input)
            } else if self.wholly_anonymous(value) {
                result.scalar().map(ValueType::plain)
            } else if matches!(
                self.node(id, value)?,
                ExpressionNode::String(_)
                    | ExpressionNode::ArrayLiteral(_)
                    | ExpressionNode::StructLiteral(_)
            ) {
                // A literal builds its bare base type at the cast's inferred regions;
                // borrowed fields must still fit those regions.
                result.qualified(Qualification::NONE)
            } else {
                None
            };
        let operand = self
            .expression(id, slots, value, landing)?
            .with_membership_tests(tests.into_iter().rev());
        let unavailable = |what| foreign(id, what);
        let actual = operand
            .result
            .ok_or_else(|| reject(id, source, "a domain cast cannot qualify a Unit value"))?;
        let slice_formal_match = slice_element
            && self
                .slice_view_parts(id, actual)?
                .zip(self.slice_view_parts(id, input)?)
                .is_some_and(|(actual_parts, input_parts)| {
                    actual_parts.access.is_none()
                        && input_parts.access == Some(terminal_psi::StructuralAccess::MutableBorrow)
                        && actual_parts.element_carrier == input_parts.element_carrier
                        && actual_parts.element_qualification == input_parts.element_qualification
                        && actual_parts.slice_qualification == input_parts.slice_qualification
                });
        if actual.erased() != input.erased() && !slice_formal_match {
            return Err(unavailable(
                "domain cast does not account for the operand's qualifications",
            ));
        }
        // A cast preserves the operand's regions, including a literal's
        // lifetime selected at use. Only its displayed domains change.
        if let (ValueType::Record(row, qualification, _), ValueType::Record(_, _, regions)) =
            (result, actual)
        {
            result = ValueType::Record(row, qualification, regions);
        }
        let structural_replacement =
            matches!(actual, ValueType::Record(..)) && !removed.is_empty() && !added.is_empty();
        if slice_element {
            let mut retained_elem = self
                .slice_view_parts(id, actual)?
                .ok_or_else(|| unavailable("slice element cast of a non-slice value"))?
                .element_qualification;
            for (domain, origin) in removed.into_iter().rev() {
                self.domain_removal(id, domain, actual, origin)?;
                retained_elem.domains = retained_elem
                    .domains
                    .without(domain)
                    .ok_or_else(|| unavailable("domain cast removes an absent membership"))?;
            }
            if actual == result && added.is_empty() {
                return Ok(operand);
            }
            let operand = if structural_replacement {
                let intermediate =
                    self.slice_view_with_element_qualification(id, result, retained_elem)?;
                Expression {
                    call_context: None,
                    kind: ExpressionKind::Requalify(Box::new(operand)),
                    result: Some(intermediate),
                    source,
                }
            } else {
                operand
            };
            return Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Requalify(Box::new(operand)),
                result: Some(result),
                source,
            });
        }
        let mut retained = actual.qualification();
        for (domain, origin) in removed.into_iter().rev() {
            self.domain_removal(id, domain, actual, origin)?;
            retained.domains = retained
                .domains
                .without(domain)
                .ok_or_else(|| unavailable("domain cast removes an absent membership"))?;
        }
        if actual == result && added.is_empty() {
            return Ok(operand);
        }
        // Structural changes strictly erase or strictly add on one edge.
        // The common qualifications survive both steps of a replacement.
        let operand = if structural_replacement {
            Expression {
                call_context: None,
                kind: ExpressionKind::Requalify(Box::new(operand)),
                result: actual.qualified(retained),
                source,
            }
        } else {
            operand
        };
        self.establish_domains(id, operand, result, added, source)
    }

    /// Recover the input from the signed entries and verify typing's
    /// accounting coordinates. Only the complete cast presents a new type.
    pub(in crate::read) fn read_domain_cast(
        &mut self,
        id: MachineId,
        context: CastContext<'_>,
        mut handle: ExpressionHandle,
        first_read: &TableCastExpression,
        mut entry: language_core::cast_form::CastEntry,
    ) -> Checked<DomainCast> {
        use language_core::cast_form::CastEntryKind;
        let unavailable = |what| foreign(id, what);
        let mut site = *first_read;
        if !site.result_type.is_valid() {
            return Err(unavailable("domain cast typing did not account for"));
        }
        let result = match context {
            CastContext::Body(_) => self.value_type(id, site.result_type)?,
            CastContext::Clause => self.qualified_scalar_type(id, site.result_type)?,
        };
        let slice_element = entry.slice_element;
        let mut after = result;
        let mut removed = Vec::new();
        let mut added = DomainSet::EMPTY;
        let mut tests = Vec::new();
        loop {
            let named = self.entry_domains(id, &site)?;
            let before = self.entry_input(id, &site, entry, after, named)?;
            self.domain_entry_change(id, before, after, &site, entry, named)?;
            let (input, output, after_policy) = if slice_element {
                let before_parts = self
                    .slice_view_parts(id, before)?
                    .ok_or_else(|| unavailable("slice element cast of a non-slice value"))?;
                let after_parts = self
                    .slice_view_parts(id, after)?
                    .ok_or_else(|| unavailable("slice element cast of a non-slice value"))?;
                (
                    before_parts.element_qualification.domains,
                    after_parts.element_qualification.domains,
                    after_parts.element_qualification.policy,
                )
            } else {
                (
                    before.qualification().domains,
                    after.qualification().domains,
                    after.qualification().policy,
                )
            };
            match entry.kind {
                CastEntryKind::Add => {
                    // A clause cannot assume its own assertion to establish a
                    // predicate domain or attach legacy Trapping arithmetic.
                    // Pure total policy tags (`+Wrapping`, `+Saturating`) and
                    // core policy markers carry no value predicate.
                    if matches!(context, CastContext::Clause)
                        && (output.members().any(|domain| {
                            !input.contains(domain) && !self.is_core_policy_marker(domain)
                        }) || after_policy == Some(crate::body::Policy::Trapping))
                    {
                        return Err(reject(
                            id,
                            SourceOrigin::of(self.typed.expression_table.source_span(handle)),
                            "domain establishment in a clause term",
                        ));
                    }
                    for gained in output.members().filter(|domain| !input.contains(*domain)) {
                        added = added
                            .with(gained)
                            .ok_or_else(|| unavailable("domain cast repeats an addition"))?;
                    }
                }
                CastEntryKind::Remove => {
                    let at = SourceOrigin::of(self.typed.expression_table.source_span(handle));
                    removed.extend(named.members().map(|domain| (domain, at)));
                }
                CastEntryKind::Keep => {}
            }
            if entry.first {
                return Ok(DomainCast {
                    value: site.value,
                    input: before,
                    result,
                    added,
                    tests,
                    removed,
                    slice_element,
                });
            }
            // Typing allocates nested operands before their consumers.
            if site.value.arena_index() >= handle.arena_index() {
                return Err(unavailable("domain cast lost its earlier entry"));
            }
            handle = site.value;
            let ExpressionNode::Cast(previous) = self.node(id, handle)? else {
                return Err(unavailable(
                    "domain cast lost an entry of its simultaneous run",
                ));
            };
            if let CastContext::Body(slots) = context {
                // The run is read from its outermost entry back to its
                // operand. Restore source order when wrapping that operand.
                for test in self
                    .typed
                    .expression_table
                    .executable_domain_tests(handle)
                    .iter()
                    .rev()
                {
                    if let Some(question) = self.require_membership_carrier(id, slots, *test)? {
                        tests.push(question);
                    }
                }
            }
            site = *previous;
            entry = site
                .form
                .entry()
                .ok_or_else(|| unavailable("domain cast lost its first entry"))?;
            if !site.result_type.is_valid()
                || self.cast_coordinate_type(id, site.result_type)?.erased() != before.erased()
            {
                return Err(unavailable(
                    "domain cast entries disagree on their qualifications",
                ));
            }
            after = before;
        }
    }

    /// Keeps the selected declaration for origin tracking. A transparent alias
    /// expands to its leaf domains, each with its own setup and ownership.
    fn entry_domains(&self, id: MachineId, cast: &TableCastExpression) -> Checked<DomainSet> {
        if Policy::of_domain(cast.domain).is_some() {
            return Ok(DomainSet::EMPTY);
        }
        let selected = self.supplied_domain_instance(
            id,
            DomainInstance {
                declaration: cast.semantic_domain_symbol,
                identity: cast.semantic_domain_id,
            },
        )?;
        let definition = self.domain_theory(id, selected)?;
        if definition.alias.is_none() {
            return Ok(DomainSet::EMPTY.with(selected).expect("one domain fits"));
        }
        let invalid = |reason| {
            reject(
                id,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                reason,
            )
        };
        let mut named = DomainSet::EMPTY;
        for (member, identity) in
            crate::source_state::domain::expanded_alias_members(self.typed, selected.declaration)
                .map_err(invalid)?
        {
            named = named
                .with(crate::body::DomainInstance {
                    declaration: member.symbol,
                    identity,
                })
                .ok_or_else(|| invalid("more than four declared domains"))?;
        }
        Ok(named)
    }

    fn slice_view_parts(&self, id: MachineId, value: ValueType) -> Checked<Option<SliceViewParts>> {
        let ValueType::Record(record, slice_qualification, _) = value else {
            return Ok(None);
        };
        match self.data_type(id, record)?.shape {
            crate::StorageShape::ElementView {
                element,
                qualification,
                access,
            } => {
                let (element_carrier, element_qualification) =
                    match self.data_type(id, element)?.shape {
                        crate::StorageShape::PrimitiveScalar {
                            scalar_type,
                            qualification: stored,
                        } => (
                            SliceElementCarrier::Scalar(scalar_type),
                            if stored.is_none() {
                                qualification
                            } else {
                                stored
                            },
                        ),
                        _ => (SliceElementCarrier::Record(element), qualification),
                    };
                Ok(Some(SliceViewParts {
                    element_carrier,
                    element_qualification,
                    slice_qualification,
                    access,
                }))
            }
            crate::StorageShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { access },
            ) => {
                let byte = ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        8,
                    )
                    .expect("u8 is valid"),
                );
                Ok(Some(SliceViewParts {
                    element_carrier: SliceElementCarrier::Scalar(byte),
                    element_qualification: Qualification::NONE,
                    slice_qualification,
                    access,
                }))
            }
            _ => Ok(None),
        }
    }

    fn slice_view_with_element_qualification(
        &mut self,
        id: MachineId,
        base: ValueType,
        element_qualification: Qualification,
    ) -> Checked<ValueType> {
        let ValueType::Record(record, slice_qualification, regions) = base else {
            return Err(foreign(id, "slice element cast on a non-slice type"));
        };
        let Some(parts) = self.slice_view_parts(id, base)? else {
            return Err(foreign(id, "slice element cast on a non-slice type"));
        };
        if parts.element_qualification == element_qualification {
            return Ok(base);
        }
        let (element_storage, stored_qualification) = match parts.element_carrier {
            SliceElementCarrier::Scalar(scalar) if element_qualification.policy.is_none() => (
                self.plain_scalar_storage(id, scalar)?,
                element_qualification,
            ),
            SliceElementCarrier::Scalar(scalar) => {
                let plain_ref = self.plain_scalar_reference(id, scalar)?;
                (
                    self.storage_type(
                        id,
                        plain_ref,
                        ValueType::Scalar(scalar, element_qualification),
                    )?,
                    Qualification::NONE,
                )
            }
            SliceElementCarrier::Record(element) => (element, element_qualification),
        };
        if let Some(&(_, _, _, existing)) =
            self.element_view_records
                .iter()
                .find(|&&(known_el, known_q, known_acc, _)| {
                    known_el == element_storage
                        && known_q == stored_qualification
                        && known_acc == parts.access
                })
        {
            return Ok(ValueType::Record(existing, slice_qualification, regions));
        }
        let base_record = self.data_type(id, record)?.clone();
        let base_source = self.record_source(id, record)?.clone();
        let shape = crate::StorageShape::ElementView {
            element: element_storage,
            qualification: stored_qualification,
            access: parts.access,
        };
        let new_record = crate::body::RecordType {
            shape,
            ..base_record
        };
        let new_id = self.push_record_row(new_record, base_source);
        Ok(ValueType::Record(new_id, slice_qualification, regions))
    }

    /// Recover the input of this signed entry from its retained output.
    fn entry_input(
        &mut self,
        id: MachineId,
        cast: &TableCastExpression,
        entry: language_core::cast_form::CastEntry,
        result: ValueType,
        named: DomainSet,
    ) -> Checked<ValueType> {
        use language_core::cast_form::CastEntryKind;
        let unavailable = || {
            foreign(
                id,
                "domain cast result does not account for its input domains",
            )
        };
        if entry.slice_element {
            let after_parts = self.slice_view_parts(id, result)?.ok_or_else(unavailable)?;
            if entry.kind == CastEntryKind::Add {
                let written = self.cast_coordinate_type(id, cast.target_type)?;
                let before_parts = self
                    .slice_view_parts(id, written)?
                    .ok_or_else(unavailable)?;
                if before_parts.element_carrier != after_parts.element_carrier
                    || before_parts.access != after_parts.access
                    || before_parts.slice_qualification != after_parts.slice_qualification
                {
                    return Err(unavailable());
                }
                return Ok(match (written, result) {
                    (ValueType::Record(row, qual, _), ValueType::Record(_, _, regions)) => {
                        ValueType::Record(row, qual, regions)
                    }
                    _ => return Err(unavailable()),
                });
            }
            let mut before = after_parts.element_qualification;
            if let Some(policy) = Policy::of_domain(cast.domain) {
                before.policy = match (entry.kind, before.policy) {
                    (CastEntryKind::Remove, None) => Some(policy),
                    (CastEntryKind::Keep, Some(after)) if after == policy => Some(after),
                    _ => return Err(unavailable()),
                };
            } else if entry.kind == CastEntryKind::Remove {
                for domain in named.members() {
                    before.domains = before.domains.with(domain).ok_or_else(unavailable)?;
                }
            }
            return self.slice_view_with_element_qualification(id, result, before);
        }
        if entry.kind == CastEntryKind::Add {
            let written = self.cast_coordinate_type(id, cast.target_type)?;
            if written.erased().qualified(Qualification::NONE)
                != result.erased().qualified(Qualification::NONE)
            {
                return Err(unavailable());
            }
            return result
                .qualified(written.qualification())
                .ok_or_else(unavailable);
        }
        let mut before = result.qualification();
        if let Some(policy) = Policy::of_domain(cast.domain) {
            before.policy = match (entry.kind, before.policy) {
                (CastEntryKind::Remove, None) => Some(policy),
                (CastEntryKind::Keep, Some(after)) if after == policy => Some(after),
                _ => return Err(unavailable()),
            };
        } else if entry.kind == CastEntryKind::Remove {
            for domain in named.members() {
                before.domains = before.domains.with(domain).ok_or_else(unavailable)?;
            }
        }
        result.qualified(before).ok_or_else(unavailable)
    }

    /// Add domains after checking their predicates. Canonical checking decides
    /// whether the value already proves membership or its author may issue it.
    /// Fresh zero construction separately requires issuance authority.
    pub(in crate::read) fn establish_domains(
        &mut self,
        id: MachineId,
        operand: Expression,
        result: ValueType,
        added: DomainSet,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let mut predicates = false;
        for domain in added.members() {
            predicates |= crate::read::authority::has_predicates(self.domain_theory(id, domain)?);
        }
        let qualification = Qualification {
            policy: None,
            domains: added,
        };
        let (clauses, stated, const_values) = match result {
            _ if !predicates => (Vec::new(), String::new(), Vec::new()),
            ValueType::Scalar(carrier, _) => self.cast_predicates(id, qualification, carrier)?,
            ValueType::Record(..) => {
                let (clauses, stated) = self.record_cast_predicates(id, qualification, result)?;
                (clauses, stated, Vec::new())
            }
            ValueType::Rigid(_) => {
                return Err(reject(
                    id,
                    source,
                    "cast that adds a domain with predicates to a value of a type parameter",
                ));
            }
        };
        if !clauses.is_empty() {
            return Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Establish {
                    operand: Box::new(operand),
                    clauses,
                    const_values,
                    stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(
                        stated,
                    ),
                },
                result: Some(result),
                source,
            });
        }
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Requalify(Box::new(operand)),
            result: Some(result),
            source,
        })
    }

    /// Checks domain changes uniformly for executable and logical casts.
    /// Qualification changes keep the base type, regions, and ownership; each
    /// entry changes only its named domain or policy.
    fn domain_entry_change(
        &self,
        id: MachineId,
        operand: ValueType,
        result: ValueType,
        cast: &TableCastExpression,
        entry: language_core::cast_form::CastEntry,
        named: DomainSet,
    ) -> Checked<()> {
        use language_core::cast_form::CastEntryKind;
        let mistyped = |what| foreign(id, what);
        let (before, after) = if entry.slice_element {
            let operand_parts = self
                .slice_view_parts(id, operand)?
                .ok_or_else(|| mistyped("slice element cast entry on a non-slice type"))?;
            let result_parts = self
                .slice_view_parts(id, result)?
                .ok_or_else(|| mistyped("slice element cast entry to a non-slice type"))?;
            if operand_parts.element_carrier != result_parts.element_carrier
                || operand_parts.access != result_parts.access
                || operand_parts.slice_qualification != result_parts.slice_qualification
            {
                return Err(mistyped("domain cast entry that changes the carrier"));
            }
            (
                operand_parts.element_qualification,
                result_parts.element_qualification,
            )
        } else {
            if operand.qualified(Qualification::NONE) != result.qualified(Qualification::NONE)
                || operand.qualified(Qualification::NONE).is_none()
            {
                return Err(mistyped("domain cast entry that changes the carrier"));
            }
            (
                self.effective_qualification(operand),
                self.effective_qualification(result),
            )
        };
        if entry.kind == CastEntryKind::Keep {
            if before != after {
                return Err(mistyped("kept domain that changes the type"));
            }
            if !named.is_subset_of(&before.domains) {
                return Err(mistyped("kept domain that the operand does not carry"));
            }
            return Ok(());
        }
        let (wider, narrower) = match entry.kind {
            CastEntryKind::Remove => (before, after),
            CastEntryKind::Add => (after, before),
            CastEntryKind::Keep => return Err(mistyped("kept domain without an unchanged type")),
        };
        let invalid =
            || mistyped("domain cast entry that does not change exactly the domain it names");
        if let Some(policy) = Policy::of_domain(cast.domain) {
            return if wider.policy == Some(policy)
                && narrower.policy.is_none()
                && wider.domains == narrower.domains
            {
                Ok(())
            } else {
                Err(invalid())
            };
        }
        if !narrower.domains.is_subset_of(&wider.domains)
            || narrower.policy != wider.policy
            || !named.is_subset_of(&wider.domains)
            || named
                .members()
                .any(|domain| narrower.domains.contains(domain))
        {
            return Err(invalid());
        }
        let mut allowed = named;
        if entry.kind == CastEntryKind::Add {
            allowed = DomainSet::EMPTY;
            for domain in named.members() {
                allowed = self.with_refinement(id, allowed, domain)?;
            }
        }
        if wider
            .domains
            .members()
            .any(|d| !narrower.domains.contains(d) && !allowed.contains(d))
        {
            return Err(invalid());
        }
        Ok(())
    }

    /// Issuance restricts adding a domain, not dropping its qualification.
    /// Removal preserves value facts and base-type ownership; access, cleanup,
    /// and borrowed restoration requirements cannot be dropped.
    pub(in crate::read) fn domain_removal(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        operand: ValueType,
        source: SourceOrigin,
    ) -> Checked<()> {
        let definition = self.domain_theory(id, domain)?;
        if definition.requires_access_retention() {
            return Err(reject(
                id,
                source,
                format!(
                    "removal of a domain governed by an access policy: {} cannot be cast off \
                     because its access policy must survive",
                    self.domain_named(domain),
                ),
            ));
        }
        if definition.cleanup_selection.is_some() {
            return Err(reject(
                id,
                source,
                format!(
                    "removal of a domain with cleanup obligations: {} selects cleanup and cannot \
                     be cast off",
                    self.domain_named(domain),
                ),
            ));
        }
        // An exclusive view must restore this domain when its loan ends, so its
        // lender needs the same issuer permission as an explicit `+D`.
        if let ValueType::Record(row, _, _) = operand
            && matches!(
                self.data_type(id, row)?.shape,
                crate::StorageShape::Reference {
                    access: terminal_psi::StructuralAccess::MutableBorrow
                        | terminal_psi::StructuralAccess::WriteOnlyBorrow,
                    ..
                } | crate::StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(
                            terminal_psi::StructuralAccess::MutableBorrow
                                | terminal_psi::StructuralAccess::WriteOnlyBorrow
                        )
                    } | terminal_psi::ByteSequenceCarrier::BoundedView {
                        access: Some(
                            terminal_psi::StructuralAccess::MutableBorrow
                                | terminal_psi::StructuralAccess::WriteOnlyBorrow
                        ),
                        ..
                    }
                ) | crate::StorageShape::ElementView {
                    access: Some(
                        terminal_psi::StructuralAccess::MutableBorrow
                            | terminal_psi::StructuralAccess::WriteOnlyBorrow
                    ) | None,
                    ..
                }
            )
        {
            self.issue(id, domain, source)?;
        }
        Ok(())
    }

    pub(in crate::read) fn is_issuance_route(
        &self,
        id: MachineId,
        routes: &[source_declarations::DomainEstablishmentRoute],
    ) -> Checked<bool> {
        use source_declarations::DomainEstablishmentRoute;
        let machine = *terminal_check_tables::row(&self.symbols, id, id, Construct::Machine)?;
        // authority.md, "Requirement and exact-machine routes":
        //
        // | Trait requirement | An exact invocation through that
        //   requirement and a valid selected conformance. This
        //   includes a call by name to a machine that declares that
        //   edge ... |
        // | Plain machine declaration | That exact machine's direct
        //   invocation. |
        //
        // A machine that declares the edge (`machine issue(..)
        // satisfies Issues::issue`, or an inline member of a
        // `satisfies` block) "has no separately callable direct
        // entry" (conformances.md, "A conformer's name is its routed
        // entry"), so every invocation of its body is through the
        // requirement and the cast in it is authorized. A plain
        // machine bound by a selection row or binding expression
        // declares no edge and gets none: "its body was checked
        // without that authority, and a machine that relies on it
        // rejects at its own declaration".
        let template = self
            .typed
            .executable_application_template(machine)
            .ok()
            .flatten()
            .unwrap_or(machine);
        Ok(routes.iter().any(|route| match route {
            DomainEstablishmentRoute::ExactMachine { machine: origin } => {
                *origin == machine || *origin == template
            }
            DomainEstablishmentRoute::CheckedRequirement {
                trait_definition,
                requirement,
            } => self
                .typed
                .machine_declares_requirement(template, *trait_definition, *requirement),
            DomainEstablishmentRoute::BoundaryRequirement {
                boundary_trait: trait_definition,
                requirement,
            } => {
                self.typed
                    .machine_declares_requirement(template, *trait_definition, *requirement)
                    || self.supplied.iter().any(|row| {
                        row.machine == id
                            && self
                                .typed
                                .closed_requirement_application(row.requirement)
                                .map_or(row.requirement, |closed| closed.template)
                                == *requirement
                    })
                    || self.witness_boundary_requirement.is_some_and(
                        |(witness_machine, witness_req)| {
                            witness_machine == id
                                && self
                                    .typed
                                    .closed_requirement_application(witness_req)
                                    .map_or(witness_req, |closed| closed.template)
                                    == *requirement
                        },
                    )
            }
        }))
    }

    /// Fresh values and mutable borrow restoration need issuer permission to
    /// add a domain. Forwarding existing membership is checked separately on
    /// the lowered value after calls and writes are known.
    pub(in crate::read) fn issue(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        source: SourceOrigin,
    ) -> Checked<()> {
        use crate::source_state::domain::DomainIssuance;
        use source_declarations::DomainEstablishmentRoute;
        let definition = self.domain_theory(id, domain)?;
        match definition.issuance() {
            DomainIssuance::Unrestricted => {}
            DomainIssuance::Only(routes) => {
                let routed = self.is_issuance_route(id, routes)?;
                // "Naming a machine is neither trait sealing nor an implicit
                // grant to other machines in its package." So when no route
                // is a boundary requirement and none admits this machine,
                // the cast is wrong in every program: "a cast cannot mint
                // it".
                let exact = !routes.iter().any(|route| {
                    matches!(route, DomainEstablishmentRoute::BoundaryRequirement { .. })
                });
                if !routed && exact {
                    return Err(reject(
                        id,
                        source,
                        format!(
                            "this cast adds {} in a machine that is not one of the domain's \
                             establishment routes: a domain with routes is added only inside a \
                             machine its declaration names, and a cast anywhere else cannot \
                             mint that evidence",
                            self.domain_named(domain),
                        ),
                    ));
                }
                if !routed {
                    return Err(reject(
                        id,
                        source,
                        "cast that adds a domain outside its establishment routes",
                    ));
                }
            }
            DomainIssuance::Planned(policy) => {
                let refusal = reject(
                    id,
                    source,
                    "cast that adds a domain whose issuers are in an access plan",
                );
                return Err(explain_policy_refusal(policy, refusal));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
    use crate::source_state::types::TypeReferenceHandle;
    use language_core::{CastForm, ReferenceAccess};
    use numerics::arithmetic::ArithmeticDomain;
    use symbols::SymbolHandle;

    fn plain() -> TableCastExpression {
        TableCastExpression {
            value: ExpressionHandle::invalid(),
            target_type: TypeReferenceHandle::invalid(),
            operand_type: Default::default(),
            recast_storage_type: Default::default(),
            result_type: TypeReferenceHandle::invalid(),
            target_label: arena::HandleSpan::empty(),
            domain: ArithmeticDomain::Exact,
            semantic_domain: arena::HandleSpan::empty(),
            semantic_domain_arguments: arena::HandleSpan::empty(),
            semantic_domain_symbol: SymbolHandle::invalid(),
            semantic_domain_id: semantic_vocabulary::SemanticDomainId::NULL,
            form: CastForm::Value,
        }
    }

    fn refused(
        cast: TableCastExpression,
        expected_reason: terminal_check_tables::RefusalReason,
    ) -> String {
        let mut typed = TypedTrees::default();
        let handle = typed.expression_table.insert(ExpressionNode::Cast(cast));
        let mut program = Program::new(&typed, false);
        let refusal = program
            .expression(MachineId::new(1).unwrap(), &[], handle, None)
            .unwrap_err();
        assert_eq!(refusal.reason, expected_reason);
        refusal.detail
    }

    /// Missing retained types and unserved domain combinations refuse before
    /// reading the operand; a recast needs its exact reference destination.
    #[test]
    fn casts_refuse_missing_types_and_unserved_domain_combinations_before_the_operand() {
        use terminal_check_tables::RefusalReason::{ForeignIdentity, Violation};
        assert_eq!(
            refused(
                TableCastExpression {
                    form: CastForm::Recast(ReferenceAccess::Shared),
                    ..plain()
                },
                ForeignIdentity,
            ),
            "storage view outside reference formation"
        );
        assert_eq!(
            refused(
                TableCastExpression {
                    semantic_domain_symbol: SymbolHandle::from_arena_index(3),
                    ..plain()
                },
                Violation,
            ),
            "cast naming a domain"
        );
        // Check the target base type before applying any policy.
        for domain in [
            ArithmeticDomain::Exact,
            ArithmeticDomain::Wrapping,
            ArithmeticDomain::Saturating,
            ArithmeticDomain::Trapping,
        ] {
            assert_eq!(
                refused(TableCastExpression { domain, ..plain() }, ForeignIdentity),
                "missing scalar type reference handle"
            );
        }
    }
}
