//! Reading domain theories, instances, refinements, and base-type eligibility.
#![deny(clippy::wildcard_enum_match_arm)]

use semantic_vocabulary::MachineId;
use terminal_check_tables::Checked;

use super::{DomainSpelling, DomainUse, Reading, TypeTruth, foreign_at};
use crate::Unserved;
use crate::body::{Qualification, ValueType};
use crate::read::Program;
use crate::read::refuse_at;
use crate::source_state::expression::ExpressionNode;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};

impl<'t> Program<'t> {
    /// Returns the prepared theory for `domain`; never falls back to the
    /// family's unapplied predicate when the prepared theory is missing.
    pub(crate) fn domain_theory(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
    ) -> Checked<&'t crate::source_state::domain::DomainDefinition> {
        let scope = self.source_scope.as_ref();
        if self.reading_schema || self.is_generic_check_form() {
            return self.domain_theory_in_scope(id, domain, Some(scope));
        }
        // An erased package can keep `Resident<P, S>` on its stored type. Only
        // hidden types bound in this declaration or opening allow a symbolic
        // application when reading an ordinary machine.
        let application = self
            .typed
            .domain_application(domain.declaration, domain.identity);
        let scoped_rigid = application
            .filter(|application| !application.is_closed)
            .is_some_and(|application| {
                application
                    .arguments
                    .iter()
                    .all(|argument| scope.admits_argument(self.typed, *argument))
            });
        self.domain_theory_with_application(id, domain, scoped_rigid.then_some(scope), application)
    }

    /// Reads a domain theory symbolically in a generic schema when all
    /// arguments are in scope and substitution keeps their identity. Concrete
    /// code always requires a closed application row.
    pub(crate) fn domain_theory_in_scope(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        scope: Option<&crate::source_state::SourceTypeScope>,
    ) -> Checked<&'t crate::source_state::domain::DomainDefinition> {
        let application = self
            .typed
            .domain_application(domain.declaration, domain.identity);
        self.domain_theory_with_application(id, domain, scope, application)
    }

    fn domain_theory_with_application(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        scope: Option<&crate::source_state::SourceTypeScope>,
        application: Option<&'t crate::source_state::domain::AppliedDomainApplication>,
    ) -> Checked<&'t crate::source_state::domain::DomainDefinition> {
        let mut resolved_definition = None;
        if let Some(application) = application
            && !application.is_closed
            && !scope.is_some_and(|scope| {
                let invariant_theory = self
                    .typed
                    .domain_definition(domain.declaration)
                    .is_some_and(|definition| {
                        self.typed
                            .domain_type_parameters(definition)
                            .iter()
                            .all(|parameter| {
                                parameter.kind == crate::source_state::data::TypeParameterKind::Type
                            })
                            && (definition.facts.is_empty() || {
                                let resolved = self.typed.domain_definition_for_instance(
                                    domain.declaration,
                                    domain.identity,
                                );
                                let present = resolved.is_some();
                                resolved_definition = Some(resolved);
                                present
                            })
                    });
                application.arguments.iter().all(|argument| {
                    let retained = self.typed.normalized_type_identity(*argument);
                    let rigid_in_scope = invariant_theory
                        && (self.is_generic_check_form() || self.reading_schema)
                        && matches!(
                            self.typed.type_reference_table.type_reference(*argument),
                            TypeReferenceNode::Named { symbol, .. }
                                if self.typed.symbols.symbols().nodes().is_valid(*symbol)
                                    && self.typed.symbols.get(*symbol).kind
                                        == symbols::SymbolKind::TypeParameter
                        );
                    retained.is_valid()
                        && (scope.admits_argument(self.typed, *argument) || rigid_in_scope)
                        && (invariant_theory
                            || scope.type_identity(self.typed, *argument) == retained)
                })
            })
        {
            return Err(refuse_at(
                id,
                Unserved::Type("domain family application with an open carrier or index"),
            ));
        }
        let definition = resolved_definition.unwrap_or_else(|| {
            self.typed
                .domain_definition_for_instance(domain.declaration, domain.identity)
        });
        if let Some(definition) = definition {
            return Ok(definition);
        }
        if let Some(application) = application
            && let Some(Err(reason)) = &application.theory
        {
            return Err(foreign_at(
                id,
                format!("domain application preparation: {reason}"),
            ));
        }
        Err(foreign_at(
            id,
            "domain application is missing its prepared theory",
        ))
    }
}

impl Program<'_> {
    /// Resolves a forwarded domain application in the supplying scope;
    /// out-of-scope arguments still require ordinary checking.
    pub(in crate::read) fn supplied_domain_instance(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
    ) -> Checked<crate::body::DomainInstance> {
        self.supplied_domain_instance_in_scope(id, domain, &self.source_scope)
    }

    pub(in crate::read) fn supplied_domain_instance_in_scope(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        scope: &std::sync::Arc<crate::source_state::SourceTypeScope>,
    ) -> Checked<crate::body::DomainInstance> {
        let typed = self.typed;
        let Some(application) = typed
            .domain_application(domain.declaration, domain.identity)
            .filter(|application| !application.is_closed)
        else {
            return Ok(domain);
        };
        let mut arguments = Vec::with_capacity(application.arguments.len());
        let mut resolved_identities = Vec::with_capacity(application.arguments.len());
        let mut exact_handles = true;
        for &argument in &application.arguments {
            let held = scope
                .supplied_type_reference(typed, argument)
                .map_err(|detail| foreign_at(id, detail))?;
            let identity = scope.type_identity(typed, argument);
            if !identity.is_valid() || !scope.admits_argument(typed, argument) {
                return Ok(domain);
            }
            if identity != typed.normalized_type_identity(held.reference) {
                exact_handles = false;
            }
            arguments.push(held.reference);
            resolved_identities.push(identity);
        }
        if exact_handles && arguments == application.arguments {
            return Ok(domain);
        }
        let definition = typed
            .domain_definition(domain.declaration)
            .ok_or_else(|| foreign_at(id, "forwarded domain application lost its declaration"))?;
        let parameters = typed.domain_type_parameters(definition);
        let lookup_prepared = |label: &str| {
            typed.semantic_domains.lookup(label).filter(|&identity| {
                typed
                    .domain_application(domain.declaration, identity)
                    .is_some()
            })
        };
        let handle_label = crate::source_state::domain::indexed_domain_instance_name(
            typed, definition, parameters, &arguments,
        );
        let identity =
            if let Ok(label) = &handle_label
                && let Some(identity) = lookup_prepared(label)
            {
                Some(identity)
            } else {
                let by_resolved_label = (!exact_handles
                    && parameters.len() == resolved_identities.len()
                    && parameters
                        .iter()
                        .all(|p| p.kind == crate::source_state::data::TypeParameterKind::Type))
                .then(|| {
                    let mut parts = Vec::with_capacity(resolved_identities.len());
                    for identity in &resolved_identities {
                        let text = typed.type_identity_text(*identity)?;
                        parts.push(format!("type:{text}"));
                    }
                    let base = typed
                        .semantic_domains
                        .name(definition.semantic_id)
                        .unwrap_or(definition.name.as_str());
                    let label = format!("{base}<{}>", parts.join(","));
                    lookup_prepared(&label)
                })
                .flatten();
                by_resolved_label.or_else(|| {
                    typed.applied_domain_applications.iter().find_map(|row| {
                        (row.declaration == domain.declaration
                            && row.arguments.len() == resolved_identities.len()
                            && row.arguments.iter().zip(&resolved_identities).all(
                                |(arg, expected)| typed.normalized_type_identity(*arg) == *expected,
                            ))
                        .then_some(row.identity)
                    })
                })
            };
        let Some(identity) = identity else {
            if !exact_handles || self.is_generic_check_form() {
                return Ok(domain);
            }
            if handle_label.is_err() {
                return Err(foreign_at(
                    id,
                    "forwarded domain without its complete coordinate",
                ));
            }
            return Err(foreign_at(
                id,
                "forwarded domain without its prepared application",
            ));
        };
        Ok(crate::body::DomainInstance {
            declaration: domain.declaration,
            identity,
        })
    }

    fn with_declared_domain(
        id: MachineId,
        domains: crate::body::DomainSet,
        member: crate::body::DomainInstance,
    ) -> Checked<crate::body::DomainSet> {
        domains
            .with(member)
            .ok_or_else(|| refuse_at(id, Unserved::Type("more than four declared domains")))
    }

    pub(in crate::read) fn with_refinement(
        &self,
        id: MachineId,
        mut domains: crate::body::DomainSet,
        mut member: crate::body::DomainInstance,
    ) -> Checked<crate::body::DomainSet> {
        while !domains.contains(member) {
            let definition = self.domain_theory(id, member)?;
            domains = Self::with_declared_domain(id, domains, member)?;
            let Some(parent) =
                crate::source_state::domain::refinement_parent(self.typed, definition)
            else {
                break;
            };
            member = crate::body::DomainInstance {
                declaration: parent.domain_symbol,
                identity: parent.semantic_domain,
            };
        }
        Ok(domains)
    }

    /// The parent is part of the hypothetical subject of the child's
    /// declaration. Actual cast operands still owe that membership.
    pub(in crate::read) fn declaration_subject(
        &mut self,
        id: MachineId,
        definition: &crate::source_state::domain::DomainDefinition,
    ) -> Checked<ValueType> {
        let carrier = self.value_type(id, definition.target_type)?;
        let Some(parent) = crate::source_state::domain::refinement_parent(self.typed, definition)
        else {
            return Ok(carrier);
        };
        let mut qualification = carrier.qualification();
        qualification.domains = self.with_refinement(
            id,
            qualification.domains,
            crate::body::DomainInstance {
                declaration: parent.domain_symbol,
                identity: parent.semantic_domain,
            },
        )?;
        carrier
            .qualified(qualification)
            .ok_or_else(|| refuse_at(id, Unserved::Type("domain on a type parameter")))
    }

    pub(crate) fn core_policy_domain(
        &self,
        domain: crate::body::DomainInstance,
    ) -> Option<numerics::arithmetic::ArithmeticDomain> {
        let definition = self.typed.domain_definition(domain.declaration)?;
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only the three core arithmetic-policy vocabulary markers map to an
        // `ArithmeticDomain`; all other CoreVocabulary symbols are non-policy.
        match self.typed.core_vocabulary(definition.symbol)? {
            language_core::core_vocabulary::CoreVocabulary::WrappingPolicy => {
                Some(numerics::arithmetic::ArithmeticDomain::Wrapping)
            }
            language_core::core_vocabulary::CoreVocabulary::SaturatingPolicy => {
                Some(numerics::arithmetic::ArithmeticDomain::Saturating)
            }
            language_core::core_vocabulary::CoreVocabulary::TrappingPolicy => {
                Some(numerics::arithmetic::ArithmeticDomain::Trapping)
            }
            _ => None,
        }
    }

    pub(crate) fn is_core_policy_marker(&self, domain: crate::body::DomainInstance) -> bool {
        self.core_policy_domain(domain).is_some()
    }

    /// Reads a scalar domain cast's result without forming a new storage type.
    /// The base type and kept domains come from the checked operand; new
    /// domains require proof.
    pub(in crate::read) fn scalar_domain_cast_type(
        &self,
        id: MachineId,
        handle: TypeReferenceHandle,
        before: ValueType,
        source: crate::SourceOrigin,
    ) -> Checked<ValueType> {
        let after = self.qualified_scalar_type(id, handle)?;
        if before.qualified(Qualification::NONE) != after.qualified(Qualification::NONE) {
            return Err(crate::reject(
                id,
                source,
                "domain cast cannot change the scalar carrier type",
            ));
        }
        if after.qualification().domains.members().any(|domain| {
            !before.qualification().domains.contains(domain) && !self.is_core_policy_marker(domain)
        }) {
            return Err(crate::reject(
                id,
                source,
                "domain establishment in a clause term",
            ));
        }
        Ok(after)
    }

    pub(in crate::read) fn qualified_scalar_type(
        &self,
        id: MachineId,
        handle: TypeReferenceHandle,
    ) -> Checked<ValueType> {
        if handle.is_valid() {
            match self.typed.type_reference_table.type_reference(handle) {
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    let carrier = self.qualified_scalar_type(id, *base_type)?;
                    let qualification = self.type_qualification(
                        id,
                        carrier,
                        *constraints,
                        DomainSpelling::CompleteType,
                    )?;
                    return Ok(carrier
                        .qualified(qualification)
                        .expect("qualified_scalar_type always returns a scalar carrier"));
                }
                TypeReferenceNode::Named { symbol, .. } => {
                    if !self.scope.is_empty()
                        && let Some((_, bound @ ValueType::Scalar(..))) =
                            self.scope.iter().find(|(binder, _)| binder == symbol)
                    {
                        return Ok(*bound);
                    }
                }
                TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Unit => {}
            }
        }
        self.scalar_type(id, handle).map(ValueType::plain)
    }

    /// Rejects a domain name with no visible declaration (`state_contracts.md`,
    /// "Statements after a call that never returns": "an unknown machine name
    /// or malformed type is an error wherever it appears"). Names that match a
    /// visible domain on another base type or match multiple domains fall
    /// through to `declared_domain`.
    pub(super) fn named_domain(
        &self,
        id: MachineId,
        domain: &crate::source_state::types::DomainConstraint,
    ) -> Checked<()> {
        if self.typed.domain_definition(domain.symbol).is_some() || !domain.names_no_visible_domain
        {
            return Ok(());
        }
        let Some(written) = domain.source_selection else {
            return Ok(());
        };
        let name = domain.name.as_str();
        Err(crate::reject(
            id,
            crate::SourceOrigin::of(written.source_span),
            format!(
                "this type names the domain `{name}`, but no domain of that name is visible here: \
                 an unknown name in a type is an error wherever it appears"
            ),
        ))
    }

    /// Checks whether `domain` applies to `carrier` (domains.md,
    /// "Carrier-exact membership": "form membership against the domain's exact
    /// resolved applied carrier") with no unsupported features.
    ///
    /// Refuses aliases, unapplied generic/indexed families, and domains with
    /// cleanup machines until the checker supports them directly.
    pub(in crate::read) fn declared_domain(
        &mut self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        carrier: ValueType,
        at: crate::SourceOrigin,
    ) -> Checked<()> {
        self.form_domain(id, domain, carrier, at, DomainUse::Retained)
    }

    pub(in crate::read) fn form_domain(
        &mut self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        carrier: ValueType,
        at: crate::SourceOrigin,
        use_site: DomainUse,
    ) -> Checked<()> {
        let unserved = |what| Err(refuse_at(id, Unserved::Type(what)));
        let typed = self.typed;
        let definition = self.domain_theory(id, domain)?;
        self.served(id, domain.declaration)?;
        let declaration = typed
            .domain_definition(domain.declaration)
            .ok_or_else(|| foreign_at(id, "domain application lost its declaring family"))?;
        self.domain_type_bounds(id, domain, declaration, carrier, at)?;
        self.check_domain_carrier_eligibility(id, domain, definition, at)?;
        if definition.alias.is_some() {
            return Err(foreign_at(
                id,
                "unexpanded domain alias in constrained type",
            ));
        }
        if !typed.domain_type_parameters(definition).is_empty() {
            return Err(foreign_at(
                id,
                "prepared domain theory retains unapplied type parameters",
            ));
        }
        if !definition.index_arguments.is_empty() {
            return unserved("constrained by an indexed domain family");
        }
        if definition.cleanup_selection.is_some() {
            return unserved("constrained by a domain that selects a cleanup machine");
        }
        let parent = crate::source_state::domain::refinement_parent(typed, definition);
        let Some(plain) = carrier.qualified(crate::body::Qualification::NONE) else {
            return unserved("domain on a type parameter");
        };
        let subject =
            match self.logical_byte_domain_carrier(id, definition.target_type, Some(plain))? {
                Some(subject) => subject,
                None => {
                    // A domain on a bare lifetime-parameterized record describes
                    // that declaration, not a new elided loan. The qualified
                    // occurrence already carries its exact record and regions.
                    if let TypeReferenceNode::Named { symbol, .. } = typed
                        .type_reference_table
                        .type_reference(definition.target_type)
                        && self.data_declaration(*symbol).is_some_and(|data| {
                            !data.lifetime_parameters.is_empty()
                                && data.type_parameters.is_empty()
                                && data.generic_instance.is_none()
                        })
                    {
                        let previous = std::mem::replace(
                            &mut self.elision,
                            crate::read::regions::Elision::Declaration,
                        );
                        let subject = self.value_type(id, definition.target_type);
                        self.elision = previous;
                        crate::read::places::with_regions(subject?, plain.regions())
                    } else {
                        self.value_type(id, definition.target_type)?
                    }
                }
            };
        let subject = if let (
            ValueType::Record(subject_record, _, _),
            ValueType::Record(plain_record, _, plain_regions),
        ) = (subject, plain)
        {
            if subject_record == plain_record {
                crate::read::places::with_regions(subject, plain_regions)
            } else if let (
                crate::StorageShape::ElementView {
                    element: s_el,
                    qualification: s_q,
                    access: None,
                },
                crate::StorageShape::ElementView {
                    element: p_el,
                    qualification: p_q,
                    access: Some(_),
                },
            ) = (
                &self.data_type(id, subject_record)?.shape,
                &self.data_type(id, plain_record)?.shape,
            ) && s_el == p_el
                && s_q == p_q
            {
                plain
            } else {
                subject
            }
        } else {
            subject
        };
        let mut required = subject.qualification();
        let parent = parent.map(|parent| crate::body::DomainInstance {
            declaration: parent.domain_symbol,
            identity: parent.semantic_domain,
        });
        if let Some(instance) = parent
            && !required.domains.contains(instance)
        {
            required.domains = Self::with_declared_domain(id, required.domains, instance)?;
        }
        if let Some(policy) = required.policy
            && carrier.qualification().policy != Some(policy)
        {
            return Err(crate::reject(
                id,
                at,
                format!(
                    "the carrier of domain {} requires the `{}` arithmetic policy",
                    self.domain_named(domain),
                    crate::body::Policy::domain(Some(policy)).name(),
                ),
            ));
        }
        if subject.qualified(Qualification::NONE) != Some(plain)
            && !self.represented_domain_carrier(id, plain, subject, definition)?
        {
            return Err(crate::reject(
                id,
                at,
                format!(
                    "membership in {} uses a domain declared on another carrier `{}`",
                    self.domain_named(domain),
                    typed.display_type_reference(definition.target_type),
                ),
            ));
        }
        if let Some(missing) = required
            .domains
            .members()
            .find(|required| !carrier.qualification().domains.contains(*required))
        {
            return Err(crate::reject(
                id,
                at,
                format!(
                    "the carrier of domain {} requires membership in {}",
                    self.domain_named(domain),
                    self.domain_named(missing),
                ),
            ));
        }
        if !declaration.content_projections.is_empty()
            && (!matches!(plain, ValueType::Record(..))
                || crate::source_state::byte_predicates::byte_slice_domain_predicate(
                    typed, definition,
                )
                .is_some())
        {
            return unserved("a content projection without an ordinary structural carrier");
        }
        self.admitted_declarations.include(domain.declaration);
        // The tested expression owns the substituted predicate, including any
        // rigid const index in its machine's scope. It never qualifies a value.
        if matches!(use_site, DomainUse::Predicate)
            && definition.has_complete_predicate_theory()
            && self.require_domain_predicate_form(id, declaration)
        {
            return Ok(());
        }
        // Primitive byte domains already retain their predicate on the byte
        // storage descriptor. Ordinary scalar/record domains need their own
        // generic declaration alongside the instantiated use-site clauses.
        if crate::source_state::byte_predicates::byte_slice_domain_predicate(typed, definition)
            .is_none()
            && !self.declared_domains.iter().any(|declared| {
                declared.instance == domain && declared.carrier.erased() == plain.erased()
            })
        {
            // An unused child can be the only occurrence of this parent application.
            // The published prerequisite must have an identity before the child uses it.
            if let Some(parent) = parent {
                self.declared_domain(id, parent, carrier, at)?;
            }
            let schema_scope = typed
                .domain_application(domain.declaration, domain.identity)
                .filter(|application| !application.is_closed)
                .map(|_| crate::read::traits::RequirementTypeScope {
                    values: self.scope.clone(),
                    source: self.source_scope.clone(),
                });
            let content_projection = self.form_content_projection(id, declaration, plain)?;
            self.declared_domains.push(crate::read::DeclaredDomain {
                content_projection,
                schema_scope,
                instance: domain,
                carrier: plain,
                required_memberships: required.domains,
                predicate: None,
                complete_predicate_theory: false,
            });
        }
        Ok(())
    }

    /// Domain formation and executable membership follow the same retained
    /// LayoutStorage<T, L> to its exact semantic T, including after a projection.
    pub(in crate::read) fn represented_domain_carrier(
        &mut self,
        id: MachineId,
        actual: ValueType,
        subject: ValueType,
        definition: &crate::source_state::domain::DomainDefinition,
    ) -> Checked<bool> {
        let typed = self.typed;
        let ValueType::Record(record, ..) = actual else {
            return Ok(false);
        };
        let layout_record = self
            .access_view_for_carrier(record)
            .map_or(record, |view| view.layout_record);
        let Some(layout) = self
            .record_sources
            .get(layout_record)
            .and_then(|source| source.application.as_ref())
            .and_then(|application| typed.layout_storage_arguments(application.reference))
        else {
            return Ok(false);
        };
        if self.value_type(id, layout.semantic_type)? != subject {
            return Ok(false);
        }
        let unserved = |what| Err(refuse_at(id, Unserved::Type(what)));
        if !subject.qualification().domains.is_empty()
            || crate::source_state::domain::refinement_parent(typed, definition).is_some()
        {
            return unserved("a qualified domain carrier on laid layout storage");
        }
        let Some(declaration) = typed.domain_definition(definition.symbol) else {
            return Err(foreign_at(
                id,
                "domain application lost its declaring family",
            ));
        };
        if !declaration.content_projections.is_empty() {
            return unserved("a content projection on laid layout storage");
        }
        if definition.predicate_presence != language_core::DomainPredicatePresence::Absent
            || !definition.facts.is_empty()
        {
            return unserved("a predicate domain on laid layout storage");
        }
        Ok(true)
    }

    /// Where `T in D` wrote the domain `domain`: the constraint typing
    /// selected for it, or no position when typing kept none.
    pub(super) fn written_domain(
        &self,
        constraints: arena::HandleSpan<crate::source_state::types::TypeConstraintNode>,
        domain: crate::body::DomainInstance,
    ) -> crate::SourceOrigin {
        self.typed
            .type_reference_table
            .constraints(constraints)
            .iter()
            .find_map(|constraint| match constraint {
                crate::source_state::types::TypeConstraintNode::Domain(written)
                    if written.symbol == domain.declaration
                        && written.semantic_id == domain.identity =>
                {
                    written.source_selection
                }
                crate::source_state::types::TypeConstraintNode::Domain(_)
                | crate::source_state::types::TypeConstraintNode::ArithmeticDomain(_)
                | crate::source_state::types::TypeConstraintNode::Named(_) => None,
            })
            .map_or(
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                |written| crate::SourceOrigin::of(written.source_span),
            )
    }

    /// Checks whether every bounded type parameter of `declaration` is met by
    /// its argument in `domain` (`ownership.md`, "Property declarations":
    /// `domain<T [copy]> T::Plain` admits only a `copy` `T`,
    /// `domain<T [linear]> T::Owned` admits only a `linear` `T`, and
    /// `domain<Value [copy]> u32::Tagged<Value>` checks `Value` against
    /// `[copy]`).
    ///
    /// Rejects mismatched arguments by exact declaration identity.
    pub(super) fn domain_type_bounds(
        &mut self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        declaration: &crate::source_state::domain::DomainDefinition,
        carrier: ValueType,
        at: crate::SourceOrigin,
    ) -> Checked<()> {
        let typed = self.typed;
        let parameters = typed.domain_type_parameters(declaration);
        if parameters.is_empty() {
            return Ok(());
        }
        let mut domain_arguments: Option<Option<&[TypeReferenceHandle]>> = None;
        for (index, parameter) in parameters.iter().enumerate() {
            if parameter.bounds == crate::source_state::data::DataProperties::default() {
                continue;
            }
            if parameter.kind != crate::source_state::data::TypeParameterKind::Type {
                return Err(foreign_at(
                    id,
                    "non-type domain parameter carries multiplicity bounds",
                ));
            }
            let names_carrier = matches!(
                typed.type_reference_table.type_reference(declaration.target_type),
                TypeReferenceNode::Named { symbol, .. } if *symbol == parameter.symbol
            );
            let subject = if names_carrier {
                carrier
            } else {
                let arguments = *domain_arguments.get_or_insert_with(|| {
                    typed.domain_arguments_for_instance(domain.declaration, domain.identity)
                });
                let argument = arguments
                    .and_then(|arguments| arguments.get(index))
                    .copied()
                    .ok_or_else(|| {
                        foreign_at(
                            id,
                            "domain application is missing its argument for a bounded type parameter",
                        )
                    })?;
                self.value_type(id, argument)?
            };
            let actual = self.value_multiplicity(id, subject)?;
            let required = parameter.bounds.multiplicity;
            let (satisfied, expected_label) = match required {
                language_core::Multiplicity::Affine => (true, ""),
                language_core::Multiplicity::Unrestricted => (
                    actual == terminal_psi::StructuralMultiplicity::Unrestricted,
                    "copy",
                ),
                language_core::Multiplicity::Linear => (
                    actual == terminal_psi::StructuralMultiplicity::Linear,
                    "linear",
                ),
            };
            if !satisfied {
                let message = if names_carrier {
                    format!(
                        "the domain `{}` admits only a `{expected_label}` carrier, and this \
                         carrier is not `{expected_label}`: a type argument must meet the bounds \
                         of the parameter it fills",
                        declaration.name.as_str(),
                    )
                } else {
                    format!(
                        "the domain `{}` requires a `{expected_label}` type argument for \
                         parameter `{}`, and this argument is not `{expected_label}`: a type \
                         argument must meet the bounds of the parameter it fills",
                        declaration.name.as_str(),
                        parameter.name.as_str(),
                    )
                };
                return Err(crate::reject(id, at, message));
            }
        }
        Ok(())
    }

    fn value_multiplicity(
        &self,
        id: MachineId,
        value: ValueType,
    ) -> Checked<terminal_psi::StructuralMultiplicity> {
        match value {
            ValueType::Scalar(..) => Ok(terminal_psi::StructuralMultiplicity::Unrestricted),
            ValueType::Record(record, _, _) => Ok(self.data_type(id, record)?.multiplicity),
            ValueType::Rigid(rigid) => {
                let symbol = self
                    .scope
                    .iter()
                    .find_map(|(sym, bound)| (*bound == ValueType::Rigid(rigid)).then_some(*sym))
                    .ok_or_else(|| foreign_at(id, "rigid type parameter is absent from scope"))?;
                let owner = self.typed.symbols.get(symbol).parent;
                let parameter = self
                    .typed
                    .declaration_type_parameters(owner)
                    .iter()
                    .find(|parameter| parameter.symbol == symbol)
                    .or_else(|| {
                        self.typed.prepared_callable_signatures().find_map(|sig| {
                            self.typed
                                .state_signature_type_parameters(sig)
                                .iter()
                                .find(|parameter| parameter.symbol == symbol)
                        })
                    })
                    .ok_or_else(|| {
                        foreign_at(
                            id,
                            "rigid type parameter has no binder in its declaring scope",
                        )
                    })?;
                Ok(match parameter.bounds.multiplicity {
                    language_core::Multiplicity::Unrestricted => {
                        terminal_psi::StructuralMultiplicity::Unrestricted
                    }
                    language_core::Multiplicity::Affine => {
                        terminal_psi::StructuralMultiplicity::Affine
                    }
                    language_core::Multiplicity::Linear => {
                        terminal_psi::StructuralMultiplicity::Linear
                    }
                })
            }
        }
    }

    /// Checks every static base-type eligibility conjunct of an applied domain
    /// before reading its value predicates (`generics.md`, "Integer carrier
    /// constraints"). Failure rejects the application regardless of conjunct order.
    pub(super) fn check_domain_carrier_eligibility(
        &mut self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        definition: &crate::source_state::domain::DomainDefinition,
        at: crate::SourceOrigin,
    ) -> Checked<()> {
        use crate::source_state::domain::ProofFact;
        use crate::source_state::expression::BinaryOperator;

        let facts = self.typed.proof_facts.span_or_empty(definition.facts);
        if facts.is_empty() {
            return Ok(());
        }
        let table = &self.typed.expression_table;
        if facts.len() == 1
            && let Some(ProofFact::Expression(expression)) = facts.iter().next()
        {
            let current = *expression;
            if !current.is_valid() {
                return Ok(());
            }
            let is_split_and = matches!(
                table.expression(current),
                ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::And
            ) && self.clause_truth(current).is_none();
            if !is_split_and {
                return self.check_domain_eligibility_conjunct(
                    id,
                    domain,
                    definition.symbol,
                    current,
                    at,
                );
            }
        }
        let mut conjuncts = Vec::with_capacity(facts.len());
        let mut pending = Vec::new();
        for fact in facts {
            let ProofFact::Expression(expression) = fact else {
                continue;
            };
            let current = *expression;
            if !current.is_valid() {
                continue;
            }
            if let ExpressionNode::Binary(binary) = table.expression(current)
                && binary.operator == BinaryOperator::And
                && self.clause_truth(current).is_none()
            {
                pending.push(binary.right);
                pending.push(binary.left);
                while let Some(next) = pending.pop() {
                    if !next.is_valid() {
                        continue;
                    }
                    if let ExpressionNode::Binary(binary) = table.expression(next)
                        && binary.operator == BinaryOperator::And
                        && self.clause_truth(next).is_none()
                    {
                        pending.push(binary.right);
                        pending.push(binary.left);
                    } else {
                        conjuncts.push(next);
                    }
                }
            } else {
                conjuncts.push(current);
            }
        }
        for conjunct in conjuncts {
            self.check_domain_eligibility_conjunct(id, domain, definition.symbol, conjunct, at)?;
        }
        Ok(())
    }

    fn check_domain_eligibility_conjunct(
        &mut self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        declaration_symbol: symbols::SymbolHandle,
        conjunct: crate::source_state::expression::ExpressionHandle,
        at: crate::SourceOrigin,
    ) -> Checked<()> {
        let table = &self.typed.expression_table;
        match self.read_static_truth(id, declaration_symbol, conjunct, Reading::Clause)? {
            Some(TypeTruth::Known(true)) => Ok(()),
            Some(TypeTruth::Known(false)) => Err(crate::reject(
                id,
                at,
                format!(
                    "the carrier does not satisfy admission requirement `{}` of domain \
                     {}: an ineligible carrier application is rejected, not an empty \
                     domain",
                    table.display_name(conjunct),
                    self.domain_named(domain),
                ),
            )),
            Some(TypeTruth::Open) if !self.reading_schema => Err(crate::reject(
                id,
                at,
                format!(
                    "the generic body does not establish admission requirement `{}` of \
                     domain {} for its type parameter",
                    table.display_name(conjunct),
                    self.domain_named(domain),
                ),
            )),
            Some(TypeTruth::Open) | None => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::domain::DomainDefinition;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;

    #[test]
    fn domain_theory_in_scope_classifies_prep_error_as_foreign_identity_and_open_as_unsupported() {
        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (SymbolKind::Domain, SymbolNameRef::Static("Bounded")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                (SymbolKind::Data, SymbolNameRef::Static("Item")),
            ],
        );
        let domain_sym = children.handle_at(0);
        let param_sym = children.handle_at(1);
        let item_sym = children.handle_at(2);

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let semantic_id = typed.semantic_domains.intern("Bounded");
        let type_parameters = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: param_sym,
            name: "T".into(),
            kind: TypeParameterKind::Type,
            bounds: Default::default(),
        }]);
        let param_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: param_sym,
            name: "T".into(),
        });
        let item_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: item_sym,
            name: "Item".into(),
        });
        typed.push_domain_definition(DomainDefinition {
            symbol: domain_sym,
            name: "Bounded".into(),
            semantic_id,
            target_type: param_ref,
            type_parameters,
            ..Default::default()
        });

        let closed_id = typed
            .retain_domain_application(domain_sym, item_ref, &[])
            .expect("closed domain application");
        let open_id = typed
            .retain_domain_application(domain_sym, param_ref, &[])
            .expect("open domain application");

        let machine = MachineId::new(1).expect("1 is nonzero");
        let closed_instance = crate::body::DomainInstance {
            declaration: domain_sym,
            identity: closed_id,
        };
        let open_instance = crate::body::DomainInstance {
            declaration: domain_sym,
            identity: open_id,
        };

        // Missing prepared theory -> ForeignIdentity.
        {
            let program = Program::new(&typed, false);
            let err = program
                .domain_theory_in_scope(machine, closed_instance, None)
                .unwrap_err();
            assert_eq!(err.reason, RefusalReason::ForeignIdentity);
            assert_eq!(
                err.detail,
                "domain application is missing its prepared theory"
            );
        }

        // Open application outside schema scope -> Unsupported.
        {
            let program = Program::new(&typed, false);
            let err = program
                .domain_theory_in_scope(machine, open_instance, None)
                .unwrap_err();
            assert_eq!(err.reason, RefusalReason::Unsupported);
        }

        // Stage 04 preparation error recorded in application.theory -> ForeignIdentity.
        typed
            .applied_domain_applications
            .set_theory(0, Err("applied domain lost its declaration".to_owned()));
        {
            let program = Program::new(&typed, false);
            let err = program
                .domain_theory_in_scope(machine, closed_instance, None)
                .unwrap_err();
            assert_eq!(err.reason, RefusalReason::ForeignIdentity);
            assert_eq!(
                err.detail,
                "domain application preparation: applied domain lost its declaration"
            );
        }
    }

    #[test]
    fn domain_type_bounds_checks_copy_and_linear_carrier_multiplicities() {
        use crate::body::{RecordType, StorageShape, ValueType};
        use crate::read::Program;
        use crate::read::places::RecordSource;
        use crate::source_state::data::DataProperties;
        use language_core::Multiplicity;
        use semantic_vocabulary::SemanticDomainId;
        use terminal_psi::StructuralMultiplicity;

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                (SymbolKind::Domain, SymbolNameRef::Static("Plain")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("U")),
                (SymbolKind::Domain, SymbolNameRef::Static("MustConsume")),
            ],
        );
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let mut make_domain = |param_sym, domain_sym, name: &'static str, multiplicity| {
            let param_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
                symbol: param_sym,
                name: "T".into(),
            });
            let type_parameters = typed.data_type_parameters.insert_many([TypeParameter {
                symbol: param_sym,
                name: "T".into(),
                kind: TypeParameterKind::Type,
                bounds: DataProperties { multiplicity },
            }]);
            DomainDefinition {
                symbol: domain_sym,
                name: name.into(),
                semantic_id: SemanticDomainId(1),
                target_type: param_ref,
                type_parameters,
                ..Default::default()
            }
        };

        let copy_domain = make_domain(
            children.handle_at(0),
            children.handle_at(1),
            "Plain",
            Multiplicity::Unrestricted,
        );
        let linear_domain = make_domain(
            children.handle_at(2),
            children.handle_at(3),
            "MustConsume",
            Multiplicity::Linear,
        );

        let mut program = Program::new(&typed, false);
        let make_record = |program: &mut Program<'_>, name: &str, multiplicity| {
            let storage = program.push_record_row(
                RecordType {
                    multiplicity,
                    cleanup: None,
                    identity: name.into(),
                    shape: StorageShape::Record(Vec::new()),
                    requires: Vec::new(),
                    authored_layout: None,
                    has_erased_lifetimes: false,
                    erased: Vec::new(),
                },
                RecordSource {
                    constant_input_owner: None,
                    declaration: symbols::SymbolHandle::invalid(),
                    cleanup: None,
                    application: None,
                    region_owner: symbols::SymbolHandle::invalid(),
                    fields: Vec::new(),
                    cases: Vec::new(),
                    erased: Vec::new(),
                },
            );
            ValueType::record(storage)
        };

        let scalar = ValueType::Scalar(
            semantic_vocabulary::ScalarType::Boolean,
            crate::body::Qualification::NONE,
        );
        let copy_rec = make_record(
            &mut program,
            "CopyBox",
            StructuralMultiplicity::Unrestricted,
        );
        let affine_rec = make_record(&mut program, "AffineBox", StructuralMultiplicity::Affine);
        let linear_rec = make_record(&mut program, "Ticket", StructuralMultiplicity::Linear);

        let machine = MachineId::new(1).expect("1 is nonzero");
        let at = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);

        let copy_instance = crate::body::DomainInstance {
            declaration: copy_domain.symbol,
            identity: copy_domain.semantic_id,
        };
        let linear_instance = crate::body::DomainInstance {
            declaration: linear_domain.symbol,
            identity: linear_domain.semantic_id,
        };

        // `[copy]` admits scalars and `[copy]` records; rejects affine and `[linear]` records.
        program
            .domain_type_bounds(machine, copy_instance, &copy_domain, scalar, at)
            .expect("scalar satisfies [copy]");
        program
            .domain_type_bounds(machine, copy_instance, &copy_domain, copy_rec, at)
            .expect("[copy] record satisfies [copy]");
        for rejected in [affine_rec, linear_rec] {
            let err = program
                .domain_type_bounds(machine, copy_instance, &copy_domain, rejected, at)
                .unwrap_err();
            assert!(err.detail.contains("only a `copy` carrier"), "{err:?}");
        }

        // `[linear]` admits `[linear]` records; rejects scalars, `[copy]`, and affine records.
        program
            .domain_type_bounds(machine, linear_instance, &linear_domain, linear_rec, at)
            .expect("[linear] record satisfies [linear]");
        for rejected in [scalar, copy_rec, affine_rec] {
            let err = program
                .domain_type_bounds(machine, linear_instance, &linear_domain, rejected, at)
                .unwrap_err();
            assert!(err.detail.contains("only a `linear` carrier"), "{err:?}");
        }
    }

    #[test]
    fn form_domain_classifies_unexpanded_alias_and_unapplied_theory_as_foreign_identity() {
        use crate::body::{DomainInstance, ValueType};
        use crate::source_state::domain::DomainAliasDefinition;
        use crate::source_symbols::builtin_type_symbols;
        use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
        use symbols::BuiltinTypeAtom;

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let builtins = builtin_type_symbols();
        let base = builtins.len();
        let children = symbols.insert_children(
            root,
            builtins.into_iter().chain([
                (SymbolKind::Domain, SymbolNameRef::Static("Plain")),
                (SymbolKind::Domain, SymbolNameRef::Static("Alias")),
                (SymbolKind::Domain, SymbolNameRef::Static("Family")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
            ]),
        );
        let plain_sym = children.handle_at(base as u32);
        let alias_sym = children.handle_at(base as u32 + 1);
        let family_sym = children.handle_at(base as u32 + 2);
        let param_sym = children.handle_at(base as u32 + 3);

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let u32_atom =
            BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(32));
        let u32_sym = typed.symbols.builtin_atom_symbol(u32_atom).unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_sym,
            name: "u32".into(),
        });
        let plain_id = typed.semantic_domains.intern("Plain");
        let alias_id = typed.semantic_domains.intern("Alias");
        let family_id = typed.semantic_domains.intern("Family");
        let family_params = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: param_sym,
            name: "T".into(),
            kind: TypeParameterKind::Type,
            bounds: Default::default(),
        }]);
        typed.push_domain_definition(DomainDefinition {
            symbol: plain_sym,
            name: "Plain".into(),
            semantic_id: plain_id,
            target_type: u32_ref,
            ..Default::default()
        });
        typed.push_domain_definition(DomainDefinition {
            symbol: alias_sym,
            name: "Alias".into(),
            semantic_id: alias_id,
            target_type: u32_ref,
            alias: Some(DomainAliasDefinition {
                constituents: Vec::new(),
            }),
            ..Default::default()
        });
        let param_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: param_sym,
            name: "T".into(),
        });
        let family_def = DomainDefinition {
            symbol: family_sym,
            name: "Family".into(),
            semantic_id: family_id,
            target_type: param_ref,
            type_parameters: family_params,
            ..Default::default()
        };
        typed.push_domain_definition(family_def.clone());
        let applied_id = typed
            .retain_domain_application(family_sym, u32_ref, &[])
            .expect("closed domain application");
        // Broken Stage 04 handoff: prepared theory still carries unapplied type parameters.
        typed
            .applied_domain_applications
            .set_theory(0, Ok(family_def));

        let machine = MachineId::new(1).expect("1 is nonzero");
        let at = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let u32_val = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        ));
        let mut program = Program::new(&typed, false);

        // Positive twin: plain non-alias domain forms cleanly.
        program
            .declared_domain(
                machine,
                DomainInstance {
                    declaration: plain_sym,
                    identity: plain_id,
                },
                u32_val,
                at,
            )
            .expect("plain domain forms");

        // Unexpanded alias -> ForeignIdentity.
        let alias_err = program
            .declared_domain(
                machine,
                DomainInstance {
                    declaration: alias_sym,
                    identity: alias_id,
                },
                u32_val,
                at,
            )
            .unwrap_err();
        assert_eq!(alias_err.reason, RefusalReason::ForeignIdentity);

        // Prepared theory retaining type parameters -> ForeignIdentity.
        let unapplied_err = program
            .declared_domain(
                machine,
                DomainInstance {
                    declaration: family_sym,
                    identity: applied_id,
                },
                u32_val,
                at,
            )
            .unwrap_err();
        assert_eq!(unapplied_err.reason, RefusalReason::ForeignIdentity);
    }
}
