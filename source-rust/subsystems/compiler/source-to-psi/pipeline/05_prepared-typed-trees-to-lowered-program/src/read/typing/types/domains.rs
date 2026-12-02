//! Reading domain theories, domain instances, refinements, and carrier eligibility.

use semantic_vocabulary::MachineId;
use terminal_check_tables::Checked;

use super::{DomainSpelling, DomainUse, Reading, TypeTruth};
use crate::Unserved;
use crate::body::{Qualification, ValueType};
use crate::read::Program;
use crate::read::refuse_at;
use crate::source_state::expression::ExpressionNode;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};

impl<'t> Program<'t> {
    pub(in crate::read) fn rigid_source_scope(
        &self,
    ) -> std::sync::Arc<crate::source_state::SourceTypeScope> {
        if self.scope.iter().any(|(binder, value)| {
            matches!(value, ValueType::Rigid(_))
                && !self.source_scope.rigid_parameters.contains(binder)
        }) {
            let mut extended = (*self.source_scope).clone();
            extended.rigid_parameters.extend(self.scope.iter().filter_map(
                |(binder, value)| matches!(value, ValueType::Rigid(_)).then_some(*binder),
            ));
            std::sync::Arc::new(extended)
        } else {
            self.source_scope.clone()
        }
    }

    /// An application carries its prepared theory, not permission to replace
    /// an unavailable one with the family's unapplied predicate.
    pub(crate) fn domain_theory(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
    ) -> Checked<&'t crate::source_state::domain::DomainDefinition> {
        if self.reading_schema || self.is_generic_check_form() {
            let scope = self.rigid_source_scope();
            return self.domain_theory_in_scope(id, domain, Some(scope.as_ref()));
        }
        let scope = self.source_scope.as_ref();
        // An erased package can retain Resident<P, S> on its stored carrier.
        // Only hidden types bound in this exact declaration or opening can
        // justify a symbolic application when reading an ordinary machine.
        let scoped_package = self
            .typed
            .domain_application(domain.declaration, domain.identity)
            .filter(|application| !application.is_closed)
            .is_some_and(|application| {
                let mut hidden = crate::source_state::SourceTypeScope::default();
                for frame in std::iter::successors(Some(scope), |frame| frame.parent.as_deref()) {
                    hidden.rigid_parameters.extend(
                        frame
                            .rigid_parameters
                            .iter()
                            .copied()
                            .filter(|parameter| self.is_package_witness_symbol(*parameter)),
                    );
                }
                !hidden.rigid_parameters.is_empty()
                    && application
                        .arguments
                        .iter()
                        .all(|argument| hidden.admits_argument(self.typed, *argument))
            });
        self.domain_theory_in_scope(id, domain, scoped_package.then_some(scope))
    }

    /// A generic schema quantifies its own indices. Their prepared application
    /// can be read symbolically when all arguments are in scope and substitution
    /// preserves their identity. Concrete code still needs its own closed row.
    pub(crate) fn domain_theory_in_scope(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        scope: Option<&crate::source_state::SourceTypeScope>,
    ) -> Checked<&'t crate::source_state::domain::DomainDefinition> {
        if let Some(application) = self
            .typed
            .domain_application(domain.declaration, domain.identity)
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
                            && (definition.facts.is_empty()
                                || self
                                    .typed
                                    .domain_definition_for_instance(
                                        domain.declaration,
                                        domain.identity,
                                    )
                                    .is_some())
                    });
                application.arguments.iter().all(|argument| {
                    let retained = self.typed.normalized_type_identity(*argument);
                    retained.is_valid()
                        && scope.admits_argument(self.typed, *argument)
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
        if let Some(definition) = self
            .typed
            .domain_definition_for_instance(domain.declaration, domain.identity)
        {
            return Ok(definition);
        }
        let mut refusal = refuse_at(
            id,
            Unserved::Type("domain application without its prepared theory"),
        );
        if let Some(application) = self
            .typed
            .domain_application(domain.declaration, domain.identity)
            && let Some(Err(reason)) = &application.theory
        {
            refusal.detail = format!("domain application preparation: {reason}");
        }
        Err(refusal)
    }
}

impl Program<'_> {
    /// Resolve a forwarded domain telescope to its prepared application in the
    /// supplying scope. An out-of-scope argument still owes the ordinary check.
    pub(in crate::read) fn supplied_domain_instance(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
    ) -> Checked<crate::body::DomainInstance> {
        let typed = self.typed;
        let Some(application) = typed
            .domain_application(domain.declaration, domain.identity)
            .filter(|application| !application.is_closed)
        else {
            return Ok(domain);
        };
        let scope = &self.source_scope;
        let mut arguments = Vec::with_capacity(application.arguments.len());
        let mut resolved_identities = Vec::with_capacity(application.arguments.len());
        let mut exact_handles = true;
        let mut canonicalized_rigid = false;
        for &argument in &application.arguments {
            let mut held = scope
                .supplied_type_reference(typed, argument)
                .map_err(|detail| refuse_at(id, Unserved::Type(detail)))?;
            if held.reference == argument
                && let TypeReferenceNode::Named { symbol, .. } =
                    typed.type_reference_table.type_reference(argument)
                && symbol.is_valid()
                && typed.symbols.get(*symbol).kind == symbols::SymbolKind::TypeParameter
                && let Ok(expected) = typed.normalized_hermetic_symbol_identity(*symbol)
            {
                let mut frame = Some(scope.as_ref());
                while let Some(current) = frame {
                    if let Some((_, replacement)) =
                        current.substitutions.iter().find(|(binder, _)| {
                            typed.symbols.get(*binder).kind == symbols::SymbolKind::TypeParameter
                                && typed.normalized_hermetic_symbol_identity(*binder).ok().as_deref()
                                    == Some(expected.as_str())
                        })
                    {
                        let parent = current.parent.clone().unwrap_or_default();
                        held = parent
                            .supplied_type_reference(typed, *replacement)
                            .map_err(|detail| refuse_at(id, Unserved::Type(detail)))?;
                        break;
                    }
                    frame = current.parent.as_deref();
                }
            }
            if let Some(canonical) = self.canonical_rigid_type_reference(held.reference) {
                let identity = typed.normalized_type_identity(canonical);
                if !identity.is_valid() {
                    return Ok(domain);
                }
                if canonical != held.reference {
                    canonicalized_rigid = true;
                }
                arguments.push(canonical);
                resolved_identities.push(identity);
                continue;
            }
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
        let definition = typed.domain_definition(domain.declaration).ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Type("forwarded domain without its declaration"),
            )
        })?;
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
            if !exact_handles || canonicalized_rigid {
                return Ok(domain);
            }
            if handle_label.is_err() {
                return Err(refuse_at(
                    id,
                    Unserved::Type("forwarded domain without its complete coordinate"),
                ));
            }
            return Err(refuse_at(
                id,
                Unserved::Type("forwarded domain without its prepared application"),
            ));
        };
        Ok(crate::body::DomainInstance {
            declaration: domain.declaration,
            identity,
        })
    }

    fn canonical_rigid_type_reference(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<TypeReferenceHandle> {
        if !reference.is_valid() {
            return None;
        }
        let TypeReferenceNode::Named { symbol, .. } =
            self.typed.type_reference_table.type_reference(reference)
        else {
            return None;
        };
        if !symbol.is_valid()
            || !self.typed.symbols.symbols().nodes().is_valid(*symbol)
            || self.typed.symbols.get(*symbol).kind != symbols::SymbolKind::TypeParameter
        {
            return None;
        }
        let (_, bound) = self
            .scope
            .iter()
            .find(|(binder, _)| binder == symbol)
            .or_else(|| {
                let expected = self.typed.normalized_hermetic_symbol_identity(*symbol).ok()?;
                self.scope.iter().find(|(binder, _)| {
                    self.typed.symbols.get(*binder).kind == symbols::SymbolKind::TypeParameter
                        && self
                            .typed
                            .normalized_hermetic_symbol_identity(*binder)
                            .ok()
                            .as_deref()
                            == Some(expected.as_str())
                })
            })?;
        let ValueType::Rigid(rigid) = *bound else {
            return None;
        };
        let known = self
            .rigid_storage
            .get(usize::try_from(rigid.0).ok()?)
            .and_then(Option::as_ref)?;
        Some(known.reference)
    }

    pub(in crate::read) fn with_refinement(
        &self,
        id: MachineId,
        mut domains: crate::body::DomainSet,
        mut member: crate::body::DomainInstance,
    ) -> Checked<crate::body::DomainSet> {
        while !domains.contains(member) {
            let definition = self.domain_theory(id, member)?;
            domains = domains
                .with(member)
                .ok_or_else(|| refuse_at(id, Unserved::Type("more than four declared domains")))?;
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

    /// One intermediate coordinate of a simultaneous cast. Its displayed
    /// domains need a complete carrier only at the input and result of the run.
    pub(in crate::read) fn cast_coordinate_type(
        &mut self,
        id: MachineId,
        handle: TypeReferenceHandle,
    ) -> Checked<ValueType> {
        if let TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } = self.typed.type_reference_table.type_reference(handle)
        {
            let carrier = self.value_type(id, *base_type)?;
            let qualification =
                self.type_qualification(id, carrier, *constraints, DomainSpelling::CastCoordinate)?;
            return carrier
                .qualified(qualification)
                .ok_or_else(|| refuse_at(id, Unserved::Type("domain on a type parameter")));
        }
        self.value_type(id, handle)
    }

    pub(crate) fn is_core_policy_marker(&self, domain: crate::body::DomainInstance) -> bool {
        self.typed
            .domain_definition(domain.declaration)
            .is_some_and(|definition| {
                matches!(
                    self.typed.core_vocabulary(definition.symbol),
                    Some(
                        language_core::core_vocabulary::CoreVocabulary::WrappingPolicy
                            | language_core::core_vocabulary::CoreVocabulary::SaturatingPolicy
                            | language_core::core_vocabulary::CoreVocabulary::TrappingPolicy
                    )
                )
            })
    }

    /// Read a scalar domain cast's result without forming a new domain or
    /// storage representation. Its carrier and retained domains must come
    /// from the already checked operand; additions need establishment proof.
    pub(in crate::read) fn scalar_domain_cast_type(
        &self,
        id: MachineId,
        handle: TypeReferenceHandle,
        before: ValueType,
    ) -> Checked<ValueType> {
        let after = self.qualified_scalar_type(id, handle)?;
        if before.qualified(Qualification::NONE) != after.qualified(Qualification::NONE) {
            return Err(refuse_at(
                id,
                Unserved::Typing("domain cast entry that changes the carrier"),
            ));
        }
        if after.qualification().domains.members().any(|domain| {
            !before.qualification().domains.contains(domain) && !self.is_core_policy_marker(domain)
        }) {
            return Err(refuse_at(
                id,
                Unserved::Contract("domain establishment in a clause term"),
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
                    return carrier.qualified(qualification).ok_or_else(|| {
                        refuse_at(id, Unserved::Type("domain on a type parameter"))
                    });
                }
                TypeReferenceNode::Named { symbol, .. } => {
                    if let Some((_, bound @ ValueType::Scalar(..))) =
                        self.scope.iter().find(|(binder, _)| binder == symbol)
                    {
                        return Ok(*bound);
                    }
                }
                _ => {}
            }
        }
        self.scalar_type(id, handle).map(ValueType::plain)
    }

    /// Rejects a type whose domain name no domain visible from its source
    /// has, as typing classified it: `state_contracts.md`, "Statements after
    /// a call that never returns": "an unknown machine name or malformed
    /// type is an error wherever it appears". A name typing did not bind but
    /// that some visible domain has (a domain of another carrier, two
    /// visible candidates) is left to `declared_domain`, which refuses what
    /// it does not read.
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

    /// Whether the checker reads the declared domain `domain` on `carrier`:
    /// it must be a domain of exactly that carrier (domains.md,
    /// "Carrier-exact membership": "form membership against the domain's
    /// exact resolved applied carrier"), with nothing typing left unserved
    /// on it.
    ///
    /// A domain whose meaning is not on its own declaration is refused by
    /// name until the checker reads that meaning: an alias (its expansion),
    /// a child (a type carrying it carries every ancestor), an indexed or
    /// carrier-generic family (its application), and a domain that selects
    /// a cleanup machine.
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
        let declaration = typed.domain_definition(domain.declaration).ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Type("domain application lost its declaring family"),
            )
        })?;
        self.domain_type_bounds(id, declaration, carrier, at)?;
        self.check_domain_carrier_eligibility(id, domain, definition, at)?;
        if definition.alias.is_some() {
            return unserved("constrained by a domain alias");
        }
        if !typed.domain_type_parameters(definition).is_empty()
            || !definition.index_arguments.is_empty()
        {
            return unserved("constrained by a generic or indexed domain family");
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
            && subject_record == plain_record
        {
            crate::read::places::with_regions(subject, plain_regions)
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
            required.domains = required
                .domains
                .with(instance)
                .ok_or_else(|| refuse_at(id, Unserved::Type("more than four declared domains")))?;
        }
        if required.policy.is_some() {
            return unserved("a domain declared on an arithmetic-policy-qualified carrier");
        }
        let same_rigid_record_carrier = matches!(
            (subject.qualified(Qualification::NONE), plain),
            (Some(ValueType::Record(r_sub, _, reg_sub)), ValueType::Record(r_plain, _, reg_plain))
                if reg_sub == reg_plain
                    && self.same_rigid_record_carrier(r_sub, r_plain, &mut Vec::new())
        );
        if subject.qualified(Qualification::NONE) != Some(plain)
            && !same_rigid_record_carrier
            && !self.represented_domain_carrier(id, plain, subject, definition)?
        {
            return unserved("constrained by a domain declared on another carrier");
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
                    source: self.rigid_source_scope(),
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
        let Some(layout) = self
            .record_sources
            .get(record)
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
            return unserved("domain application lost its declaring family");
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

    fn same_rigid_value_type(
        &self,
        left: ValueType,
        right: ValueType,
        visited: &mut Vec<(semantic_vocabulary::StructuralTypeId, semantic_vocabulary::StructuralTypeId)>,
    ) -> bool {
        if left == right {
            return true;
        }
        match (left, right) {
            (
                ValueType::Record(r_left, q_left, reg_left),
                ValueType::Record(r_right, q_right, reg_right),
            ) => {
                q_left == q_right
                    && reg_left == reg_right
                    && self.same_rigid_record_carrier(r_left, r_right, visited)
            }
            _ => false,
        }
    }

    fn same_rigid_record_carrier(
        &self,
        left: semantic_vocabulary::StructuralTypeId,
        right: semantic_vocabulary::StructuralTypeId,
        visited: &mut Vec<(semantic_vocabulary::StructuralTypeId, semantic_vocabulary::StructuralTypeId)>,
    ) -> bool {
        if left == right || visited.contains(&(left, right)) {
            return true;
        }
        visited.push((left, right));
        let Some((left_record, right_record)) =
            self.records.get(left).zip(self.records.get(right))
        else {
            return false;
        };
        if left_record.multiplicity != right_record.multiplicity {
            return false;
        }
        let same_declaration = self
            .record_sources
            .get(left)
            .zip(self.record_sources.get(right))
            .is_some_and(|(sub, pl)| {
                sub.declaration == pl.declaration
                    || self
                        .typed
                        .normalized_hermetic_symbol_identity(sub.declaration)
                        .ok()
                        .zip(self.typed.normalized_hermetic_symbol_identity(pl.declaration).ok())
                        .is_some_and(|(a, b)| a == b)
            });
        if !same_declaration {
            return false;
        }
        let same_fields = |a: &[crate::body::RecordField], b: &[crate::body::RecordField], visited: &mut Vec<_>| {
            a.len() == b.len()
                && a.iter().zip(b).all(|(fa, fb)| {
                    fa.identity == fb.identity
                        && fa.byte_predicates == fb.byte_predicates
                        && self.same_rigid_value_type(fa.value_type, fb.value_type, visited)
                })
        };
        match (&left_record.shape, &right_record.shape) {
            (crate::body::StorageShape::Record(a), crate::body::StorageShape::Record(b)) => {
                same_fields(a, b, visited)
            }
            (crate::body::StorageShape::Sum(a), crate::body::StorageShape::Sum(b)) => {
                a.len() == b.len()
                    && a.iter().zip(b).all(|(ca, cb)| {
                        ca.identity == cb.identity && same_fields(&ca.fields, &cb.fields, visited)
                    })
            }
            (
                crate::body::StorageShape::Reference {
                    referent: ra,
                    access: aa,
                },
                crate::body::StorageShape::Reference {
                    referent: rb,
                    access: ab,
                },
            ) => aa == ab && self.same_rigid_record_carrier(*ra, *rb, visited),
            (
                crate::body::StorageShape::ElementView {
                    element: ea,
                    qualification: qa,
                    access: aa,
                },
                crate::body::StorageShape::ElementView {
                    element: eb,
                    qualification: qb,
                    access: ab,
                },
            ) => qa == qb && aa == ab && self.same_rigid_record_carrier(*ea, *eb, visited),
            (
                crate::body::StorageShape::FixedArray {
                    element: ea,
                    qualification: qa,
                    length: la,
                },
                crate::body::StorageShape::FixedArray {
                    element: eb,
                    qualification: qb,
                    length: lb,
                },
            ) => qa == qb && la == lb && self.same_rigid_record_carrier(*ea, *eb, visited),
            (a, b) => a == b,
        }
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
                _ => None,
            })
            .map_or(
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                |written| crate::SourceOrigin::of(written.source_span),
            )
    }

    /// Whether `carrier` meets the type bounds the domain family
    /// `declaration` puts on its carrier parameter (ownership.md, "type
    /// properties": `domain<T [copy]> T::Plain` admits only a `copy` `T`).
    ///
    /// The carrier is judged by the record the reader built from its exact
    /// declaration, so another package's `data` with the same name never
    /// answers for it. A carrier that is not `copy` breaks the rule and is
    /// rejected where the type names the domain. Only `[copy]` on the
    /// carrier parameter itself is read: a `[linear]` or `carry(...)` bound,
    /// or a bound on another parameter, is refused by name until the reader
    /// judges it.
    pub(super) fn domain_type_bounds(
        &self,
        id: MachineId,
        declaration: &crate::source_state::domain::DomainDefinition,
        carrier: ValueType,
        at: crate::SourceOrigin,
    ) -> Checked<()> {
        let unserved = |what| Err(refuse_at(id, Unserved::Type(what)));
        let typed = self.typed;
        for parameter in typed.domain_type_parameters(declaration) {
            if parameter.bounds == crate::source_state::data::DataProperties::default() {
                continue;
            }
            let names_carrier = parameter.kind
                == crate::source_state::data::TypeParameterKind::Type
                && matches!(
                    typed.type_reference_table.type_reference(declaration.target_type),
                    TypeReferenceNode::Named { symbol, .. } if *symbol == parameter.symbol
                );
            let copy_bound = crate::source_state::data::DataProperties {
                multiplicity: language_core::Multiplicity::Unrestricted,
            };
            if !names_carrier || parameter.bounds != copy_bound {
                return unserved("domain application needs its declared type bounds");
            }
            let copies = match carrier {
                ValueType::Scalar(..) => true,
                ValueType::Record(record, _, _) => self.data_type(id, record)?.is_copyable(),
                ValueType::Rigid(_) => return unserved("domain on a type parameter"),
            };
            if !copies {
                return Err(crate::reject(
                    id,
                    at,
                    format!(
                        "the domain `{}` admits only a `copy` carrier, and this carrier is not \
                         `copy`: a type argument must meet the bounds of the parameter it fills",
                        declaration.name.as_str(),
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Check every static carrier-eligibility conjunct of an applied domain
    /// before admitting the application or reading its value predicates.
    /// `generics.md`, "Integer carrier constraints": failure rejects the
    /// application as invalid, never as an empty domain; conjunct position
    /// does not matter.
    pub(super) fn check_domain_carrier_eligibility(
        &mut self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        definition: &crate::source_state::domain::DomainDefinition,
        at: crate::SourceOrigin,
    ) -> Checked<()> {
        use crate::source_state::domain::ProofFact;
        use crate::source_state::expression::BinaryOperator;

        let table = &self.typed.expression_table;
        let facts = self.typed.proof_facts.span_or_empty(definition.facts);
        let mut conjuncts = Vec::new();
        for fact in facts {
            let ProofFact::Expression(expression) = fact else {
                continue;
            };
            let mut pending = vec![*expression];
            while let Some(current) = pending.pop() {
                if !current.is_valid() {
                    continue;
                }
                if let ExpressionNode::Binary(binary) = table.expression(current)
                    && binary.operator == BinaryOperator::And
                    && self.clause_truth(current).is_none()
                {
                    pending.push(binary.right);
                    pending.push(binary.left);
                } else {
                    conjuncts.push(current);
                }
            }
        }
        for conjunct in conjuncts {
            match self.read_static_truth(id, definition.symbol, conjunct, Reading::Clause)? {
                Some(TypeTruth::Known(true)) => {}
                Some(TypeTruth::Known(false)) => {
                    return Err(crate::reject(
                        id,
                        at,
                        format!(
                            "the carrier does not satisfy admission requirement `{}` of domain \
                             {}: an ineligible carrier application is rejected, not an empty \
                             domain",
                            table.display_name(conjunct),
                            self.domain_named(domain),
                        ),
                    ));
                }
                Some(TypeTruth::Open) if !self.reading_schema => {
                    return Err(crate::reject(
                        id,
                        at,
                        format!(
                            "the generic body does not establish admission requirement `{}` of \
                             domain {} for its type parameter",
                            table.display_name(conjunct),
                            self.domain_named(domain),
                        ),
                    ));
                }
                Some(TypeTruth::Open) | None => {}
            }
        }
        Ok(())
    }
}
