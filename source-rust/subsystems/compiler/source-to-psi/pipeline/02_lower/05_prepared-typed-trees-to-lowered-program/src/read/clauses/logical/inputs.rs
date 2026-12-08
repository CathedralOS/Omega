use super::*;

impl Inputs {
    pub(super) fn prepare(
        typed: &TypedTrees,
        machine: MachineId,
        parameters: arena::RootRows<'_, StateParameter>,
        origins: &[usize],
        model: Option<&CallableAddressModel>,
        member_arena: &mut Arena<SymbolHandle>,
    ) -> Checked<Self> {
        if parameters.len() != origins.len() {
            return Err(identity(
                machine,
                "logical input projection arity does not match parameter count",
            ));
        }
        let mut result = Self::default();
        for (ordinal, (parameter, origin)) in parameters.iter().zip(origins).enumerate() {
            if !typed.symbols.symbols().nodes().is_valid(parameter.symbol) {
                return Err(identity(
                    machine,
                    "logical parameter without an exact declaration",
                ));
            }
            if parameter.relevance != language_core::BindingRelevance::Relevant {
                return Err(refuse_at(
                    machine,
                    Unserved::Parameter("erased logical input without supplied evidence"),
                ));
            }
            result.origins.push(CallableInputOrigin {
                occurrence: ParameterOccurrence {
                    ordinal,
                    symbol: parameter.symbol,
                },
                projected_from: *origin,
            });
            let observed = result.input_type(
                typed,
                machine,
                parameter.type_reference,
                SymbolPath {
                    root: parameter.symbol,
                    members: HandleSpan::empty(),
                },
                *origin,
                None,
                model,
                member_arena,
                &mut Vec::new(),
            )?;
            result
                .parameter_mutable
                .push(is_mutable_reference(observed));
        }
        result.membership_lookup = (0..result.memberships.len()).collect();
        result.membership_lookup.sort_unstable_by(|left, right| {
            let left = &result.memberships[*left];
            let right = &result.memberships[*right];
            path_order(member_arena, left.subject, right.subject)
                .then_with(|| symbol_order(left.domain.symbol, right.domain.symbol))
                .then_with(|| left.domain.semantic_id.0.cmp(&right.domain.semantic_id.0))
        });
        result.lookup = (0..result.leaves.len()).collect();
        result.lookup.sort_unstable_by(|left, right| {
            path_order(
                member_arena,
                result.leaves[*left].path,
                result.leaves[*right].path,
            )
        });
        if result.lookup.windows(2).any(|pair| {
            path_order(
                member_arena,
                result.leaves[pair[0]].path,
                result.leaves[pair[1]].path,
            )
            .is_eq()
        }) {
            return Err(identity(machine, "duplicate logical input occurrence"));
        }
        Ok(result)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn input_type(
        &mut self,
        typed: &TypedTrees,
        machine: MachineId,
        reference: TypeReferenceHandle,
        subject: SymbolPath,
        origin: usize,
        observed_through: Option<language_core::ReferenceAccess>,
        model: Option<&CallableAddressModel>,
        member_arena: &mut Arena<SymbolHandle>,
        expanding: &mut Vec<SymbolHandle>,
    ) -> Checked<Option<language_core::ReferenceAccess>> {
        if !typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err(identity(
                machine,
                "logical input has an invalid type reference handle",
            ));
        }
        if let TypeReferenceNode::Named { symbol, .. } =
            typed.type_reference_table.type_reference(reference)
            && !typed.symbols.symbols().nodes().is_valid(*symbol)
        {
            return Err(identity(
                machine,
                "logical input names an unresolved declaration",
            ));
        }
        let observed_through = match typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let declared = typed.type_reference_table.constraints(*constraints);
                if declared.len() != constraints.len() {
                    return Err(identity(
                        machine,
                        "logical constraint span is out of bounds",
                    ));
                }
                validate_arithmetic_policies(typed, machine, *base_type, *constraints)?;
                let observed_through = self.input_type(
                    typed,
                    machine,
                    *base_type,
                    subject,
                    origin,
                    observed_through,
                    model,
                    member_arena,
                    expanding,
                )?;
                for constraint in declared {
                    let domain = match constraint {
                        TypeConstraintNode::Domain(domain) => domain,
                        TypeConstraintNode::Named(_) => {
                            return Err(crate::reject(
                                machine,
                                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                                "this type constraint names no visible domain declaration",
                            ));
                        }
                        TypeConstraintNode::ArithmeticDomain(_) => continue,
                    };
                    self.add_domain_constraint(
                        typed,
                        machine,
                        domain,
                        subject,
                        origin,
                        observed_through,
                        member_arena,
                        expanding,
                        &mut Vec::new(),
                    )?;
                }
                observed_through
            }
            TypeReferenceNode::Reference {
                access: language_core::ReferenceAccess::WriteOnly,
                ..
            } => {
                return Err(crate::reject(
                    machine,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    "write-only input has no readable entry snapshot",
                ));
            }
            TypeReferenceNode::Reference {
                referee, access, ..
            } => self.input_type(
                typed,
                machine,
                *referee,
                subject,
                origin,
                merge_reference_access(observed_through, *access),
                model,
                member_arena,
                expanding,
            )?,
            TypeReferenceNode::Slice { .. } => {
                if observed_through.is_none() {
                    return Err(crate::reject(
                        machine,
                        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                        "a slice input must be borrowed behind a reference",
                    ));
                }
                // Formation checked the exact slice type. Keep its source occurrence
                // and mutability; an opaque slice contributes no scalar premise to
                // refinement, while mutable slices still block post-state reuse.
                observed_through
            }
            TypeReferenceNode::FixedArray { .. } => observed_through,
            TypeReferenceNode::Unit => observed_through,
            TypeReferenceNode::Named { symbol, .. }
                if typed.symbols.builtin_type_atom(*symbol).is_some() =>
            {
                self.leaves.push(Leaf {
                    path: subject,
                    scalar: scalar_type(
                        typed,
                        machine,
                        reference,
                        MathematicalAddressContext::Binding(model),
                    )?,
                    origin,
                    mutable_reference: is_mutable_reference(observed_through),
                });
                observed_through
            }
            TypeReferenceNode::Named { symbol, .. } => {
                if let Some(declaration) = typed.data_definition_by_symbol(*symbol) {
                    self.expand_data_fields(
                        typed,
                        machine,
                        declaration,
                        None,
                        subject,
                        origin,
                        observed_through,
                        model,
                        member_arena,
                        expanding,
                    )?;
                    observed_through
                } else if let Some(alias) = typed
                    .type_aliases()
                    .iter()
                    .find(|alias| alias.symbol == *symbol && alias.type_parameters.is_empty())
                {
                    if expanding.contains(symbol) {
                        return Err(crate::reject(
                            machine,
                            SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                            format!("type alias cycle through `{}`", alias.name),
                        ));
                    }
                    expanding.push(*symbol);
                    let result = self.input_type(
                        typed,
                        machine,
                        alias.expansion,
                        subject,
                        origin,
                        observed_through,
                        model,
                        member_arena,
                        expanding,
                    );
                    expanding.pop();
                    result?
                } else {
                    let no_span = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
                    return Err(match typed.symbols.get(*symbol).kind {
                        symbols::SymbolKind::TypeAlias | symbols::SymbolKind::TypeParameter => {
                            refuse_at(
                                machine,
                                Unserved::Type("logical input without a data declaration"),
                            )
                        }
                        symbols::SymbolKind::Trait => crate::reject(
                            machine,
                            no_span,
                            "expected a value type, not a boundary or trait declaration",
                        ),
                        _ => identity(machine, "logical input lost its data declaration"),
                    });
                }
            }
            TypeReferenceNode::Generic { .. }
                if typed.layout_storage_arguments(reference).is_some() =>
            {
                let storage = typed
                    .layout_storage_arguments(reference)
                    .expect("layout storage arguments checked above");
                self.input_type(
                    typed,
                    machine,
                    storage.semantic_type,
                    subject,
                    origin,
                    observed_through,
                    model,
                    member_arena,
                    expanding,
                )?
            }
            TypeReferenceNode::Generic { .. }
                if typed.data_application_is_closed(reference)
                    && typed.data_application_definition(reference).is_some() =>
            {
                let declaration = typed
                    .data_application_definition(reference)
                    .expect("closed generic data application checked above");
                if let Some(template) = typed.data_definition_by_symbol(declaration.symbol)
                    && typed
                        .data_type_parameters(template)
                        .iter()
                        .any(|parameter| {
                            !matches!(
                                parameter.kind,
                                crate::source_state::data::TypeParameterKind::Type
                                    | crate::source_state::data::TypeParameterKind::Const { .. }
                                    | crate::source_state::data::TypeParameterKind::Value { .. }
                            )
                        })
                {
                    return Err(refuse_at(
                        machine,
                        Unserved::Type("recursive, open or quotient logical input"),
                    ));
                }
                self.expand_data_fields(
                    typed,
                    machine,
                    declaration,
                    Some((declaration.symbol, reference)),
                    subject,
                    origin,
                    observed_through,
                    model,
                    member_arena,
                    expanding,
                )?;
                observed_through
            }
            TypeReferenceNode::ConstExpression(_) => {
                return Err(crate::reject(
                    machine,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    "const expression cannot be used as a value type",
                ));
            }
            _ => {
                return Err(refuse_at(machine, Unserved::Type("logical input shape")));
            }
        };
        Ok(observed_through)
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_data_fields(
        &mut self,
        typed: &TypedTrees,
        machine: MachineId,
        declaration: &crate::source_state::data::DataDefinition,
        generic_instance: Option<(SymbolHandle, TypeReferenceHandle)>,
        subject: SymbolPath,
        origin: usize,
        observed_through: Option<language_core::ReferenceAccess>,
        model: Option<&CallableAddressModel>,
        member_arena: &mut Arena<SymbolHandle>,
        expanding: &mut Vec<SymbolHandle>,
    ) -> Checked<()> {
        if generic_instance.is_some() && !declaration.type_parameters.is_empty() {
            return Err(identity(
                machine,
                "prepared generic logical data application retains unapplied type parameters",
            ));
        }
        if expanding.contains(&declaration.symbol)
            || declaration.quotient.is_some()
            || !declaration.type_parameters.is_empty()
            || !declaration.conformance_bounds.is_empty()
            || declaration.supply_mode != language_core::DataSupplyMode::CheckedShape
        {
            return Err(refuse_at(
                machine,
                Unserved::Type("recursive, open or quotient logical input"),
            ));
        }
        let members = typed.data_members(declaration);
        if members.len() != declaration.members.len() {
            return Err(identity(
                machine,
                "logical data member span is out of bounds",
            ));
        }
        expanding.push(declaration.symbol);
        for member in members {
            let DataMember::Field(field) = member else {
                expanding.pop();
                return Err(refuse_at(machine, Unserved::Type("logical case input")));
            };
            if field.relevance != language_core::BindingRelevance::Relevant {
                expanding.pop();
                return Err(refuse_at(machine, Unserved::Type("erased logical field")));
            }
            if !typed.symbols.symbols().nodes().is_valid(field.symbol) {
                expanding.pop();
                return Err(identity(
                    machine,
                    "logical field without an exact declaration",
                ));
            }
            let mut fields = symbol_members(member_arena, subject).to_vec();
            fields.push(field.symbol);
            let path = SymbolPath {
                root: subject.root,
                members: member_arena.insert_many(fields),
            };
            if let Err(err) = self.input_type(
                typed,
                machine,
                field.type_reference,
                path,
                origin,
                observed_through,
                model,
                member_arena,
                expanding,
            ) {
                expanding.pop();
                return Err(err);
            }
        }
        expanding.pop();
        self.theory.push(Theory {
            subject,
            symbol: declaration.predicate_subject_symbol,
            facts: declaration.requires_facts,
            generic_instance,
        });
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn add_domain_constraint(
        &mut self,
        typed: &TypedTrees,
        machine: MachineId,
        domain: &DomainConstraint,
        subject: SymbolPath,
        origin: usize,
        observed_through: Option<language_core::ReferenceAccess>,
        member_arena: &mut Arena<SymbolHandle>,
        expanding: &mut Vec<SymbolHandle>,
        expanding_domains: &mut Vec<(SymbolHandle, semantic_vocabulary::SemanticDomainId)>,
    ) -> Checked<()> {
        if domain.subject != crate::source_state::types::DomainConstraintSubject::Declared {
            return Err(refuse_at(
                machine,
                Unserved::Contract(
                    "non-declaration input qualification needs its own logical theory",
                ),
            ));
        }
        if let Some(application) = typed.domain_application(domain.symbol, domain.semantic_id)
            && !application.is_closed
        {
            return Err(refuse_at(
                machine,
                Unserved::Contract("open applied logical domain theory"),
            ));
        }
        let definition =
            match typed.domain_definition_for_instance(domain.symbol, domain.semantic_id) {
                Some(definition) => definition,
                None => {
                    if let Some(application) =
                        typed.domain_application(domain.symbol, domain.semantic_id)
                        && let Some(Err(reason)) = &application.theory
                    {
                        return Err(identity(
                            machine,
                            &format!("domain application preparation: {reason}"),
                        ));
                    }
                    return Err(identity(
                        machine,
                        "logical domain is missing its prepared declaration",
                    ));
                }
            };
        let key = (domain.symbol, domain.semantic_id);
        if expanding_domains.contains(&key) {
            return Err(crate::reject(
                machine,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                format!("domain cycle through `{}`", definition.name),
            ));
        }
        if let Some(alias) = &definition.alias {
            if !definition.type_parameters.is_empty() {
                return Err(identity(
                    machine,
                    "prepared logical domain alias retains unapplied type parameters",
                ));
            }
            if alias.constituents.is_empty() {
                return Err(crate::reject(
                    machine,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    format!(
                        "domain alias `{}` must name at least one constituent",
                        definition.name
                    ),
                ));
            }
            if !definition.index_arguments.is_empty()
                || !definition.facts.is_empty()
                || definition.access_policy.is_some()
                || definition.classification.is_some()
                || !definition.semantic_roles.is_empty()
                || definition.cleanup_selection.is_some()
                || !definition.operators.is_empty()
            {
                return Err(refuse_at(
                    machine,
                    Unserved::Contract("applied or aliased logical domain theory"),
                ));
            }
            expanding_domains.push(key);
            for constituent in &alias.constituents {
                let Some(member_def) = typed.domain_definition(constituent.domain_symbol) else {
                    expanding_domains.pop();
                    return Err(identity(
                        machine,
                        "logical domain alias constituent lost its declaration",
                    ));
                };
                let semantic_id = if constituent.semantic_domain.is_valid() {
                    constituent.semantic_domain
                } else {
                    member_def.semantic_id
                };
                let member_domain = DomainConstraint {
                    subject: crate::source_state::types::DomainConstraintSubject::Declared,
                    symbol: constituent.domain_symbol,
                    name: member_def.name.clone(),
                    semantic_id,
                    ..Default::default()
                };
                if let Err(err) = self.add_domain_constraint(
                    typed,
                    machine,
                    &member_domain,
                    subject,
                    origin,
                    observed_through,
                    member_arena,
                    expanding,
                    expanding_domains,
                ) {
                    expanding_domains.pop();
                    return Err(err);
                }
            }
            expanding_domains.pop();
            return Ok(());
        }
        if !definition.type_parameters.is_empty() {
            return Err(identity(
                machine,
                "prepared logical domain theory retains unapplied type parameters",
            ));
        }
        if !definition.index_arguments.is_empty() {
            return Err(refuse_at(
                machine,
                Unserved::Contract("applied or aliased logical domain theory"),
            ));
        }
        if definition.semantic_id == semantic_vocabulary::SemanticDomainId::NULL
            || definition.semantic_id != domain.semantic_id
        {
            return Err(identity(
                machine,
                "logical domain application differs from its exact declaration",
            ));
        }
        let nominal = match definition.issuance() {
            crate::source_state::domain::DomainIssuance::Unrestricted => false,
            crate::source_state::domain::DomainIssuance::Only(_) => true,
            crate::source_state::domain::DomainIssuance::Planned(policy) => {
                let refusal = refuse_at(
                    machine,
                    Unserved::Contract("logical premise needs its complete domain access plan"),
                );
                return Err(explain_policy_refusal(policy, refusal));
            }
        };
        // Reject unrestricted domains with extra classification,
        // role, cleanup, or operator rules that predicates alone cannot capture.
        if !nominal
            && (definition.classification.is_some()
                || !definition.semantic_roles.is_empty()
                || definition.cleanup_selection.is_some()
                || !definition.operators.is_empty())
        {
            return Err(refuse_at(
                machine,
                Unserved::Contract(
                    "logical domain membership has unavailable non-predicate theory",
                ),
            ));
        }
        if self.memberships.iter().any(|existing| {
            path_order(member_arena, existing.subject, subject).is_eq()
                && existing.domain.symbol == domain.symbol
                && existing.domain.semantic_id == domain.semantic_id
        }) {
            return Ok(());
        }
        expanding_domains.push(key);
        let inherited_result = (|| -> Checked<()> {
            self.add_domain_carrier(
                typed,
                machine,
                definition.target_type,
                subject,
                origin,
                observed_through,
                member_arena,
                expanding,
                expanding_domains,
            )?;
            let facts = span(
                |span| typed.proof_facts.span(span),
                definition.facts,
                machine,
                "logical domain requires span",
            )?;
            for fact in facts {
                let crate::source_state::domain::ProofFact::Membership(member) = fact else {
                    continue;
                };
                let mut suffix = Vec::new();
                if source_fields(typed, member.value, &mut suffix)
                    != Some(definition.subject_symbol)
                {
                    continue;
                }
                let member_subject = if suffix.is_empty() {
                    subject
                } else {
                    let mut fields = symbol_members(member_arena, subject).to_vec();
                    fields.extend(suffix);
                    SymbolPath {
                        root: subject.root,
                        members: member_arena.insert_many(fields),
                    }
                };
                let member_def =
                    typed
                        .domain_definition(member.domain_symbol)
                        .ok_or_else(|| {
                            identity(
                                machine,
                                "logical domain parent membership lost its declaration",
                            )
                        })?;
                let semantic_id = if member.semantic_domain.is_valid() {
                    member.semantic_domain
                } else if typed.domain_type_parameters(member_def).is_empty() {
                    member_def.semantic_id
                } else {
                    return Err(identity(
                        machine,
                        "logical domain parent membership lost its applied domain identity",
                    ));
                };
                let parent_domain = DomainConstraint {
                    subject: crate::source_state::types::DomainConstraintSubject::Declared,
                    symbol: member.domain_symbol,
                    name: member_def.name.clone(),
                    semantic_id,
                    ..Default::default()
                };
                self.add_domain_constraint(
                    typed,
                    machine,
                    &parent_domain,
                    member_subject,
                    origin,
                    observed_through,
                    member_arena,
                    expanding,
                    expanding_domains,
                )?;
            }
            Ok(())
        })();
        expanding_domains.pop();
        inherited_result?;
        self.memberships.push(Membership {
            nominal,
            key: NominalKey {
                formal: origin,
                fields: symbol_members(member_arena, subject).to_vec(),
                domain: definition.symbol,
                application: domain.semantic_id,
            },
            domain: domain.clone(),
            subject,
            mutable_reference: is_mutable_reference(observed_through),
        });
        self.theory.push(Theory {
            subject,
            symbol: definition.subject_symbol,
            facts: definition.facts,
            generic_instance: None,
        });
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn add_domain_carrier(
        &mut self,
        typed: &TypedTrees,
        machine: MachineId,
        carrier: TypeReferenceHandle,
        subject: SymbolPath,
        origin: usize,
        observed_through: Option<language_core::ReferenceAccess>,
        member_arena: &mut Arena<SymbolHandle>,
        expanding: &mut Vec<SymbolHandle>,
        expanding_domains: &mut Vec<(SymbolHandle, semantic_vocabulary::SemanticDomainId)>,
    ) -> Checked<()> {
        if !typed.type_reference_table.contains_type_reference(carrier) {
            return Err(identity(
                machine,
                "logical domain carrier has an invalid type reference handle",
            ));
        }
        match typed.type_reference_table.type_reference(carrier) {
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let declared = typed.type_reference_table.constraints(*constraints);
                if declared.len() != constraints.len() {
                    return Err(identity(
                        machine,
                        "logical constraint span is out of bounds",
                    ));
                }
                validate_arithmetic_policies(typed, machine, *base_type, *constraints)?;
                self.add_domain_carrier(
                    typed,
                    machine,
                    *base_type,
                    subject,
                    origin,
                    observed_through,
                    member_arena,
                    expanding,
                    expanding_domains,
                )?;
                for constraint in declared {
                    match constraint {
                        TypeConstraintNode::Domain(ancestor) => {
                            self.add_domain_constraint(
                                typed,
                                machine,
                                ancestor,
                                subject,
                                origin,
                                observed_through,
                                member_arena,
                                expanding,
                                expanding_domains,
                            )?;
                        }
                        TypeConstraintNode::Named(_) => {
                            return Err(crate::reject(
                                machine,
                                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                                "this type constraint names no visible domain declaration",
                            ));
                        }
                        TypeConstraintNode::ArithmeticDomain(_) => {}
                    }
                }
                Ok(())
            }
            TypeReferenceNode::Named { symbol, .. } => {
                if !typed.symbols.symbols().nodes().is_valid(*symbol) {
                    return Err(identity(
                        machine,
                        "logical domain carrier names an unresolved declaration",
                    ));
                }
                if typed.symbols.builtin_type_atom(*symbol).is_some()
                    || typed.data_definition_by_symbol(*symbol).is_some()
                {
                    return Ok(());
                }
                if let Some(alias) = typed
                    .type_aliases()
                    .iter()
                    .find(|alias| alias.symbol == *symbol && alias.type_parameters.is_empty())
                {
                    if expanding.contains(symbol) {
                        return Err(crate::reject(
                            machine,
                            SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                            format!("type alias cycle through `{}`", alias.name),
                        ));
                    }
                    expanding.push(*symbol);
                    let result = self.add_domain_carrier(
                        typed,
                        machine,
                        alias.expansion,
                        subject,
                        origin,
                        observed_through,
                        member_arena,
                        expanding,
                        expanding_domains,
                    );
                    expanding.pop();
                    return result;
                }
                Err(
                    if typed.symbols.get(*symbol).kind == symbols::SymbolKind::TypeAlias {
                        refuse_at(
                            machine,
                            Unserved::Contract(
                                "logical domain carrier needs its alias constraints",
                            ),
                        )
                    } else {
                        identity(machine, "logical domain carrier lost its declaration")
                    },
                )
            }
            TypeReferenceNode::Unit | TypeReferenceNode::FixedArray { .. } => Ok(()),
            TypeReferenceNode::Slice { .. } => {
                if observed_through.is_none() {
                    return Err(crate::reject(
                        machine,
                        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                        "a slice domain carrier must be borrowed behind a reference",
                    ));
                }
                Ok(())
            }
            TypeReferenceNode::ConstExpression(_) => Err(crate::reject(
                machine,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "const expression cannot be used as a domain carrier",
            )),
            TypeReferenceNode::Generic { .. }
                if typed.data_application_is_closed(carrier)
                    && typed.data_application_definition(carrier).is_some() =>
            {
                Ok(())
            }
            TypeReferenceNode::Generic { .. }
                if typed.layout_storage_arguments(carrier).is_some() =>
            {
                let storage = typed
                    .layout_storage_arguments(carrier)
                    .expect("layout storage arguments checked above");
                self.add_domain_carrier(
                    typed,
                    machine,
                    storage.semantic_type,
                    subject,
                    origin,
                    observed_through,
                    member_arena,
                    expanding,
                    expanding_domains,
                )
            }
            TypeReferenceNode::Reference {
                access: language_core::ReferenceAccess::WriteOnly,
                ..
            } => Err(crate::reject(
                machine,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "write-only input has no readable entry snapshot",
            )),
            TypeReferenceNode::Reference {
                access, referee, ..
            } => {
                let merged = merge_reference_access(observed_through, *access);
                if matches!(
                    typed.type_reference_table.type_reference(*referee),
                    TypeReferenceNode::Slice { .. }
                ) {
                    Ok(())
                } else {
                    self.add_domain_carrier(
                        typed,
                        machine,
                        *referee,
                        subject,
                        origin,
                        merged,
                        member_arena,
                        expanding,
                        expanding_domains,
                    )
                }
            }
            _ => Err(refuse_at(
                machine,
                Unserved::Contract("logical domain carrier has unavailable inherited constraints"),
            )),
        }
    }

    /// Resolves `(root, fields)` to an already-expanded input path, its
    /// projected formal ordinal, and whether it crosses an exclusive borrow.
    fn resolve_subject_path(
        &self,
        members: &Arena<SymbolHandle>,
        root: SymbolHandle,
        fields: &[SymbolHandle],
    ) -> Option<(SymbolPath, usize, bool)> {
        let origin_index = self
            .origins
            .iter()
            .position(|entry| entry.occurrence.symbol == root)?;
        let formal = self.origins[origin_index].projected_from;
        let param_mutable = self
            .parameter_mutable
            .get(origin_index)
            .copied()
            .unwrap_or(false);
        if fields.is_empty() {
            let leaf_mutable = self
                .leaves
                .iter()
                .filter(|leaf| leaf.path.root == root)
                .any(|leaf| leaf.mutable_reference);
            return Some((
                SymbolPath {
                    root,
                    members: HandleSpan::empty(),
                },
                formal,
                param_mutable || leaf_mutable,
            ));
        }
        let mut path = None;
        let mut leaf_mutable = false;
        let mut any_matching_leaf = false;
        for leaf in &self.leaves {
            if leaf.path.root != root {
                continue;
            }
            let stored = symbol_members(members, leaf.path);
            if stored == fields {
                path = Some(leaf.path);
                any_matching_leaf = true;
                leaf_mutable |= leaf.mutable_reference;
            } else if stored.starts_with(fields) {
                any_matching_leaf = true;
                leaf_mutable |= leaf.mutable_reference;
            }
        }
        if path.is_none() {
            path = self
                .theory
                .iter()
                .find(|theory| {
                    theory.subject.root == root && symbol_members(members, theory.subject) == fields
                })
                .map(|theory| theory.subject)
                .or_else(|| {
                    self.memberships
                        .iter()
                        .find(|membership| {
                            membership.subject.root == root
                                && symbol_members(members, membership.subject) == fields
                        })
                        .map(|membership| membership.subject)
                });
        }
        let subject = path?;
        let mutable_reference = if any_matching_leaf {
            leaf_mutable
        } else {
            param_mutable
        };
        Some((subject, formal, mutable_reference))
    }

    /// Resolves a domain membership fact on an input path: parameter
    /// qualifications use their stored membership row, while clause-level
    /// `requires x in D` expands unrestricted predicates and matches nominal
    /// atoms against `atoms`.
    pub(super) fn membership_clause(
        &self,
        program: &mut Program<'_>,
        machine: MachineId,
        logical: LogicalScope<'_>,
        scope: &ClauseScope<'_>,
        fact: &ProofMembershipFact,
        atoms: &[NominalKey],
    ) -> Checked<(Proposition, crate::ClauseText)> {
        self.membership_clause_inner(
            program,
            machine,
            logical,
            scope,
            fact,
            atoms,
            &mut Vec::new(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn membership_clause_inner(
        &self,
        program: &mut Program<'_>,
        machine: MachineId,
        logical: LogicalScope<'_>,
        scope: &ClauseScope<'_>,
        fact: &ProofMembershipFact,
        atoms: &[NominalKey],
        expanding_domains: &mut Vec<(SymbolHandle, semantic_vocabulary::SemanticDomainId)>,
    ) -> Checked<(Proposition, crate::ClauseText)> {
        let unserved = |what| refuse_at(machine, Unserved::Contract(what));
        if !program
            .typed
            .expression_table
            .expression_is_valid(fact.value)
        {
            return Err(identity(
                machine,
                "logical membership has an invalid subject expression",
            ));
        }
        let mut suffix = Vec::new();
        let root = source_fields(program.typed, fact.value, &mut suffix)
            .ok_or_else(|| unserved("logical membership without an exact input path"))?;
        let root = logical.subject_root(root);
        let prefix = span(
            |span| logical.members.span(span),
            root.members,
            machine,
            "logical membership subject members",
        )?;
        let fact_identity = if fact.semantic_domain.is_valid() {
            fact.semantic_domain
        } else {
            program
                .typed
                .domain_definition(fact.domain_symbol)
                .filter(|definition| program.typed.domain_type_parameters(definition).is_empty())
                .map(|definition| definition.semantic_id)
                .ok_or_else(|| {
                    identity(
                        machine,
                        "logical membership lost its applied domain identity",
                    )
                })?
        };
        if let Some(application) = program
            .typed
            .domain_application(fact.domain_symbol, fact_identity)
            && !application.is_closed
        {
            return Err(unserved("open applied logical domain theory"));
        }
        let definition = match program
            .typed
            .domain_definition_for_instance(fact.domain_symbol, fact_identity)
        {
            Some(definition) => definition,
            None => {
                if let Some(application) = program
                    .typed
                    .domain_application(fact.domain_symbol, fact_identity)
                    && let Some(Err(reason)) = &application.theory
                {
                    return Err(identity(
                        machine,
                        &format!("domain application preparation: {reason}"),
                    ));
                }
                return Err(identity(
                    machine,
                    "logical membership lost its source domain",
                ));
            }
        };
        let key = (fact.domain_symbol, fact_identity);
        if expanding_domains.contains(&key) {
            return Err(crate::reject(
                machine,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                format!("domain cycle through `{}`", definition.name),
            ));
        }
        if let Some(alias) = &definition.alias {
            if !definition.type_parameters.is_empty() {
                return Err(identity(
                    machine,
                    "prepared logical domain alias retains unapplied type parameters",
                ));
            }
            if alias.constituents.is_empty() {
                return Err(crate::reject(
                    machine,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    format!(
                        "domain alias `{}` must name at least one constituent",
                        definition.name
                    ),
                ));
            }
            expanding_domains.push(key);
            let mut clauses = Vec::new();
            for constituent in &alias.constituents {
                let mut member_fact = *fact;
                member_fact.domain_symbol = constituent.domain_symbol;
                member_fact.semantic_domain = constituent.semantic_domain;
                let (clause, _) = match self.membership_clause_inner(
                    program,
                    machine,
                    logical,
                    scope,
                    &member_fact,
                    atoms,
                    expanding_domains,
                ) {
                    Ok(result) => result,
                    Err(err) => {
                        expanding_domains.pop();
                        return Err(err);
                    }
                };
                clauses.push(clause);
            }
            expanding_domains.pop();
            let proposition = match clauses.len() {
                0 => Proposition::Truth,
                1 => clauses.pop().expect("one clause"),
                _ => Proposition::Conjunction(clauses),
            };
            return Ok((
                proposition,
                crate::ClauseText::from(vec![crate::Piece::Text(format!(
                    "{} in {}",
                    program.typed.symbols.name(root.root),
                    definition.name.as_str()
                ))]),
            ));
        }
        let fields: Vec<_> = prefix.iter().chain(&suffix).copied().collect();
        let (path, mutable_reference, nominal, nominal_key, domain_name) = if let Ok(position) =
            self.membership_lookup.binary_search_by(|index| {
                let membership = &self.memberships[*index];
                symbol_order(membership.subject.root, root.root)
                    .then_with(|| {
                        symbol_members(logical.members, membership.subject)
                            .iter()
                            .map(|s| (s.arena_index(), s.generation()))
                            .cmp(fields.iter().map(|s| (s.arena_index(), s.generation())))
                    })
                    .then_with(|| symbol_order(membership.domain.symbol, fact.domain_symbol))
                    .then_with(|| membership.domain.semantic_id.0.cmp(&fact_identity.0))
            }) {
            let membership = &self.memberships[self.membership_lookup[position]];
            // Indexed domain uses must match their exact semantic domain ID.
            if membership.domain.semantic_id != fact_identity {
                return Err(identity(
                    machine,
                    "logical membership differs from its exact input domain",
                ));
            }
            (
                membership.subject,
                membership.mutable_reference,
                membership.nominal,
                membership.key.clone(),
                membership.domain.name.as_str(),
            )
        } else {
            if !definition.type_parameters.is_empty() {
                return Err(identity(
                    machine,
                    "prepared logical domain theory retains unapplied type parameters",
                ));
            }
            if !definition.index_arguments.is_empty() {
                return Err(unserved("applied or aliased logical domain theory"));
            }
            if definition.semantic_id == semantic_vocabulary::SemanticDomainId::NULL
                || definition.semantic_id != fact_identity
            {
                return Err(identity(
                    machine,
                    "logical domain application differs from its exact declaration",
                ));
            }
            let nominal = match definition.issuance() {
                crate::source_state::domain::DomainIssuance::Unrestricted => false,
                crate::source_state::domain::DomainIssuance::Only(_) => true,
                crate::source_state::domain::DomainIssuance::Planned(policy) => {
                    let refusal = unserved("logical premise needs its complete domain access plan");
                    return Err(explain_policy_refusal(policy, refusal));
                }
            };
            if !nominal
                && (definition.classification.is_some()
                    || !definition.semantic_roles.is_empty()
                    || definition.cleanup_selection.is_some()
                    || !definition.operators.is_empty())
            {
                return Err(unserved(
                    "logical domain membership has unavailable non-predicate theory",
                ));
            }
            let Some((subject, formal, mutable_reference)) =
                self.resolve_subject_path(logical.members, root.root, &fields)
            else {
                return Err(unserved("logical membership without an exact input path"));
            };
            (
                subject,
                mutable_reference,
                nominal,
                NominalKey {
                    formal,
                    fields,
                    domain: definition.symbol,
                    application: fact_identity,
                },
                definition.name.as_str(),
            )
        };
        if logical.observation == ContentPlaceVersion::Current && mutable_reference {
            return Err(unserved(
                "logical guarantee needs its normal-return reference qualification",
            ));
        }
        let mut clauses = Vec::new();
        if nominal {
            let position = atoms
                .binary_search_by(|key| key.cmp(&nominal_key))
                .map_err(|_| {
                    identity(
                        machine,
                        "logical membership lost its nominal correspondence",
                    )
                })?;
            clauses.push(Proposition::Atom(
                PropositionId::new(position as u64 + 1)
                    .expect("bounded by allocated membership rows"),
            ));
        }
        expanding_domains.push(key);
        let expand_result = (|| -> Checked<()> {
            self.expand_carrier_membership_clauses(
                program,
                machine,
                logical,
                scope,
                fact,
                definition.target_type,
                atoms,
                expanding_domains,
                &mut clauses,
            )?;
            let scope = ClauseScope {
                logical: Some(LogicalScope {
                    subject: Some((definition.subject_symbol, &path)),
                    ..logical
                }),
                ..*scope
            };
            for fact in span(
                |span| program.typed.proof_facts.span(span),
                definition.facts,
                machine,
                "logical membership theory span",
            )? {
                if let Some((clause, _)) = program.contract_clause(machine, &scope, fact, true)? {
                    clauses.push(clause);
                }
            }
            Ok(())
        })();
        expanding_domains.pop();
        expand_result?;
        let proposition = match clauses.len() {
            0 => Proposition::Truth,
            1 => clauses.pop().expect("one clause"),
            _ => Proposition::Conjunction(clauses),
        };
        Ok((
            proposition,
            crate::ClauseText::from(vec![crate::Piece::Text(format!(
                "{} in {}",
                program.typed.symbols.name(path.root),
                domain_name
            ))]),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_carrier_membership_clauses(
        &self,
        program: &mut Program<'_>,
        machine: MachineId,
        logical: LogicalScope<'_>,
        scope: &ClauseScope<'_>,
        base_fact: &ProofMembershipFact,
        carrier: TypeReferenceHandle,
        atoms: &[NominalKey],
        expanding_domains: &mut Vec<(SymbolHandle, semantic_vocabulary::SemanticDomainId)>,
        clauses: &mut Vec<Proposition>,
    ) -> Checked<()> {
        if !program
            .typed
            .type_reference_table
            .contains_type_reference(carrier)
        {
            return Err(identity(
                machine,
                "logical domain carrier has an invalid type reference handle",
            ));
        }
        match program.typed.type_reference_table.type_reference(carrier) {
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let declared = program.typed.type_reference_table.constraints(*constraints);
                if declared.len() != constraints.len() {
                    return Err(identity(
                        machine,
                        "logical constraint span is out of bounds",
                    ));
                }
                validate_arithmetic_policies(program.typed, machine, *base_type, *constraints)?;
                self.expand_carrier_membership_clauses(
                    program,
                    machine,
                    logical,
                    scope,
                    base_fact,
                    *base_type,
                    atoms,
                    expanding_domains,
                    clauses,
                )?;
                for constraint in declared {
                    if let TypeConstraintNode::Domain(ancestor) = constraint {
                        let mut ancestor_fact = *base_fact;
                        ancestor_fact.domain_symbol = ancestor.symbol;
                        ancestor_fact.semantic_domain = ancestor.semantic_id;
                        let (clause, _) = self.membership_clause_inner(
                            program,
                            machine,
                            logical,
                            scope,
                            &ancestor_fact,
                            atoms,
                            expanding_domains,
                        )?;
                        clauses.push(clause);
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

/// Collects nominal domain keys referenced by clause-level `x in D` facts in
/// contracts and input theories so `projected_arrival` assigns each nominal
/// premise a shared atom across `required` and `supplied` signatures.
#[allow(clippy::too_many_arguments)]
pub(super) fn collect_nominal_contract_keys(
    typed: &TypedTrees,
    inputs: &Inputs,
    members: &Arena<SymbolHandle>,
    contracts: &[&crate::source_state::signature::SignatureContract],
    out: &mut Vec<NominalKey>,
) {
    for contract in contracts {
        let Some(facts) = typed.proof_facts.span(contract.facts) else {
            continue;
        };
        for fact in facts {
            if let ProofFact::Membership(member) = fact {
                collect_nominal_fact_keys(typed, inputs, members, None, member, out);
            }
        }
    }
    for theory in &inputs.theory {
        let Some(facts) = typed.proof_facts.span(theory.facts) else {
            continue;
        };
        for fact in facts {
            if let ProofFact::Membership(member) = fact {
                collect_nominal_fact_keys(
                    typed,
                    inputs,
                    members,
                    Some((theory.symbol, theory.subject)),
                    member,
                    out,
                );
            }
        }
    }
}

fn collect_nominal_fact_keys(
    typed: &TypedTrees,
    inputs: &Inputs,
    members: &Arena<SymbolHandle>,
    subject: Option<(SymbolHandle, SymbolPath)>,
    fact: &ProofMembershipFact,
    out: &mut Vec<NominalKey>,
) {
    let mut suffix = Vec::new();
    let Some(root_sym) = source_fields(typed, fact.value, &mut suffix) else {
        return;
    };
    let root_path = subject.filter(|(sym, _)| *sym == root_sym).map_or(
        SymbolPath {
            root: root_sym,
            members: HandleSpan::empty(),
        },
        |(_, actual)| actual,
    );
    let Some(prefix) = members.span(root_path.members) else {
        return;
    };
    let fields: Vec<_> = prefix.iter().chain(&suffix).copied().collect();
    let Some((_, formal, _)) = inputs.resolve_subject_path(members, root_path.root, &fields) else {
        return;
    };
    let identity = if fact.semantic_domain.is_valid() {
        fact.semantic_domain
    } else if let Some(definition) = typed
        .domain_definition(fact.domain_symbol)
        .filter(|def| typed.domain_type_parameters(def).is_empty())
    {
        definition.semantic_id
    } else {
        return;
    };
    collect_nominal_domain_keys(
        typed,
        fact.domain_symbol,
        identity,
        formal,
        &fields,
        &mut Vec::new(),
        out,
    );
}

#[allow(clippy::too_many_arguments)]
fn collect_nominal_domain_keys(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    identity: semantic_vocabulary::SemanticDomainId,
    formal: usize,
    fields: &[SymbolHandle],
    seen: &mut Vec<(SymbolHandle, semantic_vocabulary::SemanticDomainId)>,
    out: &mut Vec<NominalKey>,
) {
    let key = (symbol, identity);
    if seen.contains(&key) {
        return;
    }
    let Some(definition) = typed.domain_definition_for_instance(symbol, identity) else {
        return;
    };
    seen.push(key);
    if let Some(alias) = &definition.alias {
        for constituent in &alias.constituents {
            let member_id = if constituent.semantic_domain.is_valid() {
                constituent.semantic_domain
            } else if let Some(member_def) = typed.domain_definition(constituent.domain_symbol) {
                member_def.semantic_id
            } else {
                continue;
            };
            collect_nominal_domain_keys(
                typed,
                constituent.domain_symbol,
                member_id,
                formal,
                fields,
                seen,
                out,
            );
        }
        seen.pop();
        return;
    }
    if matches!(
        definition.issuance(),
        crate::source_state::domain::DomainIssuance::Only(_)
    ) {
        out.push(NominalKey {
            formal,
            fields: fields.to_vec(),
            domain: definition.symbol,
            application: identity,
        });
    }
    // Walk constrained carrier ancestors and parent membership facts.
    let mut carrier = definition.target_type;
    while typed.type_reference_table.contains_type_reference(carrier) {
        let TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } = typed.type_reference_table.type_reference(carrier)
        else {
            break;
        };
        for constraint in typed.type_reference_table.constraints(*constraints) {
            if let TypeConstraintNode::Domain(ancestor) = constraint {
                collect_nominal_domain_keys(
                    typed,
                    ancestor.symbol,
                    ancestor.semantic_id,
                    formal,
                    fields,
                    seen,
                    out,
                );
            }
        }
        carrier = *base_type;
    }
    if let Some(facts) = typed.proof_facts.span(definition.facts) {
        for fact in facts {
            let ProofFact::Membership(member) = fact else {
                continue;
            };
            let mut sub_suffix = Vec::new();
            if source_fields(typed, member.value, &mut sub_suffix)
                != Some(definition.subject_symbol)
            {
                continue;
            }
            let mut sub_fields = fields.to_vec();
            sub_fields.extend(sub_suffix);
            let member_id = if member.semantic_domain.is_valid() {
                member.semantic_domain
            } else if let Some(member_def) = typed
                .domain_definition(member.domain_symbol)
                .filter(|def| typed.domain_type_parameters(def).is_empty())
            {
                member_def.semantic_id
            } else {
                continue;
            };
            collect_nominal_domain_keys(
                typed,
                member.domain_symbol,
                member_id,
                formal,
                &sub_fields,
                seen,
                out,
            );
        }
    }
    seen.pop();
}

pub(crate) fn projected_arrival(
    typed: &TypedTrees,
    purpose: source_provenance::DependencyScope,
    required: &StateSignature,
    supplied: SymbolHandle,
    projection: &[ParameterOccurrence],
    model: Option<&CallableAddressModel>,
    source: SourceOrigin,
    captures: crate::SharedReading,
) -> Checked<CallableArrivalWitness> {
    let entry = MachineId::new(1).expect("nonzero identity");
    let callee = MachineId::new(2).expect("nonzero identity");
    let required_parameters = typed.state_signature_parameters(required);
    if required_parameters.len() != required.parameters.len() {
        return Err(identity(
            entry,
            "incomplete source logical parameter inventory",
        ));
    }
    let mut previous = None;
    for occurrence in projection {
        if required_parameters
            .get(occurrence.ordinal)
            .is_none_or(|parameter| parameter.symbol != occurrence.symbol)
            || previous.is_some_and(|previous| occurrence.ordinal <= previous)
        {
            return Err(identity(
                entry,
                "logical projection lost its exact source occurrence",
            ));
        }
        previous = Some(occurrence.ordinal);
    }
    let mut member_arena = Arena::new();
    let required_inputs = Inputs::prepare(
        typed,
        entry,
        required_parameters,
        &(0..required_parameters.len()).collect::<Vec<_>>(),
        model,
        &mut member_arena,
    )?;
    let machine = typed
        .machine(supplied)
        .ok_or_else(|| identity(entry, "logical callee without a declaration"))?;
    let state = typed
        .machine_states(machine)
        .first()
        .ok_or_else(|| identity(entry, "logical callee without an entry"))?;
    let actual_parameters = typed.state_parameters(state);
    if actual_parameters.len() != state.parameters.len()
        || typed.machine_contracts(machine).len() != machine.contracts.len()
        || typed.state_contracts(state).len() != state.contracts.len()
        || typed.state_signature_contracts(required).len() != required.contracts.len()
    {
        return Err(identity(entry, "incomplete logical callable inventory"));
    }
    let mut program = Program::with_captures(typed, false, purpose, captures);
    let required_result = program.result_type(entry, required.return_type)?;
    let actual_result = program.result_type(callee, state.return_type)?;
    if required_result != actual_result
        || (required_result.is_some()
            && typed.normalized_type_identity(required.return_type)
                != typed.normalized_type_identity(state.return_type))
    {
        return Err(identity(
            entry,
            "projected refinement needs its complete result correspondence",
        ));
    }
    // Use the caller-facing requirement contract for a conformer; the
    // executable closure checks member refinement separately.
    let interface = program.conformer_requirement(callee, machine)?;
    let (parameters, supplied_contracts, supplied_owner, callee_requirement) = match interface {
        Some((_, signature)) => {
            let parameters = typed.state_signature_parameters(signature);
            let contracts = typed.state_signature_contracts(signature);
            if parameters.len() != signature.parameters.len()
                || contracts.len() != signature.contracts.len()
            {
                return Err(identity(
                    callee,
                    "logical interface lost its source inventory",
                ));
            }
            if !signature.type_parameters.is_empty()
                || !signature.lifetime_parameters.is_empty()
                || !signature.conformance_bounds.is_empty()
                || !signature.native_callback_parameters.is_empty()
            {
                return Err(refuse_at(
                    callee,
                    Unserved::Contract("logical interface needs its complete invocation telescope"),
                ));
            }
            let interface_result = program.result_type(callee, signature.return_type)?;
            if interface_result != required_result
                || (interface_result.is_some()
                    && typed.normalized_type_identity(signature.return_type)
                        != typed.normalized_type_identity(required.return_type))
            {
                return Err(identity(
                    callee,
                    "projected interface needs its complete result correspondence",
                ));
            }
            // The closed header holds the substituted contract; its template
            // holds the authored declaration symbol.
            let declaration = typed
                .closed_requirement_application(signature.symbol)
                .map_or(signature.symbol, |closed| closed.template);
            (
                parameters,
                contracts.iter().collect::<Vec<_>>(),
                signature.symbol,
                Some(
                    crate::source_symbols::retain_declaration(&typed.symbols, declaration)
                        .map_err(|detail| identity(callee, detail))?,
                ),
            )
        }
        None => (
            actual_parameters,
            typed
                .machine_contracts(machine)
                .iter()
                .chain(typed.state_contracts(state))
                .collect(),
            state.symbol,
            None,
        ),
    };
    if parameters.iter().any(|parameter| {
        typed
            .access_view_plan_for_input_type_reference(parameter.type_reference)
            .is_some()
    }) {
        return Err(refuse_at(
            entry,
            Unserved::Parameter("logical arrival without installed access-view establishment"),
        ));
    }
    let supplied_inputs = Inputs::prepare(
        typed,
        callee,
        parameters,
        &projection
            .iter()
            .map(|occurrence| occurrence.ordinal)
            .collect::<Vec<_>>(),
        model,
        &mut member_arena,
    )?;
    let required_contracts: Vec<_> = typed.state_signature_contracts(required).iter().collect();
    let mut atoms: Vec<_> = required_inputs
        .memberships
        .iter()
        .chain(&supplied_inputs.memberships)
        .filter(|membership| membership.nominal)
        .map(|membership| membership.key.clone())
        .collect();
    collect_nominal_contract_keys(
        typed,
        &required_inputs,
        &member_arena,
        &required_contracts,
        &mut atoms,
    );
    collect_nominal_contract_keys(
        typed,
        &supplied_inputs,
        &member_arena,
        &supplied_contracts,
        &mut atoms,
    );
    atoms.sort_unstable_by(NominalKey::cmp);
    atoms.dedup();
    let mut nominal = Vec::with_capacity(atoms.len());
    for (position, key) in atoms.iter().enumerate() {
        let occurrence = required_parameters
            .get(key.formal)
            .expect("membership formal validated against required_parameters above");
        let domain = crate::source_symbols::retain_declaration(&typed.symbols, key.domain)
            .map_err(|detail| {
                identity(
                    entry,
                    &format!("logical nominal domain without source custody: {detail}"),
                )
            })?;
        nominal.push(NominalPremiseOrigin {
            atom: PropositionId::new(position as u64 + 1).expect("bounded by allocated rows"),
            occurrence: ParameterOccurrence {
                ordinal: key.formal,
                symbol: occurrence.symbol,
            },
            path: SymbolPath {
                root: occurrence.symbol,
                members: member_arena.insert_many(key.fields.iter().copied()),
            },
            domain,
        });
    }
    let (entry_signature, mut entry_names) = LogicalScope {
        type_arguments: &[],
        carrier_arguments: &[],
        abstract_values: &[],
        inputs: &required_inputs,
        members: &member_arena,
        subject: None,
        address: MathematicalAddressContext::Binding(model),
        expanding: &[],
        machine: entry,
        observation: ContentPlaceVersion::Entry,
        atoms: &atoms,
    }
    .signature(&mut program, required.symbol, &required_contracts)?;
    let (callee_signature, mut callee_names) = LogicalScope {
        type_arguments: &[],
        carrier_arguments: &[],
        abstract_values: &[],
        inputs: &supplied_inputs,
        members: &member_arena,
        subject: None,
        address: MathematicalAddressContext::Binding(model),
        expanding: &[],
        machine: callee,
        observation: ContentPlaceVersion::Entry,
        atoms: &atoms,
    }
    .signature(&mut program, supplied_owner, &supplied_contracts)?;
    entry_names.machine = required.name.as_str().to_owned();
    entry_names.state = required.name.as_str().to_owned();
    callee_names.machine = machine.name.as_str().to_owned();
    callee_names.state = state.name.as_str().to_owned();
    let mut arguments = Vec::with_capacity(supplied_inputs.leaves.len());
    for leaf in &supplied_inputs.leaves {
        let root = required_parameters[leaf.origin].symbol;
        let path = SymbolPath {
            root,
            members: leaf.path.members,
        };
        let position = required_inputs
            .lookup
            .binary_search_by(|position| {
                path_order(&member_arena, required_inputs.leaves[*position].path, path)
            })
            .map_err(|_| identity(entry, "logical argument lost its exact source leaf"))?;
        let position = required_inputs.lookup[position];
        if required_inputs.leaves[position].scalar != leaf.scalar {
            return Err(identity(entry, "logical argument carrier differs"));
        }
        arguments.push(Expression {
            call_context: None,
            kind: ExpressionKind::Slot(position),
            result: Some(ValueType::Scalar(leaf.scalar, Qualification::NONE)),
            source,
        });
    }
    let mut signatures = IdTable::default();
    signatures.push(entry_signature.clone());
    signatures.push(callee_signature.clone());
    let mut bodies = IdTable::default();
    bodies.push(crate::callable_refinement_body(
        &entry_signature,
        Expression {
            call_context: None,
            kind: ExpressionKind::Call {
                callee: callee.into(),
                // The abstract callee already carries the public requirement contract.
                required_contract: None,
                static_reach_binding: None,
                static_reach_arguments: Vec::new(),
                forwarded_binders: Vec::new(),
                proof_arguments: Vec::new(),
                arguments,
                designated: None,
            },
            result: None,
            source,
        },
    ));
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: callee_signature.parameters,
        statements: Vec::new(),
    });
    let mut elaboration =
        crate::lower_generic(entry, &bodies, &signatures, &IdTable::default(), &[callee])?;
    elaboration.names.push(entry_names);
    elaboration.names.push(callee_names);
    elaboration.machines.push(required.symbol);
    elaboration.machines.push(supplied);
    let (schema, _) = typed
        .trait_machine_signature(required.symbol)
        .ok_or_else(|| identity(entry, "logical requirement lost its exact declaring schema"))?;
    // Walk specializations back to the authored declaration for source anchoring.
    let mut declaration = supplied;
    let mut copies = Vec::new();
    while let Some(template) = typed
        .executable_application_template(declaration)
        .map_err(|detail| identity(callee, detail))?
    {
        if copies.contains(&declaration) {
            return Err(identity(callee, "cyclic callable specialization"));
        }
        copies.push(declaration);
        declaration = template;
    }
    Ok(CallableArrivalWitness {
        slot: String::new(),
        semantic_schema: crate::source_symbols::retain_declaration(&typed.symbols, schema.symbol)
            .map_err(|detail| identity(entry, detail))?,
        requirement: crate::source_symbols::retain_declaration(&typed.symbols, required.symbol)
            .map_err(|detail| identity(entry, detail))?,
        implementation: crate::source_symbols::retain_declaration(&typed.symbols, declaration)
            .map_err(|detail| identity(entry, detail))?,
        callee_requirement,
        elaboration,
        required_inputs: required_inputs.origins,
        supplied_inputs: supplied_inputs.origins,
        nominal_premises: nominal,
        address_model: model.cloned(),
        members: member_arena,
    })
}

