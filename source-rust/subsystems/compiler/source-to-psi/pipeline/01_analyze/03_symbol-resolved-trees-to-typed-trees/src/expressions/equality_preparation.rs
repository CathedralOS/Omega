//! Equality reads the same applied fields as ordinary member access. Run only
//! after data applications have their substituted views; the resolved constructor
//! alone cannot select a comparison for an exact generic application.

use crate::source_state::TypedTrees;
use crate::source_state::data::{
    DataDefinition, DataField, DataMember, DataShapeKind, DataVariant,
};
use crate::source_state::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MemberSelection, TableBinaryExpression,
    TableBorrowExpression, TableCallExpression, TableMemberExpression, TableNamePath,
};
use crate::source_state::trait_definition::ConformanceRowSource;
use crate::source_state::type_identity::NormalizedTypeIdentity;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use diagnostics::Diagnostic;
use language_core::sealed_intrinsics::SealedIntrinsic;
use symbols::SymbolHandle;

#[derive(Clone)]
struct Selection {
    conformance: SymbolHandle,
    requirement: SymbolHandle,
    synthesized: bool,
    name: crate::source_state::name::Identifier,
}

#[derive(Clone)]
struct PreparedSelection {
    identity: NormalizedTypeIdentity,
    application: TypeReferenceHandle,
    ordinal: usize,
    evidence: bool,
    is_public: bool,
    selection: Selection,
}

fn prepare_selections(
    program: &TypedTrees,
) -> Result<
    (
        Vec<PreparedSelection>,
        Vec<(SymbolHandle, NormalizedTypeIdentity)>,
    ),
    Diagnostic,
> {
    let mut family = Vec::new();
    let mut realizations = Vec::new();
    for (ordinal, conformance) in program.conformances().iter().enumerate() {
        // An equality evidence implementation is an `Equatable` one too: its
        // `equals` is the inherited row the operator selects
        // (contracts.md, "Equality bridges and comparison facts": "Applying
        // the law to `a == b` requires the operator to select that same
        // applied comparison").
        let evidence = match program.symbols.sealed_intrinsic(conformance.trait_symbol) {
            Some(SealedIntrinsic::EqualityProtocol) => false,
            Some(SealedIntrinsic::EqualityEvidence) => true,
            _ => continue,
        };
        let [application] = program
            .type_reference_table
            .type_reference_handles(conformance.arguments)
        else {
            return Err(Diagnostic::error(
                "core equality implementation lost its exact operand application",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid));
        };
        let application = *application;
        let identity = program.package_qualified_type_identity(application);
        if !identity.is_valid() {
            return Err(Diagnostic::error(
                "core equality application lost its complete type identity",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid));
        }
        let mut rows = conformance.rows.iter().filter(|row| {
            !evidence
                || program.symbols.sealed_intrinsic(row.declaring_trait)
                    == Some(SealedIntrinsic::EqualityProtocol)
        });
        let (Some(row), None) = (rows.next(), rows.next()) else {
            return Err(Diagnostic::error(
                "core equality implementation lost its unique equals row",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid));
        };
        let requirement = program
            .trait_definition_by_symbol(row.declaring_trait)
            .and_then(|declaration| {
                program.trait_machine_signature_by_symbol(declaration, row.requirement)
            })
            .ok_or_else(|| {
                Diagnostic::error("the comparison row lost its declared signature")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid)
            })?;
        let parameters = program.state_signature_parameters(requirement);
        if parameters.len() != 2
            || parameters.iter().any(|formal| {
                !matches!(
                    program
                        .type_reference_table
                        .type_reference(formal.type_reference),
                    TypeReferenceNode::Reference {
                        access: language_core::ReferenceAccess::Shared,
                        ..
                    }
                )
            })
        {
            return Err(
                Diagnostic::error("core equality must borrow exactly two operands shared")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid),
            );
        }

        let synthesized = row.source == ConformanceRowSource::Synthesized;
        let selection = Selection {
            conformance: conformance.symbol,
            requirement: row.requirement,
            synthesized,
            name: if let Some(alias) = &conformance.alias {
                alias.clone()
            } else if synthesized {
                crate::source_state::name::Identifier::default()
            } else {
                crate::source_state::name::Identifier::generated(
                    program.symbols.display_path(conformance.symbol, "::"),
                )
            },
        };
        if selection.synthesized {
            realizations.push((row.realization_machine, identity));
            realizations.push((row.realization_state, identity));
        }
        family.push(PreparedSelection {
            identity,
            application,
            ordinal,
            evidence,
            is_public: conformance.is_public,
            selection,
        });
    }
    if family.len() > 1 && !family.is_sorted_by_key(|entry| entry.identity) {
        family.sort_unstable_by_key(|entry| entry.identity);
    }
    if realizations.len() > 1
        && !realizations.is_sorted_by_key(|(symbol, _)| (symbol.arena_index(), symbol.generation()))
    {
        realizations
            .sort_unstable_by_key(|(symbol, _)| (symbol.arena_index(), symbol.generation()));
    }
    Ok((family, realizations))
}

pub(crate) fn prepare_in_cohort(
    program: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
    owners: &mut crate::expressions::operand_owners::CohortOperandOwners,
) -> Result<(), Diagnostic> {
    let frontier = cohort.typed_expressions;
    let conformance_frontier = cohort.conformances;
    let sites = program
        .expression_table
        .iter_expressions_from(frontier + 1)
        .filter_map(|(handle, node)| match node {
            ExpressionNode::Binary(binary)
                if matches!(
                    binary.operator,
                    BinaryOperator::Equal | BinaryOperator::NotEqual
                ) =>
            {
                Some((handle, *binary))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let has_new_synthesized = program
        .conformances()
        .iter()
        .skip(conformance_frontier)
        .any(|conformance| {
            matches!(
                program.symbols.sealed_intrinsic(conformance.trait_symbol),
                Some(SealedIntrinsic::EqualityProtocol | SealedIntrinsic::EqualityEvidence)
            ) && conformance.rows.iter().any(|row| {
                row.source == ConformanceRowSource::Synthesized
                    && program.symbols.sealed_intrinsic(row.declaring_trait)
                        == Some(SealedIntrinsic::EqualityProtocol)
            })
        });
    if sites.is_empty() && !has_new_synthesized {
        return Ok(());
    }
    let (family, realizations) = prepare_selections(program)?;
    let synthesized = family
        .iter()
        .filter(|entry| entry.ordinal >= conformance_frontier && entry.selection.synthesized)
        .map(|entry| {
            (
                entry.application,
                entry.selection.conformance,
                entry.evidence,
            )
        })
        .collect::<Vec<_>>();
    let mut types = crate::types::typing_queries::DeclaredExpressionTypes::default();
    let mut preparation = Preparation {
        program,
        family: &family,
    };
    let mut composed_laws = Vec::new();
    let mut visiting = Vec::new();
    for (application, conformance, evidence) in synthesized {
        let site = preparation.declaration_site(conformance);
        visiting.clear();
        if let Some(path) = preparation.validate(application, site, evidence, &mut visiting)? {
            return Err(Diagnostic::error(format!(
                "`{}` cannot derive equality for `{}`: field `{path}` is a float; write `equals` and its law manually",
                preparation.program.symbols.display_path(conformance, "::"),
                preparation.program.display_type_reference(application),
            ))
            .with_source_span(site)
            .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid));
        }
        if evidence {
            preparation.compose_field_laws(application, conformance, site, &mut composed_laws)?;
        }
    }
    for (machine_symbol, body) in composed_laws {
        for statement in preparation.program.statement_table.statements(body) {
            owners.propagate_statement_under(preparation.program, machine_symbol, statement);
        }
    }
    if sites.is_empty() {
        return Ok(());
    }
    owners.ensure(preparation.program, cohort);
    let mut identities_by_slot: Vec<Option<NormalizedTypeIdentity>> = Vec::new();
    let cached_identity = |program: &TypedTrees,
                           identities_by_slot: &mut Vec<Option<NormalizedTypeIdentity>>,
                           reference: TypeReferenceHandle| {
        let slot = reference.arena_index() as usize;
        if identities_by_slot.len() <= slot {
            identities_by_slot.resize(slot + 1, None);
        }
        *identities_by_slot[slot]
            .get_or_insert_with(|| program.package_qualified_type_identity(reference))
    };
    let is_plain_builtin_primitive = |program: &TypedTrees, reference: TypeReferenceHandle| {
        matches!(
            program.type_reference_table.type_reference(reference),
            TypeReferenceNode::Named { symbol, .. }
                if program.symbols.builtin_type_atom(*symbol).is_some()
        )
    };
    for (handle, binary) in sites {
        let mut site = preparation.program.expression_table.source_span(handle);
        let mut owner_iter = owners.expression_owners(handle);
        let Some(first_owner) = owner_iter.next() else {
            continue;
        };
        let second_owner = owner_iter.next();
        let own_for = |owner: SymbolHandle| {
            if realizations.is_empty() {
                return None;
            }
            let key = (owner.arena_index(), owner.generation());
            let position = realizations
                .partition_point(|(symbol, _)| (symbol.arena_index(), symbol.generation()) < key);
            realizations
                .get(position)
                .filter(|(symbol, _)| *symbol == owner)
                .map(|(_, identity)| *identity)
        };
        let first_own = own_for(first_owner);
        let first_pair = (
            types.get(preparation.program, first_owner, binary.left),
            types.get(preparation.program, first_owner, binary.right),
        );
        if second_owner.is_none()
            && first_own.is_none()
            && first_pair
                .0
                .is_none_or(|r| is_plain_builtin_primitive(preparation.program, r))
            && first_pair
                .1
                .is_none_or(|r| is_plain_builtin_primitive(preparation.program, r))
        {
            continue;
        }
        let mut operands = None;
        let mut operand_identities = None;
        let mut own_synthesis = None;
        for (index, owner) in std::iter::once(first_owner)
            .chain(second_owner)
            .chain(owner_iter)
            .enumerate()
        {
            let (pair, own) = if index == 0 {
                (first_pair, first_own)
            } else {
                (
                    (
                        types.get(preparation.program, owner, binary.left),
                        types.get(preparation.program, owner, binary.right),
                    ),
                    own_for(owner),
                )
            };
            let identities = (
                pair.0.map(|reference| {
                    cached_identity(preparation.program, &mut identities_by_slot, reference)
                }),
                pair.1.map(|reference| {
                    cached_identity(preparation.program, &mut identities_by_slot, reference)
                }),
            );
            if [identities.0, identities.1]
                .into_iter()
                .flatten()
                .any(|identity| !identity.is_valid())
            {
                return Err(
                    Diagnostic::error("equality operand lost its complete type identity")
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::EqualitySynthesisInvalid,
                        ),
                );
            }
            if operand_identities.is_some_and(|previous| previous != identities) {
                return Err(Diagnostic::error(
                    "equality occurrence has conflicting operand contexts",
                )
                .with_source_span(preparation.program.expression_table.source_span(handle))
                .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid));
            }
            operands = Some(pair);
            operand_identities = Some(identities);
            if own_synthesis.is_some_and(|previous| previous != own) {
                return Err(Diagnostic::error(
                    "equality occurrence has conflicting synthesis owners",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid));
            }
            own_synthesis = Some(own);
            if site.span.start == site.span.end {
                // A generated comparison selects from the package that owns it.
                site = preparation.declaration_site(owner);
            }
        }
        let Some((Some(left), Some(right))) = operands else {
            // Keep the original comparison for the lowered-form checker. An
            // unknown type supplies neither equality eligibility nor a result.
            continue;
        };
        let own_synthesis = own_synthesis.flatten();
        let mut observed = |reference| {
            let Some(expected) = own_synthesis else {
                // Equality observes the borrowed value, just as its ordinary
                // shared-operand machine does. Retain the complete referent
                // type, including qualifications; this supplies no read loan.
                // The lowered-form checker still admits the actual read.
                if let TypeReferenceNode::Reference {
                    referee, access, ..
                } = preparation
                    .program
                    .type_reference_table
                    .type_reference(reference)
                    && access.is_readable()
                {
                    return Ok(*referee);
                }
                return Ok(reference);
            };
            let TypeReferenceNode::Reference {
                referee,
                access: language_core::ReferenceAccess::Shared,
                ..
            } = preparation
                .program
                .type_reference_table
                .type_reference(reference)
            else {
                return Err(Diagnostic::error(
                    "synthesized comparison lost its exact borrowed operand",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid));
            };
            let referee = *referee;
            if cached_identity(preparation.program, &mut identities_by_slot, referee) != expected {
                return Err(Diagnostic::error(
                    "synthesized comparison borrowed a different data application",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid));
            }
            Ok(referee)
        };
        let left_type = observed(left)?;
        let right_type = observed(right)?;
        let already_borrowed = [left != left_type, right != right_type];
        let left_data = preparation.data(left_type);
        if left_type == right_type {
            let Some(data) = left_data else {
                continue;
            };
            if preparation.is_implicit_data(data) {
                continue;
            }
        } else {
            let right_data = preparation.data(right_type);
            if left_data.is_none() && right_data.is_none() {
                continue;
            }
            let left_is_implicit = left_data.is_some_and(|data| preparation.is_implicit_data(data));
            if cached_identity(preparation.program, &mut identities_by_slot, left_type)
                != cached_identity(preparation.program, &mut identities_by_slot, right_type)
            {
                return Err(Diagnostic::error("cannot compare values with `==`/`!=`: the operands are different data types (equality requires both operands to be the same type)")
                    .with_source_span(preparation.program.expression_table.source_span(handle))
                    .with_refusal_kind(diagnostics::TypingRefusalKind::EqualityOperandTypeMismatch));
            }
            if left_is_implicit {
                continue;
            }
        }
        let comparison = preparation.compare(
            left_type,
            binary.left,
            binary.right,
            site,
            own_synthesis,
            already_borrowed,
        )?;
        let comparison = if binary.operator == BinaryOperator::NotEqual {
            let false_value = preparation.insert(ExpressionNode::Boolean(false));
            preparation.binary(comparison, BinaryOperator::Equal, false_value)
        } else {
            comparison
        };
        let node = preparation
            .program
            .expression_table
            .expression(comparison)
            .clone();
        complete_expanded_equality(preparation.program, handle)?;
        *preparation.program.expression_table.expression_mut(handle) = node;
        owners.propagate_expression(preparation.program, handle);
    }
    Ok(())
}

/// Expansion has selected the core equality rule. Complete its original
/// operator question here; generated calls separately retain their exact
/// conformance and requirement. One intrinsic receipt covers both a selected
/// call and structural expansion, including the negation used for `!=`.
fn complete_expanded_equality(
    program: &mut TypedTrees,
    expression: ExpressionHandle,
) -> Result<(), Diagnostic> {
    use crate::declaration_selection::{
        AuthoredDeclarationSelectionIntrinsic as Intrinsic,
        AuthoredDeclarationSelectionKind as Kind,
        AuthoredDeclarationSelectionLateBinding as Binding,
        AuthoredDeclarationSelectionTarget as Target,
    };
    let span = program.expression_table.source_span(expression);
    let mut first_to_finalize = None;
    let mut extra_to_finalize = Vec::new();
    for occurrence in program
        .expression_table
        .authored_selection_occurrences(expression)
    {
        let selection = program
            .authored_declaration_selections()
            .get(occurrence)
            .copied()
            .ok_or_else(|| {
                Diagnostic::error("expanded equality lost its source selection")
                    .with_source_span(span)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid)
            })?;
        if selection.kind() != Kind::Operator || selection.source_span() != span {
            continue;
        }
        match selection.target() {
            Target::Intrinsic(Intrinsic::BuiltinOperator) => {}
            Target::LateBound(Binding::CheckedOperator) => {
                if first_to_finalize.is_none() {
                    first_to_finalize = Some(occurrence);
                } else {
                    extra_to_finalize.push(occurrence);
                }
            }
            _ => {
                return Err(Diagnostic::error(
                    "expanded equality conflicts with its source selection",
                )
                .with_source_span(span)
                .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid));
            }
        }
    }
    for occurrence in first_to_finalize.into_iter().chain(extra_to_finalize) {
        program
            .finalize_authored_intrinsic_selection(
                occurrence,
                Binding::CheckedOperator,
                Intrinsic::BuiltinOperator,
            )
            .map_err(|error| {
                Diagnostic::error(format!(
                    "internal compiler error: failed to preserve expanded equality resolution: {error:?}"
                ))
                .with_source_span(span)
                .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid)
            })?;
    }
    Ok(())
}

struct Preparation<'program> {
    program: &'program mut TypedTrees,
    family: &'program [PreparedSelection],
}

impl<'program> Preparation<'program> {
    fn data(&self, reference: TypeReferenceHandle) -> Option<&DataDefinition> {
        self.program.closed_data_definition(
            self.program
                .type_reference_table
                .unconstrained_type_reference(reference),
        )
    }

    /*
        The source position a declaration's own comparisons select from: a
        synthesized body compares fields as its declaring package would.
    */
    fn declaration_site(&self, symbol: SymbolHandle) -> source_text::SourceSpan {
        self.program
            .symbols
            .symbol_provenance_source_span(symbol)
            .unwrap_or_default()
    }

    /*
        A comparison at `site` may select only an implementation it could name:
        one private to its own package, or a public one its file imports, under
        the exposure rule authored operator selection applies
        (conformances.md, "Declaration and selection"; "There is no ambient
        search"). Another package's private or unimported implementation is
        neither a candidate nor a rival.
    */
    fn is_visible(&self, entry: &PreparedSelection, site: source_text::SourceSpan) -> bool {
        let symbols = &self.program.symbols;
        let conformance = entry.selection.conformance;
        (entry.is_public
            || symbols
                .symbol_provenance_source_span(conformance)
                .is_none_or(|declaration| symbols.same_source_package(site, declaration)))
            && symbols.source_reference_may_select_symbol(site, conformance)
    }

    fn selection(
        &self,
        reference: TypeReferenceHandle,
        site: source_text::SourceSpan,
    ) -> Result<&'program Selection, Diagnostic> {
        if self.family.is_empty() {
            return Err(Diagnostic::error(format!(
                "type `{}` is not Equatable: structural equality requires an exact named core Equatable implementation",
                self.program.display_type_reference(reference)
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::EqualityNotImplemented));
        }
        let identity = self.program.package_qualified_type_identity(reference);
        let first = self
            .family
            .partition_point(|entry| entry.identity < identity);
        let declared_len = self.family[first..]
            .iter()
            .take_while(|entry| entry.identity == identity)
            .count();
        let declared = &self.family[first..first + declared_len];
        let mut visible = declared.iter().filter(|entry| self.is_visible(entry, site));
        let Some(entry) = visible.next() else {
            if !declared.is_empty() {
                return Err(Diagnostic::error(format!(
                    "type `{}` is not Equatable here: its Equatable implementation is private to another package or not imported by this file",
                    self.program.display_type_reference(reference)
                ))
                .with_refusal_kind(diagnostics::TypingRefusalKind::EqualityNotImplemented));
            }
            return Err(Diagnostic::error(format!(
                "type `{}` is not Equatable: structural equality requires an exact named core Equatable implementation",
                self.program.display_type_reference(reference)
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::EqualityNotImplemented));
        };
        if visible.next().is_some() {
            return Err(Diagnostic::error(format!(
                "type `{}` has multiple Equatable implementations; the operator selects at most one",
                self.program.display_type_reference(reference)
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::EqualityAmbiguous));
        }
        Ok(&entry.selection)
    }

    fn is_primitive(&self, reference: TypeReferenceHandle) -> bool {
        let reference = self
            .program
            .type_reference_table
            .unconstrained_type_reference(reference);
        !matches!(
            self.program.type_reference_table.type_reference(reference),
            TypeReferenceNode::Reference { .. }
        ) && self.program.primitive_type_reference(reference).is_some()
    }

    fn is_implicit_data(&self, data: &DataDefinition) -> bool {
        if data.quotient.is_some() {
            return false;
        }
        let members = self.program.data_members(data);
        DataDefinition::shape_kind_from_members(members) == DataShapeKind::Enum
            && members.iter().all(|member| matches!(member, DataMember::Variant(variant) if self.program.data_payload_fields(variant).is_empty()))
    }

    fn is_implicit(&self, reference: TypeReferenceHandle) -> bool {
        self.data(reference)
            .is_some_and(|data| self.is_implicit_data(data))
    }

    fn is_text(&self, reference: TypeReferenceHandle) -> bool {
        let table = &self.program.type_reference_table;
        match table.type_reference(reference) {
            TypeReferenceNode::Reference { referee, .. } => {
                match table.type_reference(table.unconstrained_type_reference(*referee)) {
                    TypeReferenceNode::Slice { element_type } => {
                        self.program.primitive_type_reference(*element_type)
                            == Some(symbols::PrimitiveType::U8)
                    }
                    _ => false,
                }
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } if table.constraints(*constraints).iter().any(|constraint| {
                matches!(
                    constraint,
                    crate::source_state::types::TypeConstraintNode::Domain(_)
                )
            }) =>
            {
                match table.type_reference(*base_type) {
                    TypeReferenceNode::FixedArray { element_type, .. }
                        if self.program.closed_fixed_array_length(*base_type).is_some() =>
                    {
                        self.program.primitive_type_reference(*element_type)
                            == Some(symbols::PrimitiveType::U8)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// Validate the selected structural comparison. A synthesized proof law
    /// also needs identity evidence for every field the comparison inlines.
    /// Return the path to a float field that cannot supply that evidence.
    fn validate(
        &self,
        application: TypeReferenceHandle,
        site: source_text::SourceSpan,
        evidence: bool,
        visiting: &mut Vec<NormalizedTypeIdentity>,
    ) -> Result<Option<String>, Diagnostic> {
        let identity = self.program.package_qualified_type_identity(application);
        if visiting.contains(&identity) {
            return Err(Diagnostic::error(
                "recursive Equatable implementations cannot synthesize terminating structural equality",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid));
        }
        let data = self.data(application).ok_or_else(|| {
            Diagnostic::error("structural equality needs its complete closed data application")
                .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid)
        })?;
        if data.quotient.is_some() {
            return Err(Diagnostic::error(
                "quotient equality requires a lifted operation with an equivalence law, not an `Equatable` binding",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::QuotientEqualityRequiresLiftedLaw));
        }
        let owner = data.name.as_str();
        visiting.push(identity);
        let fields = self
            .program
            .data_members(data)
            .iter()
            .flat_map(|member| match member {
                DataMember::Field(field) => std::slice::from_ref(field).into(),
                DataMember::Variant(variant) => self.program.data_payload_fields(variant),
            });
        for field in fields {
            let reference = self
                .program
                .type_reference_table
                .unconstrained_type_reference(field.type_reference);
            if let Some(primitive) = self.program.primitive_type_reference(reference) {
                if evidence
                    && matches!(
                        primitive,
                        symbols::PrimitiveType::F32 | symbols::PrimitiveType::F64
                    )
                {
                    visiting.pop();
                    return Ok(Some(field.name.to_string()));
                }
                if !matches!(
                    self.program.type_reference_table.type_reference(reference),
                    TypeReferenceNode::Reference { .. }
                ) {
                    continue;
                }
            }
            if self.is_text(field.type_reference) || self.is_implicit(field.type_reference) {
                continue;
            }
            let selected = match self.selection(field.type_reference, site) {
                Ok(selected) => selected,
                Err(error) => {
                    visiting.pop();
                    let kind = error
                        .refusal_kind
                        .unwrap_or(diagnostics::RefusalKind::Typing(
                            diagnostics::TypingRefusalKind::EqualityNotImplemented,
                        ));
                    return Err(Diagnostic::error(format!(
                        "field `{}` of `{owner}` is not Equatable: {}",
                        field.name, error.message
                    ))
                    .with_refusal_kind(kind));
                }
            };
            if selected.synthesized {
                let site = self.declaration_site(selected.conformance);
                match self.validate(field.type_reference, site, evidence, visiting) {
                    Ok(Some(inner)) => {
                        visiting.pop();
                        return Ok(Some(format!("{}.{inner}", field.name)));
                    }
                    Ok(None) => {}
                    Err(error) => {
                        visiting.pop();
                        return Err(error);
                    }
                }
            }
        }
        visiting.pop();
        Ok(None)
    }

    /// The outer law can cite the matching theorem of each selected component.
    /// Calls in the generated body owe ordinary preconditions and contribute
    /// only what the checked implementation guarantees.
    fn compose_field_laws(
        &mut self,
        application: TypeReferenceHandle,
        conformance: SymbolHandle,
        site: source_text::SourceSpan,
        composed: &mut Vec<(
            SymbolHandle,
            arena::HandleSpan<crate::source_state::statement::StatementNode>,
        )>,
    ) -> Result<(), Diagnostic> {
        use crate::source_state::statement::StatementNode;

        let laws = self
            .program
            .conformance_by_symbol(conformance)
            .ok_or_else(|| {
                Diagnostic::error("structural equality law lost its conformance")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid)
            })?
            .rows
            .iter()
            .filter(|row| {
                row.source == ConformanceRowSource::Synthesized
                    && self.program.symbols.sealed_intrinsic(row.declaring_trait)
                        == Some(SealedIntrinsic::EqualityEvidence)
            })
            .map(|row| {
                (
                    row.realization_machine,
                    row.realization_state,
                    row.requirement,
                    row.declaring_trait,
                    row.requirement_name.clone(),
                )
            })
            .collect::<Vec<_>>();
        let mut path_buf = Vec::new();
        let mut paths = Vec::new();
        for (
            realization_machine,
            realization_state,
            requirement,
            declaring_trait,
            requirement_name,
        ) in laws
        {
            let machine = self
                .program
                .machine_by_symbol(realization_machine)
                .ok_or_else(|| {
                    Diagnostic::error("structural equality law lost its realization")
                        .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid)
                })?;
            let state = (0..machine.states.count())
                .map(|position| machine.states.handle_at(position))
                .find(|state| self.program.machine_states.get(*state).symbol == realization_state)
                .ok_or_else(|| {
                    Diagnostic::error("structural equality law lost its state")
                        .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid)
                })?;
            let declaration = self.program.machine_states.get(state);
            let formals = self.program.state_parameters(declaration);
            let mut formals = formals.iter();
            let (Some(left), Some(right), None) = (formals.next(), formals.next(), formals.next())
            else {
                return Err(
                    Diagnostic::error("structural equality law needs two operands")
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::EqualitySynthesisInvalid,
                        ),
                );
            };
            path_buf.clear();
            paths.clear();
            self.collect_field_laws(
                application,
                site,
                requirement,
                declaring_trait,
                &mut path_buf,
                &mut paths,
            )?;
            if paths.is_empty() {
                continue;
            }
            let roots = [left, right]
                .map(|p| (p.symbol, p.name.clone()))
                .map(|(symbol, name)| self.named_operand(symbol, name));
            let mut statements = Vec::with_capacity(paths.len());
            for (selected, law_requirement, path) in paths.drain(..) {
                let mut operands = roots;
                for field in &path {
                    for operand in &mut operands {
                        *operand = self.field(field, None, *operand)?;
                    }
                }
                let expression = self.selected_call(
                    selected,
                    law_requirement,
                    requirement_name.clone(),
                    operands,
                );
                statements.push(StatementNode::Evaluate {
                    expression,
                    discards_result: false,
                });
            }
            let body = self.program.statement_table.insert_statements(statements);
            self.program.machine_states.get_mut(state).statement_nodes = body;
            composed.push((realization_machine, body));
        }
        Ok(())
    }

    fn collect_field_laws(
        &self,
        application: TypeReferenceHandle,
        site: source_text::SourceSpan,
        requirement: SymbolHandle,
        declaring_trait: SymbolHandle,
        path: &mut Vec<DataField>,
        citations: &mut Vec<(&'program Selection, SymbolHandle, Vec<DataField>)>,
    ) -> Result<(), Diagnostic> {
        let data = self.data(application).ok_or_else(|| {
            Diagnostic::error("structural equality law lost its data declaration")
                .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid)
        })?;
        for member in self.program.data_members(data) {
            let DataMember::Field(field) = member else {
                continue;
            };
            if field.relevance.is_erased()
                || self.is_primitive(field.type_reference)
                || self.is_implicit(field.type_reference)
                || self.is_text(field.type_reference)
            {
                continue;
            }
            let selected = self.selection(field.type_reference, site)?;
            if selected.synthesized {
                path.push(field.clone());
                let result = self.collect_field_laws(
                    field.type_reference,
                    self.declaration_site(selected.conformance),
                    requirement,
                    declaring_trait,
                    path,
                    citations,
                );
                path.pop();
                result?;
            } else if let Some(component_law) = self
                .program
                .conformance_by_symbol(selected.conformance)
                .and_then(|implementation| {
                    implementation.rows.iter().find(|row| {
                        row.requirement == requirement && row.declaring_trait == declaring_trait
                    })
                })
            {
                let mut citation_path = Vec::with_capacity(path.len() + 1);
                citation_path.extend(path.iter().cloned());
                citation_path.push(field.clone());
                citations.push((selected, component_law.requirement, citation_path));
            }
        }
        Ok(())
    }

    fn named_operand(
        &mut self,
        symbol: SymbolHandle,
        name: crate::source_state::name::Identifier,
    ) -> ExpressionHandle {
        let mut names = arena::HandleSpan::empty();
        self.program
            .expression_table
            .push_name_path_member(&mut names, name);
        let mut symbols = arena::HandleSpan::empty();
        self.program
            .expression_table
            .push_name_path_member_symbol(&mut symbols, symbol);
        self.insert(ExpressionNode::Name(TableNamePath::new(
            names, symbols, symbol, symbol,
        )))
    }

    fn compare(
        &mut self,
        application: TypeReferenceHandle,
        left: ExpressionHandle,
        right: ExpressionHandle,
        mut site: source_text::SourceSpan,
        own_synthesis: Option<NormalizedTypeIdentity>,
        already_borrowed: [bool; 2],
    ) -> Result<ExpressionHandle, Diagnostic> {
        if self.is_primitive(application) || self.is_text(application) {
            return Ok(self.binary(left, BinaryOperator::Equal, right));
        }
        if let Some(data) = self.data(application) {
            if data.quotient.is_some() {
                return Err(Diagnostic::error(
                    "quotient equality requires a lifted operation with an equivalence law, not an `Equatable` binding",
                )
                .with_refusal_kind(
                    diagnostics::TypingRefusalKind::QuotientEqualityRequiresLiftedLaw,
                ));
            }
            if self.is_implicit_data(data) {
                return Ok(self.binary(left, BinaryOperator::Equal, right));
            }
        }
        let identity = self.program.package_qualified_type_identity(application);
        if own_synthesis != Some(identity) {
            let selected = self.selection(application, site)?;
            if !selected.synthesized {
                return self.call(selected, left, right, already_borrowed);
            }
            // The inlined structural body selects its fields as its declaring
            // package does, not as this comparison's package would.
            site = self.declaration_site(selected.conformance);
        }
        let (symbol, name, fields, variants) = {
            let data = self.data(application).ok_or_else(|| {
                Diagnostic::error("equality lost its closed application")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid)
            })?;
            let members = self.program.data_members(data);
            let mut has_fields = false;
            let mut fields = Vec::new();
            let mut variants = Vec::new();
            for member in members {
                match member {
                    DataMember::Field(field) => {
                        has_fields = true;
                        if !field.relevance.is_erased() {
                            fields.push(field.clone());
                        }
                    }
                    DataMember::Variant(variant) => {
                        variants.push(variant.clone());
                    }
                }
            }
            if has_fields && fields.is_empty() {
                return Err(Diagnostic::error(
                    "structural equality cannot compare a record whose every field is erased",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid));
            }
            let name = (!variants.is_empty()).then(|| data.name.clone());
            (data.symbol, name, fields, variants)
        };
        let mut combined: Option<ExpressionHandle> = None;
        self.fold_fields(&mut combined, &fields, None, left, right, site)?;
        if !variants.is_empty() {
            let name = name.as_ref().expect("variants present");
            let left_case = self.literal_case(left);
            let right_case = self.literal_case(right);
            let mut alternatives: Option<ExpressionHandle> = None;
            for variant in variants {
                if left_case.is_some_and(|case| case != variant.symbol)
                    || right_case.is_some_and(|case| case != variant.symbol)
                {
                    continue;
                }
                let raw_payload = self.program.data_payload_fields(&variant);
                let payload_fields: Vec<DataField> = if raw_payload.is_empty() {
                    Vec::new()
                } else {
                    raw_payload
                        .iter()
                        .filter(|field| !field.relevance.is_erased())
                        .cloned()
                        .collect()
                };
                let left_tag = self.tag_with_case(symbol, name, &variant, left, left_case);
                let right_tag = self.tag_with_case(symbol, name, &variant, right, right_case);
                let mut same = Some(self.binary(left_tag, BinaryOperator::And, right_tag));
                if !payload_fields.is_empty() {
                    self.fold_fields(
                        &mut same,
                        &payload_fields,
                        Some(&variant),
                        left,
                        right,
                        site,
                    )?;
                }
                self.fold_push(
                    &mut alternatives,
                    same.expect("tags seeded"),
                    BinaryOperator::Or,
                );
            }
            let variants_expr =
                alternatives.unwrap_or_else(|| self.insert(ExpressionNode::Boolean(false)));
            self.fold_push(&mut combined, variants_expr, BinaryOperator::And);
        }
        Ok(combined.unwrap_or_else(|| self.insert(ExpressionNode::Boolean(true))))
    }

    fn fold_fields(
        &mut self,
        acc: &mut Option<ExpressionHandle>,
        fields: &[DataField],
        variant: Option<&DataVariant>,
        left: ExpressionHandle,
        right: ExpressionHandle,
        site: source_text::SourceSpan,
    ) -> Result<(), Diagnostic> {
        for field in fields {
            if field.relevance.is_erased() {
                continue;
            }
            let left = self.field(field, variant, left)?;
            let right = self.field(field, variant, right)?;
            let comparison =
                self.compare(field.type_reference, left, right, site, None, [false; 2])?;
            self.fold_push(acc, comparison, BinaryOperator::And);
        }
        Ok(())
    }

    fn field(
        &mut self,
        field: &DataField,
        variant: Option<&DataVariant>,
        mut receiver: ExpressionHandle,
    ) -> Result<ExpressionHandle, Diagnostic> {
        while let ExpressionNode::Borrow(borrow) =
            self.program.expression_table.expression(receiver)
        {
            receiver = borrow.target;
        }
        if let ExpressionNode::StructLiteral(literal) =
            self.program.expression_table.expression(receiver)
        {
            return self
                .program
                .expression_table
                .struct_fields(literal.fields)
                .iter()
                .find(|value| value.name == field.name)
                .map(|value| value.value)
                .ok_or_else(|| {
                    Diagnostic::error(format!(
                        "structural equality literal omits field `{}`",
                        field.name
                    ))
                    .with_refusal_kind(diagnostics::TypingRefusalKind::EqualitySynthesisInvalid)
                });
        }
        Ok(self.insert(ExpressionNode::Member(TableMemberExpression {
            receiver,
            member: field.name.clone(),
            selection: MemberSelection::Field(field.symbol),
            case_variant: variant.map(|variant| variant.name.clone()),
        })))
    }

    fn tag_with_case(
        &mut self,
        data: SymbolHandle,
        name: &crate::source_state::name::Identifier,
        variant: &DataVariant,
        value: ExpressionHandle,
        literal_case: Option<SymbolHandle>,
    ) -> ExpressionHandle {
        if let Some(case) = literal_case {
            return self.insert(ExpressionNode::Boolean(case == variant.symbol));
        }
        let mut members = arena::HandleSpan::empty();
        self.program
            .expression_table
            .push_name_path_member(&mut members, name.clone());
        self.program
            .expression_table
            .push_name_path_member(&mut members, variant.name.clone());
        let mut member_symbols = arena::HandleSpan::empty();
        self.program
            .expression_table
            .push_name_path_member_symbol(&mut member_symbols, data);
        self.program
            .expression_table
            .push_name_path_member_symbol(&mut member_symbols, variant.symbol);
        let case = self.insert(ExpressionNode::Name(TableNamePath::new(
            members,
            member_symbols,
            data,
            variant.symbol,
        )));
        self.binary(value, BinaryOperator::CaseMembership, case)
    }

    fn literal_case(&self, mut value: ExpressionHandle) -> Option<SymbolHandle> {
        while let ExpressionNode::Borrow(borrow) = self.program.expression_table.expression(value) {
            value = borrow.target;
        }
        match self.program.expression_table.expression(value) {
            ExpressionNode::StructLiteral(literal) => literal.case_symbol,
            ExpressionNode::Name(path)
                if path.symbol.is_valid()
                    && self.program.symbols.get(path.symbol).kind
                        == symbols::SymbolKind::Variant =>
            {
                Some(path.symbol)
            }
            _ => None,
        }
    }

    fn call(
        &mut self,
        selected: &Selection,
        left: ExpressionHandle,
        right: ExpressionHandle,
        already_borrowed: [bool; 2],
    ) -> Result<ExpressionHandle, Diagnostic> {
        let arguments = [(left, already_borrowed[0]), (right, already_borrowed[1])].map(
            |(target, borrowed)| {
                let target = if borrowed {
                    self.insert(ExpressionNode::Unary(
                        crate::source_state::expression::TableUnaryExpression {
                            operator: crate::source_state::expression::UnaryOperator::Dereference,
                            operand: target,
                        },
                    ))
                } else {
                    target
                };
                self.insert(ExpressionNode::Borrow(TableBorrowExpression {
                    target,
                    access: language_core::ReferenceAccess::Shared,
                }))
            },
        );
        Ok(self.selected_call(
            selected,
            selected.requirement,
            crate::source_state::name::Identifier::generated("equals"),
            arguments,
        ))
    }

    fn selected_call(
        &mut self,
        selected: &Selection,
        requirement: SymbolHandle,
        member: crate::source_state::name::Identifier,
        arguments: [ExpressionHandle; 2],
    ) -> ExpressionHandle {
        let arguments = self
            .program
            .expression_table
            .insert_expression_handles(arguments);
        let receiver = self.named_operand(selected.conformance, selected.name.clone());
        self.insert(ExpressionNode::Call(Box::new(TableCallExpression {
            authored_operator: None,
            receiver,
            target_symbol: requirement,
            target: member,
            arguments,
            operational_acknowledgement: language_core::CallOperationalAcknowledgement {
                origin: language_core::CallOperationalAcknowledgementOrigin::CompilerSynthesized,
                ..Default::default()
            },
            authored_call_selection: None,
            authored_call_binding: None,
            authored_machine_application: Default::default(),
            requirement_application: Default::default(),
            exact_coercion_target: Default::default(),
            static_machine_parameter: Default::default(),
            callback_result_relation: Default::default(),
            static_requirement_dispatch: None,
            machine_arguments: Box::default(),
            runtime_call: None,
            quotient_operation: None,
            private_layout_operation: None,
            installed_interrupt_operation: None,
            layout_query: None,
            native_code_layout: None,
            build_selection: Default::default(),
            evidence_arguments: Box::default(),
        })))
    }

    fn insert(&mut self, expression: ExpressionNode) -> ExpressionHandle {
        self.program.expression_table.insert(expression)
    }
    fn binary(
        &mut self,
        left: ExpressionHandle,
        operator: BinaryOperator,
        right: ExpressionHandle,
    ) -> ExpressionHandle {
        self.insert(ExpressionNode::Binary(TableBinaryExpression {
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            policy_operands: None,
            negation: false,
            left,
            operator,
            right,
        }))
    }
    fn fold_push(
        &mut self,
        acc: &mut Option<ExpressionHandle>,
        expr: ExpressionHandle,
        operator: BinaryOperator,
    ) {
        *acc = Some(match *acc {
            Some(left) => self.binary(left, operator, expr),
            None => expr,
        });
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn expanded_equality_retains_its_core_meaning_and_selected_call() {
        use crate::declaration_selection::{
            AuthoredDeclarationSelectionIntrinsic as Intrinsic,
            AuthoredDeclarationSelectionKind as Kind, AuthoredDeclarationSelectionTarget as Target,
        };
        use crate::source_state::expression::ExpressionNode;
        let source = "use {omega}/language/core/proof/equality.omg; data Point [copy] { x: i32; } PointEquality satisfies |equality|::Equatable<Point> {}\n\
            data Custom [copy] { x: i32; } CustomEquality satisfies |equality|::Equatable<Custom> {\n\
                machine equals(left: @Custom, right: @Custom) -> bool { false } }\n\
            machine point_equal(left: Point, right: Point) -> bool { left == right }\n\
            machine point_different(left: Point, right: Point) -> bool { left != right }\n\
            machine custom_equal(left: Custom, right: Custom) -> bool { left == right }\n\
            machine custom_different(left: Custom, right: Custom) -> bool { left != right }";
        let program =
            crate::qualified_operator_home_tests::checked_with_equality(&[("main.omg", source)])
                .unwrap();
        let machine = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "point_equal")
            .unwrap();
        let source_id = program
            .symbols
            .symbol_provenance_source_span(machine.symbol)
            .unwrap()
            .source_id;
        let operators = program
            .authored_declaration_selections()
            .iter()
            .filter(|selection| {
                selection.kind() == Kind::Operator && selection.source_span().source_id == source_id
            })
            .collect::<Vec<_>>();
        assert_eq!(
            operators.len(),
            4,
            "each authored equality keeps its question"
        );
        assert!(
            operators.iter().all(
                |selection| selection.target() == Target::Intrinsic(Intrinsic::BuiltinOperator)
            )
        );
        let selected = program
            .conformances()
            .iter()
            .find(|conformance| {
                program
                    .symbols
                    .display_path(conformance.symbol, "::")
                    .contains("CustomEquality")
            })
            .unwrap();
        assert!(program.expression_table.iter_expressions().any(|(_, node)| {
            let ExpressionNode::Call(call) = node else { return false; };
            call.target_symbol == selected.rows[0].requirement
                && matches!(program.expression_table.expression(call.receiver), ExpressionNode::Name(path) if path.symbol == selected.symbol)
        }), "the intrinsic receipt must retain the chosen user's method call");
    }

    #[test]
    fn a_new_synthesized_conformance_is_checked_without_new_comparisons() {
        let source = "use {omega}/language/core/proof/equality.omg;
            data Inner [copy] { x: i32; }
            data Outer [copy] { inner: Inner; }
            Equality satisfies |equality|::Equatable<Outer> {
                machine equals(left: @Outer, right: @Outer) -> bool { false }
            }";
        let mut program =
            crate::qualified_operator_home_tests::checked_with_equality(&[("main.omg", source)])
                .unwrap();
        let frontier = program.expression_table.expression_count();
        // The authored body needs no field comparison. A new synthesized row
        // for the same record must establish equality for Inner.
        let conformance = program.roots.conformances.start();
        program.tables.conformances.get_mut(conformance).rows[0].source =
            super::ConformanceRowSource::Synthesized;
        let cohort = crate::lowerer::TypingCohort::for_expressions(frontier);
        let mut owners = crate::expressions::operand_owners::CohortOperandOwners::deferred();
        let error = super::prepare_in_cohort(&mut program, &cohort, &mut owners).unwrap_err();
        assert!(!owners.is_built());
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::EqualityNotImplemented
            )),
            "{error:?}"
        );
    }

    #[test]
    fn borrowed_enum_comparison_observes_the_exact_referent() {
        let source = "data Kind [copy] { case First; case Last; } machine shared(kind: @Kind) -> bool { kind == Kind::First } machine exclusive(kind: @mutable Kind) -> bool { kind != Kind::Last }";
        let checked =
            crate::qualified_operator_home_tests::checked_with_equality(&[("main.omg", source)]);
        assert!(checked.is_ok(), "{checked:?}");

        let different = format!(
            "{source} data Other [copy] {{ case First; }} machine different(kind: @Kind) -> bool {{ kind == Other::First }}"
        );
        let error = crate::qualified_operator_home_tests::checked_with_equality_diagnostic(&[(
            "main.omg", &different,
        )])
        .unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::EqualityOperandTypeMismatch
            )),
            "{error:?}"
        );
        assert!(error.source_span.is_some(), "{error:?}");
    }

    #[test]
    fn an_authored_row_cannot_replace_missing_quotient_observer_evidence() {
        let source = "use {omega}/language/core/proof/equality.omg; data Point [copy] { x: i32; } Equality satisfies |equality|::Equatable<Point> { machine equals(left: @Point, right: @Point) -> bool { false } }";
        let mut program =
            crate::qualified_operator_home_tests::checked_with_equality(&[("main.omg", source)])
                .unwrap();
        let application = program
            .type_reference_table
            .type_reference_handles(program.conformances()[0].arguments)[0];
        let crate::source_state::data::DataMember::Field(field) =
            &program.data_members(&program.data_definitions()[0])[0]
        else {
            panic!("Point has its scalar carrier field");
        };
        let carrier = field.type_reference;
        program.tables.data_definitions.mutate_handle(
            program.roots.data_definitions.start(),
            |definition| {
                definition.quotient =
                    Some(Box::new(crate::source_state::data::QuotientDefinition {
                        carrier,
                        relation: Vec::new(),
                        relation_symbol: Default::default(),
                        relation_arguments: Default::default(),
                        equivalence: None,
                    }));
            },
        );
        let (family, _) = super::prepare_selections(&program).unwrap();
        let mut preparation = super::Preparation {
            program: &mut program,
            family: &family,
        };
        let missing = crate::source_state::expression::ExpressionHandle::invalid();
        let error = preparation
            .compare(
                application,
                missing,
                missing,
                Default::default(),
                None,
                [false; 2],
            )
            .unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::QuotientEqualityRequiresLiftedLaw
            )),
            "{error:?}"
        );
    }

    /*
        `geo` declares `Point` and its comparison; `app` imports `geo` and
        compares two points. The operator may select only what `app` could
        name: `geo`'s comparison when it is public, never when it is private,
        and never a rival declared by a package `app` does not import.
    */
    fn compare_points_across_packages(
        comparison: &str,
        rival: Option<&str>,
    ) -> Result<crate::source_state::TypedTrees, diagnostics::Diagnostic> {
        let geo = format!(
            "use {{omega}}/language/core/proof/equality.omg; public data Point [copy] {{ x: i32; }} {comparison} satisfies |equality|::Equatable<Point> {{ machine equals(left: @Point, right: @Point) -> bool {{ left.x == right.x }} }}"
        );
        let app = "use {dep}/geo/point.omg as geo; machine same(left: |geo|::Point, right: |geo|::Point) -> bool { left == right }";
        let mut units = vec![(31, "geo/point.omg", geo.as_str()), (32, "app.omg", app)];
        let mut dependencies = vec![(32, "dep", 31)];
        if let Some(rival) = rival {
            units.push((33, "rival.omg", rival));
            dependencies.push((33, "dep", 31));
        }
        crate::qualified_operator_home_tests::packages_with_equality_diagnostic(
            &units,
            &dependencies,
        )
    }

    fn selected_comparison(program: &crate::source_state::TypedTrees) -> Option<&str> {
        program
            .expression_table
            .iter_expressions()
            .find_map(|(_, node)| match node {
                crate::source_state::expression::ExpressionNode::Call(call) => program
                    .conformances()
                    .iter()
                    .find(|conformance| {
                        program.symbols.get(call.target_symbol).parent == conformance.symbol
                            || conformance
                                .rows
                                .iter()
                                .any(|row| row.requirement == call.target_symbol)
                    })
                    .and_then(|conformance| conformance.alias.as_ref())
                    .map(|alias| alias.as_str()),
                _ => None,
            })
    }

    #[test]
    fn equality_selects_a_public_imported_comparison() {
        let program = compare_points_across_packages("public PointEq", None).unwrap();
        assert_eq!(selected_comparison(&program), Some("PointEq"));
    }

    #[test]
    fn equality_refuses_another_packages_private_comparison() {
        let error = compare_points_across_packages("PointEq", None).unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::EqualityNotImplemented
            )),
            "{error:?}"
        );
    }

    #[test]
    fn an_unimported_packages_comparison_is_no_rival() {
        let rival = "use {omega}/language/core/proof/equality.omg; use {dep}/geo/point.omg as geo; public RivalEq satisfies |equality|::Equatable<|geo|::Point> { machine equals(left: @|geo|::Point, right: @|geo|::Point) -> bool { false } }";
        let program = compare_points_across_packages("public PointEq", Some(rival)).unwrap();
        assert_eq!(selected_comparison(&program), Some("PointEq"));
    }

    #[test]
    fn preparing_the_family_keeps_reference_arguments_distinct() {
        let source = "use {omega}/language/core/proof/equality.omg; data Point [copy] { x: i32; } ValueEquality satisfies |equality|::Equatable<Point> { machine equals(left: @Point, right: @Point) -> bool { false } } ReferenceEquality satisfies |equality|::Equatable<Point> { machine equals(left: @Point, right: @Point) -> bool { true } }";
        let mut program =
            crate::qualified_operator_home_tests::checked_with_equality(&[("main.omg", source)])
                .unwrap();
        let operand = program
            .type_reference_table
            .type_reference_handles(program.conformances()[0].arguments)[0];
        let reference = program.type_reference_table.insert(
            crate::source_state::types::TypeReferenceNode::Reference {
                referee: operand,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            },
        );
        let arguments = program
            .type_reference_table
            .insert_type_reference_handles([reference]);
        // Exercise declaration selection only. The ordinary callable checker
        // independently judges whether a row matches this changed application.
        program
            .tables
            .conformances
            .get_mut(program.roots.conformances.handle_at(1))
            .arguments = arguments;
        let (family, _) = super::prepare_selections(&program).unwrap();
        assert_eq!(family.len(), 2);
        assert_ne!(family[0].identity, family[1].identity);
        let preparation = super::Preparation {
            program: &mut program,
            family: &family,
        };
        let site = preparation.declaration_site(family[0].selection.conformance);
        assert_ne!(
            preparation.selection(operand, site).unwrap().conformance,
            preparation.selection(reference, site).unwrap().conformance
        );
    }

    #[test]
    fn substituted_type_fields_and_explicit_rows_keep_one_comparison_owner() {
        let source = "use {omega}/language/core/proof/equality.omg; data Holder<T [copy]> [copy] { value: T; } HolderEquality satisfies |equality|::Equatable<Holder<i32>> { } data Coin [copy] { value: i32; } CoinStructural satisfies |equality|::Equatable<Coin> { } CoinFalse satisfies |equality|::Equatable<Coin> { machine equals(left: @Coin, right: @Coin) -> bool { false } } machine compare(left: Holder<i32>, right: Holder<i32>) -> bool { left == right } machine invoke(left: Coin, right: Coin) -> bool { CoinStructural::equals(@left, @right) }";
        let checked =
            crate::qualified_operator_home_tests::checked_with_equality(&[("main.omg", source)]);
        assert!(checked.is_ok(), "{checked:?}");
        let ambiguous = format!(
            "{source} machine ambiguous(left: Coin, right: Coin) -> bool {{ left == right }}"
        );
        let error = crate::qualified_operator_home_tests::checked_with_equality_diagnostic(&[(
            "main.omg", &ambiguous,
        )])
        .unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::EqualityAmbiguous
            )),
            "{error:?}"
        );
    }

    #[test]
    fn qualified_rows_do_not_share_a_comparison_with_each_other_or_the_plain_record() {
        let source = "use {omega}/language/core/proof/equality.omg; data Point [copy] { x: i32; } domain Point::A; domain Point::B; AEquality satisfies |equality|::Equatable<Point in A> { machine equals(left: @Point in A, right: @Point in A) -> bool { false } } BEquality satisfies |equality|::Equatable<Point in B> { machine equals(left: @Point in B, right: @Point in B) -> bool { true } }";
        let mut program =
            crate::qualified_operator_home_tests::checked_with_equality(&[("main.omg", source)])
                .unwrap();
        let (family, _) = super::prepare_selections(&program).unwrap();
        assert_eq!(family.len(), 2);
        assert_ne!(family[0].identity, family[1].identity);
        let preparation = super::Preparation {
            program: &mut program,
            family: &family,
        };
        let site = preparation.declaration_site(family[0].selection.conformance);
        for row in &family {
            assert_eq!(
                preparation
                    .selection(row.application, site)
                    .unwrap()
                    .conformance,
                row.selection.conformance
            );
        }
        let plain = preparation
            .program
            .type_reference_table
            .peeled_type_reference(family[0].application);
        assert!(
            preparation.selection(plain, site).is_err(),
            "qualified evidence cannot select plain Point equality"
        );
    }
}
