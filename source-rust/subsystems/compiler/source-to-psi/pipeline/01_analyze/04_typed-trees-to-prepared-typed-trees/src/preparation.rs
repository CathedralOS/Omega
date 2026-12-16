//! Prepare typed source for lowering. Specialization binds static calls, then the
//! domain pass resolves the declarations used by those bodies.
//!
//! Output representation types are imported directly from `prepared-source`
//! rather than re-exported through Stage 04:
//!
//! ```compile_fail,E0432
//! use typed_trees_to_prepared_typed_trees::PreparedTypedTrees;
//! ```
//! ```compile_fail,E0432
//! use typed_trees_to_prepared_typed_trees::EntryApplication;
//! ```
//! ```compile_fail,E0432
//! use typed_trees_to_prepared_typed_trees::PreparedValue;
//! ```
//! ```compile_fail,E0432
//! use typed_trees_to_prepared_typed_trees::TargetInputs;
//! ```
//! ```compile_fail,E0432
//! use typed_trees_to_prepared_typed_trees::ValueInputs;
//! ```
//!
//! Internal preparation passes stay private:
//! ```compile_fail,E0603
//! use typed_trees_to_prepared_typed_trees::passes;
//! ```

#![forbid(unsafe_code)]

#[cfg(test)]
use source_declarations::declaration_selection;
#[cfg(test)]
use source_symbol_table::source_inputs;
#[cfg(test)]
use source_symbol_table::source_symbols;
use typed_trees::source_state;

mod passes;
mod side_table_preparation;

pub use side_table_preparation::{
    ExplicitProviderBinding, PreparationOptions, SpecializationRequest, prepare_syntax_side_table,
    prepare_syntax_side_table_with_options, prepare_syntax_side_table_with_requests,
};

use crate::source_state::TypedTrees;
use diagnostics::{Diagnostic, PreparationRefusalKind};
use prepared_source::issuer::PREPARATION;

/// A provider whose bodies the selected target needs. A generic provider
/// keeps its complete argument tuple in the typed source's application table.
#[derive(Clone, Copy)]
pub struct SelectedProvider {
    pub declaration: symbols::SymbolHandle,
    pub application:
        Option<arena::Handle<source_state::product_operand::ProductOperandApplication>>,
}

/// Declarations selected by the consuming product for ordinary specialization.
#[derive(Clone, Copy)]
pub enum SelectedDeclaration {
    Provider(SelectedProvider),
    MachineApplication(prepared_source::EntryApplication),
}

/// Callbacks for values first closed or demanded by newly specialized bodies.
pub trait SpecializedDemand {
    fn evaluate_const_arguments(
        &mut self,
        program: &mut TypedTrees,
        entries: &[(prepared_source::EntryApplication, symbols::SymbolHandle)],
    ) -> Result<Vec<prepared_source::ValueInputs>, Vec<Diagnostic>>;

    fn evaluate_layouts(
        &mut self,
        program: &TypedTrees,
        entries: &[(prepared_source::EntryApplication, symbols::SymbolHandle)],
    ) -> Result<Option<source_state::layout_storage::EvaluatedLayoutTables>, Vec<Diagnostic>>;
}

/// Value inputs for this preparation. A Product can also supply evaluated
/// const arguments and layouts first demanded by a newly specialized body.
/// Materialized calls and other callers with no new deployment requests pass
/// their value slice.
pub struct PreparationValues<'a> {
    pub materialized: &'a [prepared_source::ValueInputs],
    pub specialized: Option<&'a mut dyn SpecializedDemand>,
    /// When present, restricts specialization, default-argument binding,
    /// conformance-header instantiation, and domain-schema preparation to the
    /// declarations in this demanded closure (plus any declarations generated
    /// while preparing them).
    pub demanded: Option<&'a crate::source_state::references::DeclarationSelection>,
}

impl<'a, T: AsRef<[prepared_source::ValueInputs]> + ?Sized> From<&'a T> for PreparationValues<'a> {
    fn from(values: &'a T) -> Self {
        Self {
            materialized: values.as_ref(),
            specialized: None,
            demanded: None,
        }
    }
}

/// Prepare the typed program that stage 05 will lower.
///
/// Cloning the result retains the same source owner for later judgments.
///
/// ```
/// use typed_trees::source_state::TypedTrees;
/// use typed_trees_to_prepared_typed_trees::prepare_typed_trees;
/// let prepared = prepare_typed_trees(TypedTrees::default(), &[], &[]).unwrap();
/// assert!(std::sync::Arc::ptr_eq(prepared.trees(), prepared.clone().trees()));
/// ```
pub fn prepare_typed_trees<'a>(
    mut program: TypedTrees,
    values: impl Into<PreparationValues<'a>>,
    selected: &[SelectedDeclaration],
) -> Result<prepared_source::PreparedTypedTrees, Vec<Diagnostic>> {
    let PreparationValues {
        materialized,
        mut specialized,
        demanded,
    } = values.into();
    let mut values = std::borrow::Cow::Borrowed(materialized);
    let first_stage04_domain_application = program.applied_domain_applications.iter().len();
    let first_preparation_type = program.type_reference_table.type_reference_count();
    let first_preparation_expression = program.expression_table.expression_count();
    let first_preparation_static_apps = program
        .expression_table
        .static_machine_applications()
        .count();
    passes::integer_families::prepare(&mut program).map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(PreparationRefusalKind::IntegerFamilyPreparationFailed),
        ]
    })?;
    // The evaluated argument now has a different application identity from
    // the expression typing saw. Calls and conformance rows share this view.
    let had_initial_static_argument = values.iter().any(|input| {
        matches!(
            input.value,
            prepared_source::PreparedValue::StaticArgument { .. }
        )
    });
    if had_initial_static_argument {
        let signatures = program.applied_callable_signature_requests(program.applied_trait_roots());
        signatures.apply(&mut program).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(PreparationRefusalKind::AppliedCallableSignatureFailed),
            ]
        })?;
    }
    let bound_default_arguments =
        passes::default_arguments::prepare_reporting_changes(&mut program, demanded).map_err(
            |reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(PreparationRefusalKind::DefaultArgumentBindingFailed),
                ]
            },
        )?;
    let original_machines = program.machines().len();
    let original_conformances = program.conformances().len();
    let first_specialized_type = program.type_reference_table.type_reference_count();
    let entries = passes::specialization::prepare_selected(&mut program, selected, demanded)?;
    let first_requirement_type = program.type_reference_table.type_reference_count();
    passes::conformance_headers::prepare(
        &mut program,
        demanded,
        original_machines,
        original_conformances,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(PreparationRefusalKind::ConformanceHeaderPreparationFailed),
        ]
    })?;
    // Substituting a provider's receiver creates fresh type occurrences in its
    // parameters and result. Lowering needs the data declaration at each one.
    if program.type_reference_table.type_reference_count() > first_requirement_type {
        typed_trees::data_applications::prepare_from(&mut program, first_requirement_type)
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason).with_refusal_kind(
                        PreparationRefusalKind::DataApplicationPreparationFailed,
                    ),
                ]
            })?;
    }
    program.settle_applied_service_lineage().map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(PreparationRefusalKind::ServiceLineageSettlementFailed),
        ]
    })?;
    let first_domain_type = program.type_reference_table.type_reference_count();
    let domain_schemas = passes::domain_applications::prepare(
        &mut program,
        demanded,
        first_stage04_domain_application,
    );
    // Machine and data specializations can close const expressions that were
    // open in the template (`u<bits::<T>()>`, `[u8; bits::<T>()]`). Settle
    // those expressions before integer-family reduction and specialized layout
    // evaluation observe them. When Stage 04 introduced no new entries, bound
    // default arguments, or const-argument candidates, skip the follow-up scan.
    let may_have_new_const_arguments = !entries.is_empty()
        || bound_default_arguments
        || had_initial_static_argument
        || has_new_const_argument_candidates(
            &program,
            first_preparation_type,
            first_preparation_expression,
            first_preparation_static_apps,
            original_machines,
            original_conformances,
        );
    if may_have_new_const_arguments && let Some(complete) = specialized.as_deref_mut() {
        let settled = complete.evaluate_const_arguments(&mut program, &entries)?;
        if !settled.is_empty() {
            let had_static_argument = settled.iter().any(|input| {
                matches!(
                    input.value,
                    prepared_source::PreparedValue::StaticArgument { .. }
                )
            });
            values.to_mut().extend(settled);
            if had_static_argument {
                let signatures =
                    program.applied_callable_signature_requests(program.applied_trait_roots());
                signatures.apply(&mut program).map_err(|reason| {
                    vec![
                        Diagnostic::error(reason).with_refusal_kind(
                            PreparationRefusalKind::AppliedCallableSignatureFailed,
                        ),
                    ]
                })?;
            }
            passes::domain_applications::prepare_pending(
                &mut program,
                demanded,
                first_stage04_domain_application,
            );
        }
    }
    passes::integer_families::prepare_from(&mut program, first_specialized_type).map_err(
        |reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(PreparationRefusalKind::IntegerFamilyPreparationFailed),
            ]
        },
    )?;
    // Applying a domain substitutes its carrier and the types used by its predicates.
    // Retain the data members at those new occurrences while the typed trees are mutable.
    if program.type_reference_table.type_reference_count() > first_domain_type {
        typed_trees::data_applications::prepare_from(&mut program, first_domain_type).map_err(
            |reason| {
                vec![
                    Diagnostic::error(reason).with_refusal_kind(
                        PreparationRefusalKind::DataApplicationPreparationFailed,
                    ),
                ]
            },
        )?;
    }
    if let Some(complete) = specialized
        && let Some(layouts) = complete.evaluate_layouts(&program, &entries)?
    {
        layouts.install(&mut program).map_err(|error| {
            vec![
                Diagnostic::error(error)
                    .with_refusal_kind(PreparationRefusalKind::DataApplicationPreparationFailed),
            ]
        })?;
    }
    prepared_source::PreparedTypedTrees::new(PREPARATION, program, &values, entries, domain_schemas)
}

fn has_new_const_argument_candidates(
    program: &TypedTrees,
    first_type: usize,
    first_expression: usize,
    first_static_apps: usize,
    original_machines: usize,
    original_conformances: usize,
) -> bool {
    use crate::source_state::expression::ExpressionNode;
    use crate::source_state::types::{FixedArrayLength, TypeConstraintNode, TypeReferenceNode};

    let has_const_arg = |arguments: &[crate::source_state::types::TypeReferenceHandle]| {
        arguments.iter().any(|argument| {
            matches!(
                program.type_reference_table.type_reference(*argument),
                TypeReferenceNode::ConstExpression(_)
            )
        })
    };

    for (_, node) in program
        .type_reference_table
        .type_reference_rows_from(first_type)
    {
        match node {
            TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::FixedArray {
                length: FixedArrayLength::Expression(_),
                ..
            } => return true,
            TypeReferenceNode::Generic { arguments, .. } => {
                if has_const_arg(
                    program
                        .type_reference_table
                        .type_reference_handles(*arguments),
                ) {
                    return true;
                }
            }
            TypeReferenceNode::Constrained { constraints, .. } => {
                for constraint in program.type_reference_table.constraints(*constraints) {
                    if let TypeConstraintNode::Domain(domain) = constraint
                        && has_const_arg(&domain.arguments)
                    {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }

    if program
        .expression_table
        .static_machine_applications()
        .nth(first_static_apps)
        .is_some()
    {
        return true;
    }

    for (handle, node) in program
        .expression_table
        .iter_expressions_from(first_expression)
    {
        match node {
            ExpressionNode::Call(call) if !call.machine_arguments.is_empty() => return true,
            ExpressionNode::Name(path) if path.static_application.is_valid() => return true,
            ExpressionNode::MachineValue(_) => return true,
            ExpressionNode::Cast(cast) => {
                if has_const_arg(
                    program
                        .type_reference_table
                        .type_reference_handles(cast.semantic_domain_arguments),
                ) {
                    return true;
                }
                if let Some(plan) = program.expression_table.resolved_domain_cast(handle)
                    && plan
                        .added_domains
                        .iter()
                        .chain(&plan.removed_domains)
                        .any(|entry| {
                            has_const_arg(
                                program
                                    .type_reference_table
                                    .type_reference_handles(entry.arguments),
                            )
                        })
                {
                    return true;
                }
            }
            _ => {}
        }
    }

    for implementation in program.conformances().iter().skip(original_conformances) {
        if has_const_arg(
            program
                .type_reference_table
                .type_reference_handles(implementation.arguments),
        ) {
            return true;
        }
    }

    for machine in program.machines().iter().skip(original_machines) {
        for edge in program.machine_trait_conformances(machine) {
            if has_const_arg(
                program
                    .type_reference_table
                    .type_reference_handles(edge.arguments),
            ) {
                return true;
            }
        }
    }

    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_domain_family_prepares_each_retained_carrier_without_rewriting_the_source() {
        use crate::source_state::data::{TypeParameter, TypeParameterKind};
        use crate::source_state::domain::DomainDefinition;
        use crate::source_state::name::Identifier;
        use crate::source_state::types::TypeReferenceNode;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = builder.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain([(SymbolKind::Domain, SymbolNameRef::Static("Distance"))]),
        );
        let domain = declarations.handle_at(symbols::BUILTIN_TYPE_COUNT as u32);
        let children = builder.insert_children(
            domain,
            [
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                (SymbolKind::Parameter, SymbolNameRef::Static("self")),
            ],
        );
        let parameter = children.handle_at(0);
        let subject = children.handle_at(1);
        let mut program = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let target = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: parameter,
                name: Identifier::generated("T"),
            });
        let parameters = program.data_type_parameters.insert_many([TypeParameter {
            symbol: parameter,
            name: Identifier::generated("T"),
            kind: TypeParameterKind::Type,
            ..Default::default()
        }]);
        let identity = program.semantic_domains.intern("Distance");
        program.push_domain_definition(DomainDefinition {
            symbol: domain,
            name: Identifier::generated("Distance"),
            target_type: target,
            type_parameters: parameters,
            subject_symbol: subject,
            semantic_id: identity,
            ..Default::default()
        });
        let mut retained = Vec::new();
        for width in [32, 64] {
            let symbol = program
                .symbols
                .builtin_atom_symbol(symbols::BuiltinTypeAtom::Integer(
                    numerics::integer_carrier::FixedInteger::unsigned(width),
                ))
                .unwrap();
            let carrier = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol,
                    name: Identifier::generated("diagnostic alias"),
                });
            let identity = program
                .retain_domain_application(domain, carrier, &[])
                .unwrap();
            assert_eq!(
                program
                    .retain_domain_application(domain, carrier, &[])
                    .unwrap(),
                identity
            );
            assert!(
                program
                    .domain_definition_for_instance(domain, identity)
                    .is_none()
            );
            assert!(
                program
                    .retain_domain_application(domain, carrier, &[carrier])
                    .is_err()
            );
            retained.push((carrier, identity));
        }
        assert_ne!(retained[0].1, retained[1].1);
        let prepared = prepare_typed_trees(program, &[], &[]).unwrap();
        let prepared = prepared.trees();
        for (carrier, identity) in retained {
            let theory = prepared
                .domain_definition_for_instance(domain, identity)
                .unwrap();
            assert!(prepared.domain_type_parameters(theory).is_empty());
            assert_eq!(
                prepared.package_qualified_type_identity(theory.target_type),
                prepared.package_qualified_type_identity(carrier)
            );
            assert_eq!(
                prepared.symbols.authored_origin(theory.subject_symbol),
                subject
            );
            assert_eq!(
                theory.symbol, domain,
                "application retains the declaring owner"
            );
        }
        let declaration = prepared.domain_definition(domain).unwrap();
        assert_eq!(declaration.target_type, target);
        assert_eq!(declaration.subject_symbol, subject);
        assert_eq!(prepared.domain_type_parameters(declaration).len(), 1);
    }

    #[test]
    fn preparation_preserves_the_program_identity() {
        let program = TypedTrees::default();
        let identity = program.identity;
        let frozen = prepare_typed_trees(program, &[], &[]).unwrap();
        assert_eq!(frozen.trees().identity.get(), identity.get());
    }

    #[test]
    fn a_program_no_pass_has_work_for_crosses_unchanged() {
        // A retained declaration no pass reads is not a reason to refuse.
        let mut program = TypedTrees::default();
        program
            .tables
            .mathematical_definitions
            .insert(crate::source_state::mathematical::MathematicalDefinition::default());
        let before = program.clone();
        let frozen = prepare_typed_trees(program, &[], &[]).unwrap();
        assert_eq!(frozen.into_inner(), before);
    }

    #[test]
    fn demanded_selection_skips_undemanded_domain_schemas() {
        use crate::source_state::data::{TypeParameter, TypeParameterKind};
        use crate::source_state::domain::DomainDefinition;
        use crate::source_state::name::Identifier;
        use crate::source_state::references::DeclarationSelection;
        use crate::source_state::types::TypeReferenceNode;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let domains = builder.insert_children(
            root,
            [
                (SymbolKind::Domain, SymbolNameRef::Static("Demanded")),
                (SymbolKind::Domain, SymbolNameRef::Static("Unused")),
            ],
        );
        let demanded_sym = domains.handle_at(0);
        let unused_sym = domains.handle_at(1);
        let demanded_param = builder
            .insert_children(
                demanded_sym,
                [(SymbolKind::TypeParameter, SymbolNameRef::Static("T"))],
            )
            .handle_at(0);
        let unused_param = builder
            .insert_children(
                unused_sym,
                [(SymbolKind::TypeParameter, SymbolNameRef::Static("U"))],
            )
            .handle_at(0);
        let mut program = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        for (sym, name, param, param_name) in [
            (demanded_sym, "Demanded", demanded_param, "T"),
            (unused_sym, "Unused", unused_param, "U"),
        ] {
            let target = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: param,
                    name: Identifier::generated(param_name),
                });
            let parameters = program.data_type_parameters.insert_many([TypeParameter {
                symbol: param,
                name: Identifier::generated(param_name),
                kind: TypeParameterKind::Type,
                ..Default::default()
            }]);
            let identity = program.semantic_domains.intern(name);
            program.push_domain_definition(DomainDefinition {
                symbol: sym,
                name: Identifier::generated(name),
                target_type: target,
                type_parameters: parameters,
                predicate_presence: language_core::DomainPredicatePresence::Present,
                semantic_id: identity,
                ..Default::default()
            });
        }
        let mut selection = DeclarationSelection::from_symbols([demanded_sym]);
        selection.include(demanded_sym);
        let prepared = prepare_typed_trees(
            program,
            PreparationValues {
                materialized: &[],
                specialized: None,
                demanded: Some(&selection),
            },
            &[],
        )
        .unwrap();
        let schemas: Vec<_> = prepared
            .domain_schemas()
            .iter()
            .map(|schema| schema.declaration)
            .collect();
        assert_eq!(schemas, vec![demanded_sym]);
    }
}
