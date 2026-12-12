//! The structural callable judgment used by specialization and record inspection.
//! Both use the published contract even when a particular generated call could
//! meet a stronger requirement. A comparison needing a proof stays deferred.

use super::{Served, Stop, unserved};
use crate::source_state::TypedTrees;
use crate::source_state::callable_signature_shapes::CallableShapeMismatch;
use crate::source_state::data::{
    TypeParameter, TypeParameterKind, type_parameter_demands_stronger_properties,
};
use crate::source_state::expression::ExpressionNode;
use crate::source_state::machine::Machine;
use crate::source_state::signature::{SignatureContractKind, StateSignature};
use crate::source_state::types::TypeReferenceHandle;
use symbols::SymbolHandle;

/// What a binder-side declaration stands for while the callback is compared
/// with the binder.
#[derive(Clone, Copy)]
pub(super) enum Bound {
    /// An enclosing type parameter, bound at this call.
    Type(TypeReferenceHandle),
}

/// The callback must refine the published binder (generics.md). This checks
/// the parts that need no proof: the same static parameter, the same
/// parameter and result types once the call's arguments are substituted, no
/// precondition the binder lacks, and no effect the binder rules out. A
/// binder contract that only a refinement proof could discharge is unserved.
pub(super) fn satisfies_binder(
    program: &TypedTrees,
    binder: &StateSignature,
    machine: &Machine,
    binder_description: &str,
    bound: &[(SymbolHandle, Bound)],
    applications: Option<&[TypeReferenceHandle]>,
) -> Served<()> {
    // Reflection asks for a complete judgment here. Ordinary specialization
    // compares invocation ceilings in the closed callback conformance.
    if !binder.invokes.is_empty() || binder.contract_axes.reaches.is_closed() {
        return Err(unserved(
            "a callback binder needs a refinement proof for its full interface",
        ));
    }
    let substitutions = binder_shape(
        program,
        binder,
        machine,
        binder_description,
        bound,
        applications,
    )?;
    let callback = program.symbols.name(machine.symbol);
    let refuse = |reason: &str| {
        Stop::Rejected(format!(
            "`{callback}` does not satisfy the callback binder of {binder_description}: {reason}"
        ))
    };
    let required_parameters = program.state_signature_type_parameters(binder);
    let entry = program
        .machine_states(machine)
        .first()
        .ok_or(unserved("the callback has no entry"))?;
    let binder_contracts = program.state_signature_contracts(binder);
    if binder_contracts
        .iter()
        .any(|contract| !matches!(contract.kind, SignatureContractKind::Crashes { .. }))
    {
        return Err(unserved(
            "a callback binder with its own contract needs a refinement proof",
        ));
    }
    let machine_contracts = program.machine_contracts(machine);
    let entry_contracts = program.state_contracts(entry);
    if machine_contracts
        .iter()
        .chain(entry_contracts.iter())
        .any(|contract| {
            contract.kind == SignatureContractKind::Requires
                && (!admits_types_only(program, contract)
                    || required_parameters.is_empty()
                        && !program
                            .proof_facts
                            .span_or_empty(contract.facts)
                            .iter()
                            .all(|fact| {
                                let crate::source_state::domain::ProofFact::Expression(expression) =
                                    fact
                                else {
                                    return false;
                                };
                                program.applied_static_type_predicate_value(
                                    *expression,
                                    &substitutions,
                                ) == Some(true)
                            }))
        })
    {
        return Err(refuse(
            "it declares a precondition on its inputs that the binder does not publish, so a caller of the binder could not establish it",
        ));
    }
    // Only authored routes are known here. A private callback's inferred
    // routes exist after lowering, so Terminal Psi closure compares them with
    // the binder's `crashes none` (`ClosedReachMachineBinding`).
    if binder.contract_axes.declares_no_crash_route()
        && machine_contracts
            .iter()
            .chain(entry_contracts.iter())
            .any(|contract| contract.is_crashes())
    {
        return Err(refuse(
            "it may crash, and the binder declares `crashes none`",
        ));
    }
    if binder.contract_axes.has_crash_routes() {
        return Err(unserved(
            "a callback binder with explicit crash routes needs a refinement proof",
        ));
    }
    if (machine.suspends && !binder.suspends) || (machine.blocks && !binder.blocks) {
        return Err(refuse("it may suspend or block, and the binder does not"));
    }
    match (
        &binder.termination_guarantee,
        machine.termination_plan.interface.published(),
    ) {
        (source_declarations::TerminationGuarantee::NoGuarantee, _) => {}
        (
            source_declarations::TerminationGuarantee::Terminates { premises },
            Some(source_declarations::TerminationGuarantee::Terminates {
                premises: callback_premises,
            }),
        ) if premises.is_empty() && callback_premises.is_empty() => {}
        (
            source_declarations::TerminationGuarantee::Terminates { premises },
            None | Some(source_declarations::TerminationGuarantee::NoGuarantee),
        ) if premises.is_empty() => {
            return Err(refuse(
                "it may not terminate, and the binder promises termination",
            ));
        }
        _ => {
            return Err(unserved(
                "a callback binder with a termination promise needs a refinement proof",
            ));
        }
    }
    Ok(())
}

/// Check callable types before copying a closed application. Its complete
/// behavioral contract is retained separately for checked refinement.
pub(super) fn binder_shape(
    program: &TypedTrees,
    binder: &StateSignature,
    machine: &Machine,
    binder_description: &str,
    bound: &[(SymbolHandle, Bound)],
    applications: Option<&[TypeReferenceHandle]>,
) -> Served<Vec<(SymbolHandle, TypeReferenceHandle)>> {
    let callback = program.symbols.name(machine.symbol);
    let refuse = |reason: &str| {
        Stop::Rejected(format!(
            "`{callback}` does not satisfy the callback binder of {binder_description}: {reason}"
        ))
    };
    let required_parameters = program.state_signature_type_parameters(binder);
    if !binder.conformance_bounds.is_empty()
        || !binder.native_callback_parameters.is_empty()
        || required_parameters.iter().any(|parameter| {
            !matches!(
                parameter.kind,
                TypeParameterKind::Type
                    | TypeParameterKind::Const { .. }
                    | TypeParameterKind::Value { .. }
            )
        })
    {
        return Err(unserved(
            "a callback binder needs a refinement proof for its full interface",
        ));
    }
    if !machine.conformance_bounds.is_empty() {
        return Err(refuse("its static parameters do not match the binder's"));
    }
    let supplied_parameters = program.machine_callable_parameters(machine);
    if supplied_parameters.len() != required_parameters.len() {
        return Err(refuse("its static parameters do not match the binder's"));
    }
    let entry = program
        .machine_states(machine)
        .first()
        .ok_or(unserved("the callback has no entry"))?;
    let required = program.state_signature_parameters(binder);
    let supplied = program.state_parameters(entry);
    if required.len() != supplied.len() {
        return Err(refuse(&format!(
            "the binder takes {} parameters and the callback takes {}",
            required.len(),
            supplied.len()
        )));
    }
    let substitutions = bound
        .iter()
        .map(|&(parameter, Bound::Type(actual))| (parameter, actual))
        .collect::<Vec<_>>();
    let corresponding_parameters = required_parameters
        .iter()
        .zip(&supplied_parameters)
        .map(|(required_parameter, supplied_parameter)| {
            (required_parameter.symbol, supplied_parameter.symbol)
        })
        .collect::<Vec<_>>();
    let mut carrier_binders: Option<(Vec<(SymbolHandle, String)>, Vec<(SymbolHandle, String)>)> =
        None;
    for (supplied, required) in supplied_parameters.iter().zip(required_parameters) {
        let matched = match (&supplied.kind, &required.kind) {
            (TypeParameterKind::Type, TypeParameterKind::Type) => properties_match(
                program,
                required,
                supplied,
                applications.filter(|_| required_parameters.len() == 1),
            ),
            (
                TypeParameterKind::Const {
                    type_reference: supplied_carrier,
                },
                TypeParameterKind::Const {
                    type_reference: required_carrier,
                },
            )
            | (
                TypeParameterKind::Value {
                    type_reference: supplied_carrier,
                },
                TypeParameterKind::Value {
                    type_reference: required_carrier,
                },
            ) => {
                if supplied.bounds != required.bounds {
                    false
                } else {
                    if !program.contains_type_reference(*required_carrier)
                        || !program.contains_type_reference(*supplied_carrier)
                    {
                        return Err(unserved(
                            "a callback binder's static parameter type could not be compared",
                        ));
                    }
                    let (required_binders, supplied_binders) =
                        carrier_binders.get_or_insert_with(|| {
                            let mut required_names =
                                Vec::with_capacity(corresponding_parameters.len());
                            let mut supplied_names =
                                Vec::with_capacity(corresponding_parameters.len());
                            for (position, &(binder_symbol, callback_symbol)) in
                                corresponding_parameters.iter().enumerate()
                            {
                                let label = format!("$T{position}");
                                required_names.push((binder_symbol, label.clone()));
                                supplied_names.push((callback_symbol, label));
                            }
                            (required_names, supplied_names)
                        });
                    let required_identity = program.type_identity(
                        crate::source_state::type_identity::TypeIdentityRequest {
                            binders: required_binders,
                            substitutions: &substitutions,
                            ..crate::source_state::type_identity::TypeIdentityRequest::ordinary(
                                *required_carrier,
                            )
                        },
                    );
                    let supplied_identity = program.type_identity(
                        crate::source_state::type_identity::TypeIdentityRequest {
                            binders: supplied_binders,
                            ..crate::source_state::type_identity::TypeIdentityRequest::ordinary(
                                *supplied_carrier,
                            )
                        },
                    );
                    if !required_identity.is_valid() || !supplied_identity.is_valid() {
                        return Err(unserved(
                            "a callback binder's static parameter type could not be compared",
                        ));
                    }
                    required_identity == supplied_identity
                }
            }
            _ => false,
        };
        if !matched {
            return Err(refuse("its static parameters do not match the binder's"));
        }
    }
    let mismatches = program
        .compare_callback_signature_types(
            binder,
            machine,
            &substitutions,
            &corresponding_parameters,
        )
        .map_err(unserved)?;
    if let Some(mismatch) = mismatches.first() {
        return Err(refuse(&match *mismatch {
            CallableShapeMismatch::ParameterType { position } => format!(
                "parameter {} `{}` does not have the type of the binder's `{}`",
                position + 1,
                supplied[position].name.as_str(),
                required[position].name.as_str(),
            ),
            CallableShapeMismatch::ParameterMode { position } => format!(
                "parameter {} `{}` does not have the passing mode of the binder's `{}`",
                position + 1,
                supplied[position].name.as_str(),
                required[position].name.as_str(),
            ),
            CallableShapeMismatch::ReturnType => "its result type is not the binder's".to_owned(),
            CallableShapeMismatch::ParameterArity { .. }
            | CallableShapeMismatch::GenericArity { .. } => {
                "its parameter count is not the binder's".to_owned()
            }
        }));
    }
    Ok(substitutions)
}

/// An ordinary callback must admit the binder's whole type family. A finite
/// per-member expansion instead knows every application: extra multiplicity
/// bounds must hold for every included field. This does not weaken any runtime
/// precondition or permit a qualification change.
fn properties_match(
    program: &TypedTrees,
    required: &TypeParameter,
    supplied: &TypeParameter,
    applications: Option<&[TypeReferenceHandle]>,
) -> bool {
    if !type_parameter_demands_stronger_properties(required, supplied) {
        return true;
    }
    applications.is_some_and(|types| {
        types.iter().all(|reference| {
            program
                .type_reference_table
                .contains_type_reference(*reference)
                && program.stored_value_multiplicity(*reference) == supplied.bounds.multiplicity
        })
    })
}

/// Whether a `requires` clause only restricts which types the callback
/// admits, such as `Kind == u32 || Kind == i32`. It names no runtime value,
/// so a caller of the binder has nothing to establish: it is a fact about
/// each field's application, and the specialization of every generated call
/// rejects an application outside what the callback admits (reflection.md:
/// "An unsupported included field rejects with its path and failed
/// obligation").
fn admits_types_only(
    program: &TypedTrees,
    contract: &crate::source_state::signature::SignatureContract,
) -> bool {
    use crate::source_state::domain::ProofFact;
    let facts = program.proof_facts.span_or_empty(contract.facts);
    !facts.is_empty()
        && facts.iter().all(|fact| {
            let ProofFact::Expression(root) = fact else {
                return false;
            };
            let mut types_only = root.is_valid();
            program.subtree_for_each(
                *root,
                crate::source_state::SubtreeEdges::default(),
                |_, node| {
                    if !types_only {
                        return;
                    }
                    types_only = matches!(
                        node,
                        ExpressionNode::TypeExpression(_)
                            | ExpressionNode::Boolean(_)
                            | ExpressionNode::Binary(_)
                            | ExpressionNode::Unary(_)
                    );
                },
            );
            types_only
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::types::TypeReferenceNode;

    #[test]
    fn callback_binder_matches_named_outer_lifetimes_and_nested_type_arguments() {
        use crate::source_state::name::Identifier;
        use crate::source_state::signature::StateParameter;
        use crate::source_state::state::State;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let owner = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("owner"));
        let callback = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("callback"));
        let parameter = symbols.insert_root(SymbolKind::TypeParameter, SymbolNameRef::Static("T"));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let mut outer = Machine {
            symbol: owner,
            name: Identifier::from("owner"),
            lifetime_parameters: vec![Identifier::from("input")],
            ..Default::default()
        };
        program.push_machine_state(
            &mut outer,
            State {
                symbol: owner,
                return_type: unit,
                ..Default::default()
            },
        );
        program.push_machine(outer);
        let named = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: unit,
                access: language_core::ReferenceAccess::Shared,
                lifetime: Some(Identifier::from("input")),
            });
        let elided = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: unit,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
        let generic = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: parameter,
                name: Identifier::from("T"),
            });
        let required_result = program
            .type_reference_table
            .insert(TypeReferenceNode::Slice {
                element_type: generic,
            });
        let actual_result = program
            .type_reference_table
            .insert(TypeReferenceNode::Slice { element_type: unit });
        let binder = StateSignature {
            symbol: owner,
            parameters: program.state_parameters.insert_many([StateParameter {
                type_reference: named,
                ..Default::default()
            }]),
            return_type: required_result,
            ..Default::default()
        };
        let parameters = program.state_parameters.insert_many([StateParameter {
            type_reference: elided,
            ..Default::default()
        }]);
        let mut machine = Machine {
            symbol: callback,
            name: Identifier::from("callback"),
            ..Default::default()
        };
        program.push_machine_state(
            &mut machine,
            State {
                symbol: callback,
                parameters,
                return_type: actual_result,
                ..Default::default()
            },
        );
        program.push_machine(machine.clone());
        assert!(
            satisfies_binder(
                &program,
                &binder,
                &machine,
                "test",
                &[(parameter, Bound::Type(unit))],
                None
            )
            .is_ok()
        );
        let mut wrong = machine.clone();
        let wrong_parameters = program.state_parameters.insert_many([StateParameter {
            type_reference: elided,
            is_mutable: true,
            ..Default::default()
        }]);
        wrong.states = Default::default();
        program.push_machine_state(
            &mut wrong,
            State {
                symbol: callback,
                parameters: wrong_parameters,
                return_type: actual_result,
                ..Default::default()
            },
        );
        assert!(
            matches!(satisfies_binder(&program, &binder, &wrong, "test", &[(parameter, Bound::Type(unit))], None), Err(Stop::Rejected(message)) if message.contains("passing mode"))
        );
    }

    #[test]
    fn finite_callback_copy_bounds_keep_exclusive_references_affine() {
        let mut program = TypedTrees::default();
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let mut reference = |access| {
            program
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee: unit,
                    access,
                    lifetime: None,
                })
        };
        let shared = reference(language_core::ReferenceAccess::Shared);
        let exclusive = reference(language_core::ReferenceAccess::Mutable);
        let required = TypeParameter::default();
        let supplied = TypeParameter {
            bounds: crate::source_state::data::DataProperties {
                multiplicity: language_core::Multiplicity::Unrestricted,
            },
            ..Default::default()
        };
        assert!(!properties_match(&program, &required, &supplied, None));
        assert!(properties_match(
            &program,
            &required,
            &supplied,
            Some(&[shared])
        ));
        assert!(!properties_match(
            &program,
            &required,
            &supplied,
            Some(&[shared, exclusive])
        ));
        assert!(properties_match(&program, &required, &supplied, Some(&[])));
    }

    #[test]
    fn callback_binder_compares_const_carriers_and_rejects_effect_widening() {
        use crate::source_state::name::Identifier;
        use crate::source_state::state::State;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let owner = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("owner"));
        let callback = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("callback"));
        let req_type = symbols.insert_root(SymbolKind::TypeParameter, SymbolNameRef::Static("T"));
        let sup_type = symbols.insert_root(SymbolKind::TypeParameter, SymbolNameRef::Static("U"));
        let req_const = symbols.insert_root(SymbolKind::TypeParameter, SymbolNameRef::Static("N"));
        let sup_const = symbols.insert_root(SymbolKind::TypeParameter, SymbolNameRef::Static("M"));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let req_carrier = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: req_type,
                name: Identifier::from("T"),
            });
        let sup_carrier = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: sup_type,
                name: Identifier::from("U"),
            });
        let binder = StateSignature {
            symbol: owner,
            type_parameters: program.data_type_parameters.insert_many([
                TypeParameter {
                    symbol: req_type,
                    name: Identifier::from("T"),
                    kind: TypeParameterKind::Type,
                    ..Default::default()
                },
                TypeParameter {
                    symbol: req_const,
                    name: Identifier::from("N"),
                    kind: TypeParameterKind::Const {
                        type_reference: req_carrier,
                    },
                    ..Default::default()
                },
            ]),
            return_type: unit,
            ..Default::default()
        };
        let mut matching = Machine {
            symbol: callback,
            name: Identifier::from("callback"),
            type_parameters: program.data_type_parameters.insert_many([
                TypeParameter {
                    symbol: sup_type,
                    name: Identifier::from("U"),
                    kind: TypeParameterKind::Type,
                    ..Default::default()
                },
                TypeParameter {
                    symbol: sup_const,
                    name: Identifier::from("M"),
                    kind: TypeParameterKind::Const {
                        type_reference: sup_carrier,
                    },
                    ..Default::default()
                },
            ]),
            ..Default::default()
        };
        program.push_machine_state(
            &mut matching,
            State {
                symbol: callback,
                return_type: unit,
                ..Default::default()
            },
        );
        program.push_machine(matching.clone());
        assert!(satisfies_binder(&program, &binder, &matching, "test", &[], None).is_ok());

        // Suspending callback fails against a non-suspending binder.
        let mut suspending = matching.clone();
        suspending.suspends = true;
        assert!(matches!(
            satisfies_binder(&program, &binder, &suspending, "test", &[], None),
            Err(Stop::Rejected(message)) if message.contains("suspend or block")
        ));

        // Mismatched const carrier fails static parameter comparison.
        let mut mismatched_carrier = matching;
        mismatched_carrier.type_parameters = program.data_type_parameters.insert_many([
            TypeParameter {
                symbol: sup_type,
                name: Identifier::from("U"),
                kind: TypeParameterKind::Type,
                ..Default::default()
            },
            TypeParameter {
                symbol: sup_const,
                name: Identifier::from("M"),
                kind: TypeParameterKind::Const {
                    type_reference: unit,
                },
                ..Default::default()
            },
        ]);
        assert!(matches!(
            satisfies_binder(&program, &binder, &mismatched_carrier, "test", &[], None),
            Err(Stop::Rejected(message)) if message.contains("static parameters")
        ));
    }
}
