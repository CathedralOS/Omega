use crate::source_state::TypedTrees;
use crate::source_state::types::PrimitiveType;
use symbols::SymbolHandle;

pub fn boundary_requirement_completion(
    program: &TypedTrees,
    requirement: SymbolHandle,
) -> semantic_vocabulary::BoundaryCompletion {
    if let Some(family) = program
        .target_machine_families
        .iter()
        .find(|family| family.canonical == requirement)
    {
        let mut members = family.members.iter();
        if let Some(first) = members.next() {
            let completion = machine_completion(program, first.machine);
            if members.all(|member| machine_completion(program, member.machine) == completion) {
                return completion;
            }
        }
        return semantic_vocabulary::BoundaryCompletion::NormalReturn;
    }
    machine_completion(program, requirement)
}

fn machine_completion(
    program: &TypedTrees,
    requirement: SymbolHandle,
) -> semantic_vocabulary::BoundaryCompletion {
    if let Some(machine) = program.machine_by_symbol(requirement)
        && !machine.body_is_present
    {
        let mut external = program
            .machine_trait_conformances(machine)
            .iter()
            .filter_map(|edge| {
                let declaration = crate::source_state::machine::resolve_satisfied_declaration(
                    program, machine, edge,
                )?;
                let completion = declared_completion(program, declaration.symbol());
                matches!(
                    completion,
                    semantic_vocabulary::BoundaryCompletion::External(_)
                )
                .then_some(completion)
            });
        if let Some(completion) = external.next()
            && external.all(|other| other == completion)
        {
            return completion;
        }
    }
    declared_completion(program, requirement)
}

fn declared_completion(
    program: &TypedTrees,
    requirement: SymbolHandle,
) -> semantic_vocabulary::BoundaryCompletion {
    use semantic_vocabulary::{BoundaryCompletion, ExternalCompletionKind};
    let external = program.symbols.symbols().nodes().is_valid(requirement)
        && program
            .trait_machine_signature(requirement)
            .is_some_and(|(owner, _)| {
                program.symbols.symbols().nodes().is_valid(owner.symbol)
                    && exact_process_exit_requirement(program, owner, requirement)
            });
    if external {
        BoundaryCompletion::External(ExternalCompletionKind::ProcessExit)
    } else {
        BoundaryCompletion::NormalReturn
    }
}

fn exact_process_exit_requirement(
    program: &TypedTrees,
    definition: &crate::source_state::trait_definition::TraitDefinition,
    requirement: SymbolHandle,
) -> bool {
    use language_core::sealed_intrinsics::{HostedOperation, SealedIntrinsic};
    if !requirement.is_valid()
        || !definition.is_boundary
        || !definition.is_public
        || !definition.lifetime_parameters.is_empty()
        || !program.trait_type_parameters(definition).is_empty()
        || program
            .symbols
            .sealed_member_intrinsic(definition.symbol, "exit_process")
            != Some(SealedIntrinsic::HostedRequirement(
                HostedOperation::ProcessExit,
            ))
    {
        return false;
    }
    let signatures = program.trait_machine_signatures(definition);
    if signatures.len() != 1 {
        return false;
    }
    signatures.iter().any(|signature| {
        signature.symbol == requirement
            && signature.name.as_str() == "exit_process"
            && signature.lifetime_parameters.is_empty()
            && program
                .state_signature_type_parameters(signature)
                .is_empty()
            && signature.native_callback_parameters.is_empty()
            && !signature.suspends
            && !signature.blocks
            && signature.declares_no_crash_route
            && matches!(&signature.termination_guarantee,
                source_declarations::TerminationGuarantee::Terminates { premises }
                if premises.is_empty())
            && exact_process_exit_signature(
                program,
                program.state_signature_parameters(signature),
                signature.return_type,
            )
    })
}

/// The canonical requirement names the exact bundled ordinary result
/// declaration. This recognizes its signature, not an emptiness proof or
/// a grant of process-exit authority. The lowered checker owns those
/// independent judgments.
fn exact_process_exit_signature(
    program: &TypedTrees,
    parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
    return_type: crate::source_state::types::TypeReferenceHandle,
) -> bool {
    exact_process_exit_inputs(program, parameters)
        && program
            .type_reference_table
            .contains_type_reference(return_type)
        && program
            .type_reference_table
            .unconstrained_named_symbol(return_type)
            .is_some_and(|symbol| {
                // `type_symbol` also peels references and arrays. A pointer to
                // Never, or an empty array of it, is not this nominal result.
                program.data_definition_by_symbol(symbol).is_some()
                    && program.core_vocabulary(symbol)
                        == Some(language_core::core_vocabulary::CoreVocabulary::Never)
            })
}

fn exact_process_exit_inputs(
    program: &TypedTrees,
    parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
) -> bool {
    let Some([parameter]) = parameters.as_array() else {
        return false;
    };
    !parameter.relevance.is_erased()
        && !parameter.is_const
        && !parameter.is_mutable
        && program.primitive_type_reference(parameter.type_reference)
            == Some(PrimitiveType::Integer(
                numerics::integer_carrier::FixedInteger::signed(32),
            ))
}

#[cfg(test)]
mod process_exit_signature_tests {
    use super::*;
    use crate::source_inputs::SourceMap;
    use crate::source_state::data::DataDefinition;
    use crate::source_state::signature::StateParameter;
    use crate::source_state::types::TypeReferenceNode;
    use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle};
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use source_admission::SourceOrigin;
    use source_text::{SourceSpan, Span};
    use std::{path::PathBuf, sync::Arc};
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

    const NEVER_SOURCE: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source/library/core/never.omg"
    ));

    fn fixture(
        origin: SourceOrigin,
        text: &str,
    ) -> (TypedTrees, StateParameter, TypeReferenceHandle) {
        let mut sources = SourceMap::default();
        let source = sources
            .add_with_metadata(
                PathBuf::from("core/never.omg"),
                text.into(),
                PathBuf::from("core"),
                None,
                origin,
            )
            .source_id;
        let start = text.find("Never").unwrap();
        let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([(
                SymbolKind::Data,
                SymbolNameRef::Source(SourceSpan::new(
                    source,
                    Span::new(start, start + "Never".len()),
                )),
            )]),
        );
        let never = children.handles().nth(symbols::BUILTIN_TYPE_COUNT).unwrap();
        let integer = children
            .handles()
            .nth(
                BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::signed(32))
                    .ordinal(),
            )
            .unwrap();
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        typed.push_data_definition(DataDefinition {
            symbol: never,
            name: "Never".into(),
            ..Default::default()
        });
        let argument = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: integer,
            name: "i32".into(),
        });
        let result = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: never,
            name: "Never".into(),
        });
        (
            typed,
            StateParameter {
                type_reference: argument,
                ..Default::default()
            },
            result,
        )
    }

    const PROCESS_EXIT_SOURCE: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../source/library/core/process_exit.omg"
    ));

    fn completion_fixture(
        origin: SourceOrigin,
        exit_source: &str,
    ) -> (TypedTrees, SymbolHandle, SymbolHandle) {
        let mut sources = SourceMap::default();
        let never_source = sources
            .add_with_metadata(
                PathBuf::from("core/never.omg"),
                NEVER_SOURCE.into(),
                PathBuf::from("core"),
                None,
                SourceOrigin::Toolchain,
            )
            .source_id;
        let source = sources
            .add_with_metadata(
                PathBuf::from("core/process_exit.omg"),
                exit_source.into(),
                PathBuf::from("core"),
                None,
                origin,
            )
            .source_id;
        let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let never_at = NEVER_SOURCE.find("Never").unwrap();
        let owner_at = exit_source.find("ProcessExit").unwrap();
        let roots = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (
                    SymbolKind::Data,
                    SymbolNameRef::Source(SourceSpan::new(
                        never_source,
                        Span::new(never_at, never_at + "Never".len()),
                    )),
                ),
                (
                    SymbolKind::Trait,
                    SymbolNameRef::Source(SourceSpan::new(
                        source,
                        Span::new(owner_at, owner_at + "ProcessExit".len()),
                    )),
                ),
                (SymbolKind::Trait, SymbolNameRef::Static("Unrelated")),
            ]),
        );
        let builtin_count = u32::try_from(symbols::BUILTIN_TYPE_COUNT).unwrap();
        let never = roots.handle_at(builtin_count);
        let owner = roots.handle_at(builtin_count + 1);
        let unrelated = roots.handle_at(builtin_count + 2);
        let at = exit_source.find("exit_process").unwrap();
        let requirement = builder
            .insert_children(
                owner,
                [(
                    SymbolKind::State,
                    SymbolNameRef::Source(SourceSpan::new(
                        source,
                        Span::new(at, at + "exit_process".len()),
                    )),
                )],
            )
            .start();
        let other = builder
            .insert_children(
                unrelated,
                [(SymbolKind::State, SymbolNameRef::Static("exit_process"))],
            )
            .start();
        let arguments = [requirement, other].map(|requirement| {
            builder
                .insert_children(
                    requirement,
                    [(SymbolKind::Parameter, SymbolNameRef::Static("code"))],
                )
                .start()
        });
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        typed.push_data_definition(DataDefinition {
            symbol: never,
            name: "Never".into(),
            ..Default::default()
        });
        let integer = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(
                numerics::integer_carrier::FixedInteger::signed(32),
            ))
            .unwrap();
        let argument = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: integer,
            name: "i32".into(),
        });
        let result = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: never,
            name: "Never".into(),
        });
        // Put the unrelated public boundary first. Its equally named member
        // must not inherit the canonical requirement's completion.
        for (owner, requirement, parameter, name) in [
            (unrelated, other, arguments[1], "Unrelated"),
            (owner, requirement, arguments[0], "ProcessExit"),
        ] {
            let parameters = typed.state_parameters.insert_many([StateParameter {
                symbol: parameter,
                name: "code".into(),
                type_reference: argument,
                ..Default::default()
            }]);
            let machines = typed.trait_machine_signatures.insert_many([
                crate::source_state::signature::StateSignature {
                    symbol: requirement,
                    name: "exit_process".into(),
                    parameters,
                    return_type: result,
                    declares_no_crash_route: true,
                    termination_guarantee: source_declarations::TerminationGuarantee::Terminates {
                        premises: Vec::new(),
                    },
                    ..Default::default()
                },
            ]);
            typed.push_trait_definition(crate::source_state::trait_definition::TraitDefinition {
                symbol: owner,
                name: name.into(),
                machines,
                is_public: true,
                is_boundary: true,
                ..Default::default()
            });
        }
        (typed, requirement, other)
    }

    #[test]
    fn completion_uses_the_exact_requirement_owner_and_keeps_source_custody() {
        use semantic_vocabulary::{BoundaryCompletion, ExternalCompletionKind};
        let (typed, requirement, other) =
            completion_fixture(SourceOrigin::Toolchain, PROCESS_EXIT_SOURCE);
        assert_eq!(
            boundary_requirement_completion(&typed, requirement),
            BoundaryCompletion::External(ExternalCompletionKind::ProcessExit)
        );
        assert_eq!(
            boundary_requirement_completion(&typed, other),
            BoundaryCompletion::NormalReturn
        );
        assert_eq!(
            declared_completion(&typed, SymbolHandle::invalid()),
            BoundaryCompletion::NormalReturn
        );
        // A handle from this source cannot give another source owner an
        // external completion or cause a foreign-symbol lookup panic.
        assert_eq!(
            declared_completion(&TypedTrees::default(), requirement),
            BoundaryCompletion::NormalReturn
        );
        let edited = format!("{PROCESS_EXIT_SOURCE}\n// source bytes changed\n");
        for (origin, source) in [
            (SourceOrigin::User, PROCESS_EXIT_SOURCE),
            (SourceOrigin::Toolchain, edited.as_str()),
        ] {
            let (typed, requirement, other) = completion_fixture(origin, source);
            assert_eq!(
                boundary_requirement_completion(&typed, requirement),
                BoundaryCompletion::NormalReturn
            );
            assert_eq!(
                boundary_requirement_completion(&typed, other),
                BoundaryCompletion::NormalReturn
            );
        }
    }

    #[test]
    fn canonical_result_recognizes_bundled_identity_without_granting_legacy_shapes() {
        let (mut typed, parameter, never) = fixture(SourceOrigin::Toolchain, NEVER_SOURCE);
        assert!(exact_process_exit_signature(
            &typed,
            std::slice::from_ref(&parameter).into(),
            never
        ));
        let reference = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: never,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
        let array = typed
            .type_reference_table
            .insert(TypeReferenceNode::FixedArray {
                element_type: never,
                length: FixedArrayLength::Literal(0),
            });
        let unit = typed.type_reference_table.insert(TypeReferenceNode::Unit);
        for wrong in [
            reference,
            array,
            unit,
            parameter.type_reference,
            TypeReferenceHandle::invalid(),
        ] {
            assert!(!exact_process_exit_signature(
                &typed,
                std::slice::from_ref(&parameter).into(),
                wrong
            ));
        }
        let mut wrong_input = parameter;
        wrong_input.is_mutable = true;
        assert!(!exact_process_exit_signature(
            &typed,
            (&[wrong_input]).into(),
            never
        ));
    }

    #[test]
    fn a_same_named_user_or_edited_toolchain_type_is_not_the_canonical_result() {
        for (origin, text) in [
            (SourceOrigin::User, NEVER_SOURCE),
            (SourceOrigin::Toolchain, "public data Never {}"),
        ] {
            let (typed, parameter, result) = fixture(origin, text);
            assert!(!exact_process_exit_signature(
                &typed,
                (&[parameter]).into(),
                result
            ));
        }
    }
}
