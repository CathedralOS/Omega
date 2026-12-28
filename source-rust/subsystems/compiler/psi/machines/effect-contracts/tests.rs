// Support test suite verifying effect-contract semilattice laws, write-frame normalization/substitution, and template commitments.

#[test]
fn capability_flow_kind_names_are_stable() {
    use super::CapabilityFlowKind;

    let names = [
        CapabilityFlowKind::Uses,
        CapabilityFlowKind::Returns,
        CapabilityFlowKind::Acquires,
        CapabilityFlowKind::Stores,
        CapabilityFlowKind::Derives,
    ]
    .map(CapabilityFlowKind::as_str);

    assert_eq!(names, ["uses", "returns", "acquires", "stores", "derives"]);
}

#[test]
fn template_commitments_bind_the_base_and_all_callback_dependencies() {
    use super::{
        ContractDependency, PortableWriteEntry, PortableWriteFrameMapping,
        PortableWriteFrameTarget, template_contract_commitment,
    };

    let selected = ContractDependency::parameter(0, true);
    let absent: ContractDependency<bool, Vec<u32>> = false.into();
    let none_crashes = [absent.clone(), absent.clone()];
    let trap_crashes = [selected.clone(), absent.clone()];
    let empty_write_frame = Some(ContractDependency::default());
    let projected_write_frame = Some(ContractDependency {
        concrete: Vec::new(),
        parameters: vec![
            PortableWriteFrameMapping::Invoked { binder: 0 },
            PortableWriteFrameMapping::Formal {
                binder: 0,
                callee_formal: 0,
                target: PortableWriteFrameTarget::Exact(PortableWriteEntry::Structural {
                    authored_parameter: 0,
                    fields: Vec::new(),
                }),
            },
        ],
    });
    let commit = |base, count, suspension, blocking, crashes, termination, write_frame| {
        template_contract_commitment(
            base,
            count,
            suspension,
            blocking,
            crashes,
            termination,
            write_frame,
        )
    };
    let expected = commit(
        [7; 32],
        1,
        &selected,
        &absent,
        &none_crashes,
        &absent,
        &empty_write_frame,
    )
    .unwrap();
    assert_ne!(
        expected,
        commit(
            [6; 32],
            1,
            &selected,
            &absent,
            &none_crashes,
            &absent,
            &empty_write_frame
        )
        .unwrap()
    );
    assert_ne!(
        expected,
        commit(
            [7; 32],
            2,
            &selected,
            &absent,
            &none_crashes,
            &absent,
            &empty_write_frame
        )
        .unwrap()
    );
    assert_ne!(
        expected,
        commit(
            [7; 32],
            1,
            &absent,
            &selected,
            &none_crashes,
            &absent,
            &empty_write_frame
        )
        .unwrap()
    );
    assert_ne!(
        expected,
        commit(
            [7; 32],
            1,
            &selected,
            &absent,
            &trap_crashes,
            &absent,
            &empty_write_frame
        )
        .unwrap()
    );
    assert_ne!(
        expected,
        commit(
            [7; 32],
            1,
            &selected,
            &absent,
            &none_crashes,
            &selected,
            &empty_write_frame
        )
        .unwrap()
    );
    assert_ne!(
        expected,
        commit(
            [7; 32],
            1,
            &selected,
            &absent,
            &none_crashes,
            &absent,
            &None
        )
        .unwrap()
    );
    assert_ne!(
        expected,
        commit(
            [7; 32],
            1,
            &selected,
            &absent,
            &none_crashes,
            &absent,
            &projected_write_frame
        )
        .unwrap()
    );
    assert!(
        commit(
            [7; 32],
            0,
            &selected,
            &absent,
            &none_crashes,
            &absent,
            &empty_write_frame
        )
        .is_err()
    );
}

#[test]
fn write_frame_dependency_evaluates_composes_and_absorbs_ceiling() {
    use super::{
        ContractDependency, PortableWriteEntry, WriteFrameBinderMapping, WriteFrameDependency,
        WriteFrameTarget, commit_published_write_frame, evaluate_write_frame_dependency,
        join_write_frame_dependency, normalize_write_frame_dependency,
        substitute_write_frame_dependency,
    };

    let apply: WriteFrameDependency<u32> = Some(ContractDependency {
        concrete: vec![],
        parameters: vec![
            WriteFrameBinderMapping::Invoked { binder: 0 },
            WriteFrameBinderMapping::Formal {
                binder: 0,
                callee_formal: 0,
                target: WriteFrameTarget::Exact {
                    formal: 0,
                    fields: vec![],
                },
            },
        ],
    });
    let set_time = [(0u32, vec![10u32])];
    let whole_entry = [(0u32, vec![])];
    assert_eq!(
        evaluate_write_frame_dependency(&apply, |_| Ok::<_, ()>(Some(&set_time[..]))).unwrap(),
        Some(vec![(0, vec![10])])
    );
    assert_eq!(
        evaluate_write_frame_dependency(&apply, |_| Ok::<_, ()>(Some(&whole_entry[..]))).unwrap(),
        Some(vec![(0, vec![])])
    );
    assert_eq!(
        evaluate_write_frame_dependency(&apply, |_| Ok::<_, ()>(None)).unwrap(),
        None
    );

    // Forwarding through a subplace `entry.sub` prefixes `sub` onto callback writes.
    let forward_targets = [WriteFrameTarget::Exact {
        formal: 0,
        fields: vec![1u32],
    }];
    let forwarded = substitute_write_frame_dependency(
        &apply,
        |_| &forward_targets,
        |binder| Ok::<_, ()>(Ok(binder)),
        64,
    )
    .unwrap();
    assert_eq!(
        evaluate_write_frame_dependency(&forwarded, |_| Ok::<_, ()>(Some(&set_time[..]))).unwrap(),
        Some(vec![(0, vec![1, 10])])
    );

    // Whole target (indexed element) suppresses field suffixing.
    let indexed_targets = [WriteFrameTarget::Whole {
        formal: 0,
        fields: vec![2u32],
    }];
    let indexed = substitute_write_frame_dependency(
        &apply,
        |_| &indexed_targets,
        |binder| Ok::<_, ()>(Ok(binder)),
        64,
    )
    .unwrap();
    assert_eq!(
        evaluate_write_frame_dependency(&indexed, |_| Ok::<_, ()>(Some(&set_time[..]))).unwrap(),
        Some(vec![(0, vec![2])])
    );

    // Prefix minimization & ceiling absorption
    let mut mixed: WriteFrameDependency<u32> = Some(ContractDependency {
        concrete: vec![(0, vec![1, 2]), (0, vec![1]), (1, vec![3])],
        parameters: vec![],
    });
    normalize_write_frame_dependency(&mut mixed);
    assert_eq!(
        mixed.as_ref().unwrap().concrete,
        vec![(0, vec![1]), (1, vec![3])]
    );
    join_write_frame_dependency(&mut mixed, &None);
    assert_eq!(mixed, None);

    // Published write-frame commitment distinguishes empty, field, widened, and opaque.
    let empty = commit_published_write_frame([9; 32], Some(&[]));
    let opaque = commit_published_write_frame([9; 32], None);
    let one = commit_published_write_frame(
        [9; 32],
        Some(&[PortableWriteEntry::Structural {
            authored_parameter: 0,
            fields: vec![("Entry".into(), "at".into())],
        }]),
    );
    let two = commit_published_write_frame(
        [9; 32],
        Some(&[
            PortableWriteEntry::Structural {
                authored_parameter: 0,
                fields: vec![("Entry".into(), "at".into())],
            },
            PortableWriteEntry::Structural {
                authored_parameter: 0,
                fields: vec![("Entry".into(), "owner".into())],
            },
        ]),
    );
    assert_ne!(empty, opaque);
    assert_ne!(empty, one);
    assert_ne!(one, two);
}

#[test]
fn published_write_frame_mappings_require_order_and_exact_binder_bounds() {
    use super::{
        ContractDependency, WriteFrameBinderMapping, WriteFrameDependency, WriteFrameTarget,
        is_normalized_write_frame_dependency, validate_published_write_frame_dependency,
    };

    let invoked = |binder| WriteFrameBinderMapping::Invoked { binder };
    let formal = WriteFrameBinderMapping::Formal {
        binder: 0,
        callee_formal: 0,
        target: WriteFrameTarget::Opaque,
    };
    let unordered = Err("published write-frame dependency is not normalized");
    let outside = Err("published write-frame dependency is outside its exact machine telescope");
    let validate = |parameters, parameter_count| {
        let dependency: WriteFrameDependency<u32> = Some(ContractDependency {
            concrete: Vec::new(),
            parameters,
        });
        let result = validate_published_write_frame_dependency(&dependency, parameter_count);
        assert_eq!(
            is_normalized_write_frame_dependency(&dependency),
            result != unordered
        );
        result
    };

    assert_eq!(validate(vec![], 0), Ok(()));
    assert_eq!(validate(vec![invoked(0)], 1), Ok(()));
    assert_eq!(validate(vec![invoked(0), invoked(0)], 1), unordered);
    assert_eq!(validate(vec![invoked(1), invoked(0)], 2), unordered);
    assert_eq!(validate(vec![invoked(1), invoked(0)], 1), unordered);
    assert_eq!(validate(vec![invoked(1), formal.clone()], 2), Ok(()));
    assert_eq!(validate(vec![invoked(1), formal], 1), outside);
    assert_eq!(
        validate(vec![invoked(u32::MAX)], u32::MAX as usize),
        outside
    );
    assert_eq!(
        validate_published_write_frame_dependency::<u32>(&None, 0),
        Ok(())
    );
}

// A clone corresponds to copying a field into an owned result path.
#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
struct CountedField<'a>(u32, &'a std::cell::Cell<usize>);
impl Clone for CountedField<'_> {
    fn clone(&self) -> Self {
        self.1.set(self.1.get() + 1);
        Self(self.0, self.1)
    }
}

#[test]
fn evaluated_writes_skip_covered_suffixes_and_repeated_whole_targets() {
    use super::{
        ContractDependency, WriteFrameBinderMapping, WriteFrameTarget,
        evaluate_write_frame_dependency,
    };

    let copies = std::cell::Cell::new(0);
    let field = |value| CountedField(value, &copies);
    let selected: Vec<_> = (0..64).map(|index| (0, vec![field(index)])).collect();
    let dependency = Some(ContractDependency {
        concrete: vec![(0, vec![field(1)])],
        parameters: vec![
            WriteFrameBinderMapping::Formal {
                binder: 0,
                callee_formal: 0,
                target: WriteFrameTarget::Exact {
                    formal: 0,
                    fields: vec![field(1)],
                },
            },
            WriteFrameBinderMapping::Formal {
                binder: 0,
                callee_formal: 0,
                target: WriteFrameTarget::Whole {
                    formal: 2,
                    fields: vec![field(7)],
                },
            },
        ],
    });
    let result = evaluate_write_frame_dependency(&dependency, |_| Ok::<_, ()>(Some(&selected[..])))
        .unwrap()
        .unwrap();
    assert_eq!(result, [(0, vec![field(1)]), (2, vec![field(7)])]);
    assert_eq!(copies.get(), 2);
}

#[test]
fn substitution_copies_exact_suffixes_and_emits_whole_targets_once() {
    use super::{
        ContractDependency, WriteFrameBinderMapping, WriteFrameTarget,
        substitute_write_frame_dependency,
    };

    let copies = std::cell::Cell::new(0);
    let field = |value| CountedField(value, &copies);
    let mut selected = vec![(0, vec![field(99)])];
    selected.extend((0..64).map(|index| (3, vec![field(index)])));
    let dependency = Some(ContractDependency {
        concrete: Vec::new(),
        parameters: vec![WriteFrameBinderMapping::Formal {
            binder: 0,
            callee_formal: 3,
            target: WriteFrameTarget::Exact {
                formal: 1,
                fields: vec![field(7)],
            },
        }],
    });
    let callers = [
        WriteFrameTarget::Whole {
            formal: 0,
            fields: vec![field(1)],
        },
        WriteFrameTarget::Exact {
            formal: 2,
            fields: vec![field(4)],
        },
    ];
    let substitute = |count, max_depth| {
        substitute_write_frame_dependency(
            &dependency,
            |_| &callers,
            |_| Ok::<_, ()>(Err(Some(&selected[..count]))),
            max_depth,
        )
        .unwrap()
    };
    assert_eq!(substitute(1, 3), Some(ContractDependency::default()));
    assert_eq!(copies.get(), 0);
    let substituted = substitute(selected.len(), 3).unwrap();
    assert!(substituted.parameters.is_empty());
    assert_eq!(substituted.concrete.len(), 65);
    assert_eq!(substituted.concrete[0], (0, vec![field(1)]));
    for (index, write) in substituted.concrete[1..].iter().enumerate() {
        assert_eq!(*write, (2, vec![field(4), field(7), field(index as u32)]));
    }
    assert_eq!(copies.get(), 1 + 64 * 3);
    assert_eq!(substitute(selected.len(), 2), None);
}

#[test]
fn substituted_writes_check_composition_before_binding() {
    use super::{
        ContractDependency, WriteFrameBinderMapping, WriteFrameTarget,
        substitute_write_frame_dependency,
    };

    let dependency = Some(ContractDependency {
        concrete: Vec::new(),
        parameters: vec![WriteFrameBinderMapping::Formal {
            binder: 4,
            callee_formal: 0,
            target: WriteFrameTarget::Whole {
                formal: 0,
                fields: vec![7u32],
            },
        }],
    });
    let callers = [
        WriteFrameTarget::Whole {
            formal: 2,
            fields: vec![1],
        },
        WriteFrameTarget::Exact {
            formal: 1,
            fields: vec![2],
        },
    ];
    let substitute =
        |depth| substitute_write_frame_dependency(&dependency, |_| &callers, Err, depth);
    assert_eq!(substitute(1), Ok(None));
    assert_eq!(substitute(2), Err(4));
    let forwarded =
        substitute_write_frame_dependency(&dependency, |_| &callers, |_| Ok::<_, ()>(Ok(9)), 2)
            .unwrap()
            .unwrap();
    let whole = |formal, fields| WriteFrameBinderMapping::Formal {
        binder: 9,
        callee_formal: 0,
        target: WriteFrameTarget::Whole { formal, fields },
    };
    assert_eq!(
        forwarded.parameters,
        [whole(1, vec![2, 7]), whole(2, vec![1])]
    );
}

#[test]
fn evaluated_writes_replace_descendants_without_crossing_formals() {
    use super::{
        ContractDependency, WriteFrameBinderMapping, WriteFrameTarget,
        evaluate_write_frame_dependency,
    };

    let dependency = Some(ContractDependency {
        concrete: vec![(0, vec![1, 2]), (0, vec![1, 3]), (1, vec![1, 2])],
        parameters: vec![
            WriteFrameBinderMapping::Formal {
                binder: 0,
                callee_formal: 1,
                target: WriteFrameTarget::Exact {
                    formal: 0,
                    fields: vec![],
                },
            },
            WriteFrameBinderMapping::Formal {
                binder: 1,
                callee_formal: 2,
                target: WriteFrameTarget::Opaque,
            },
        ],
    });
    let selected = [(0, vec![9]), (1, vec![1])];
    let result =
        evaluate_write_frame_dependency(&dependency, |_| Ok::<_, ()>(Some(&selected[..]))).unwrap();
    assert_eq!(result, Some(vec![(0, vec![1]), (1, vec![1, 2])]));
    let error = evaluate_write_frame_dependency(&dependency, |binder| {
        if binder == 0 {
            Ok(Some(&selected[..]))
        } else {
            Err("unresolved callback")
        }
    });
    assert_eq!(error, Err("unresolved callback"));
}

#[test]
fn write_frame_joins_reuse_slots_for_prefixes_and_mappings() {
    use super::{
        ContractDependency, WriteFrameBinderMapping, WriteFrameTarget, join_write_frame_dependency,
    };

    let invoked = |binder| WriteFrameBinderMapping::Invoked { binder };
    let formal = WriteFrameBinderMapping::Formal {
        binder: 3,
        callee_formal: 0,
        target: WriteFrameTarget::Exact {
            formal: 0,
            fields: vec![9u32],
        },
    };
    let mut paths = Vec::with_capacity(3);
    paths.extend([(1, vec![5, 1]), (1, vec![5, 2]), (2, vec![7])]);
    let mut mappings = Vec::with_capacity(3);
    mappings.extend([invoked(1), formal.clone()]);
    let capacities = (paths.capacity(), mappings.capacity());
    let mut target = Some(ContractDependency {
        concrete: paths,
        parameters: mappings,
    });
    let source = Some(ContractDependency {
        // The new formal sorts before the prefix that frees its slot.
        concrete: vec![(0, vec![4]), (1, vec![5]), (2, vec![7, 3])],
        parameters: vec![invoked(0), invoked(1), formal.clone()],
    });
    join_write_frame_dependency(&mut target, &source);
    let joined = target.as_ref().unwrap();
    assert_eq!(joined.concrete, [(0, vec![4]), (1, vec![5]), (2, vec![7])]);
    assert_eq!(joined.parameters, [invoked(0), invoked(1), formal]);
    assert_eq!(
        (joined.concrete.capacity(), joined.parameters.capacity()),
        capacities
    );

    let unordered = Some(ContractDependency {
        concrete: vec![(1, vec![5, 1]), (2, vec![7]), (1, vec![])],
        parameters: vec![invoked(1), invoked(0), invoked(0)],
    });
    join_write_frame_dependency(&mut target, &unordered);
    let joined = target.as_ref().unwrap();
    assert_eq!(joined.concrete, [(0, vec![4]), (1, vec![]), (2, vec![7])]);
    assert_eq!(joined.parameters.len(), 3);
}

#[test]
fn write_frame_joins_and_evaluation_match_combined_normalization() {
    use super::{
        ContractDependency, WriteFrameBinderMapping, WriteFrameTarget,
        evaluate_write_frame_dependency, join_write_frame_dependency, normalize_write_frame_paths,
    };

    let rows = [
        (0, vec![]),
        (0, vec![1]),
        (0, vec![1, 2]),
        (0, vec![2]),
        (1, vec![1]),
        (1, vec![1, 2]),
    ];
    let term = |mask: usize| {
        let mut concrete = Vec::new();
        for (position, path) in rows.iter().enumerate() {
            if mask & (1 << position) != 0 {
                concrete.push(path.clone());
            }
        }
        Some(ContractDependency {
            concrete,
            parameters: Vec::new(),
        })
    };
    for left in 0..64 {
        for right in 0..64 {
            let mut target = term(left);
            let mut expected = term(left | right).unwrap().concrete;
            normalize_write_frame_paths(&mut expected);
            join_write_frame_dependency(&mut target, &term(right));
            assert_eq!(target.unwrap().concrete, expected);

            // Identity mappings must produce the same frame even if the
            // selected callback provides descendants before their prefix.
            let mut dependency = term(left).unwrap();
            dependency
                .parameters
                .extend([0, 1].map(|formal| WriteFrameBinderMapping::Formal {
                    binder: 0,
                    callee_formal: formal,
                    target: WriteFrameTarget::Exact {
                        formal,
                        fields: Vec::new(),
                    },
                }));
            let mut selected = term(right).unwrap().concrete;
            selected.reverse();
            let evaluated = evaluate_write_frame_dependency(&Some(dependency), |_| {
                Ok::<_, ()>(Some(&selected[..]))
            })
            .unwrap();
            assert_eq!(evaluated.unwrap(), expected);
        }
    }
}

#[test]
fn boolean_dependency_join_is_associative_commutative_idempotent_and_absorbing() {
    use super::ContractDependency;

    let third_parameter = ContractDependency::parameter(2u32, true);
    let first_parameter = ContractDependency::parameter(0u32, true);
    let second_parameter = ContractDependency::parameter(1u32, true);

    let mut ab_c = third_parameter.clone();
    ab_c.join(&first_parameter);
    ab_c.join(&second_parameter);

    let mut bc = first_parameter.clone();
    bc.join(&second_parameter);
    let mut a_bc = third_parameter.clone();
    a_bc.join(&bc);
    assert_eq!(ab_c, a_bc);
    assert_eq!(ab_c.parameters, vec![0, 1, 2]);
    assert!(ab_c.is_normalized());

    // Commutativity and idempotence
    let mut ba = first_parameter.clone();
    ba.join(&third_parameter);
    let mut ab = third_parameter.clone();
    ab.join(&first_parameter);
    assert_eq!(ab, ba);
    ab.join(&ab.clone());
    assert_eq!(ab, ba);

    // Absorption by concrete `true`
    ab.join(&true.into());
    assert_eq!(ab, true.into());
    assert!(ab.parameters.is_empty());
    assert!(ab.is_normalized());

    // Substitution through renamed/swapped binders
    let renamed: ContractDependency<bool, Vec<u32>> = ba
        .substitute(|parameter_index| {
            Ok::<_, ()>(ContractDependency::parameter(10 - parameter_index, true))
        })
        .unwrap();
    assert_eq!(renamed.parameters, vec![8, 10]);
    assert!(
        renamed
            .evaluate(|parameter_index| Ok::<_, ()>(parameter_index == 10))
            .unwrap()
    );
    assert!(!renamed.evaluate(|_| Ok::<_, ()>(false)).unwrap());
}

#[test]
fn dependency_joins_use_only_distinct_slots() {
    use super::ContractDependency;

    let mut left = ContractDependency {
        concrete: false,
        parameters: Vec::with_capacity(3),
    };
    left.parameters.extend([1u32, 3]);
    let capacity = left.parameters.capacity();
    left.join(&ContractDependency {
        concrete: false,
        parameters: vec![1, 2],
    });
    assert_eq!(left.parameters, [1, 2, 3]);
    assert_eq!(left.parameters.capacity(), capacity);

    let mut sets = ContractDependency {
        concrete: Vec::with_capacity(5),
        parameters: Vec::with_capacity(3),
    };
    sets.concrete.extend([1u32, 3, 5]);
    sets.parameters.extend([2u32, 0, 2]);
    let concrete_capacity = sets.concrete.capacity();
    let parameter_capacity = sets.parameters.capacity();
    sets.join(&ContractDependency {
        concrete: vec![0, 1, 4, 5],
        parameters: vec![2, 1, 1, 0],
    });
    assert_eq!(sets.concrete, [0, 1, 3, 4, 5]);
    assert_eq!(sets.parameters, [0, 1, 2]);
    assert_eq!(sets.concrete.capacity(), concrete_capacity);
    assert_eq!(sets.parameters.capacity(), parameter_capacity);
}

#[test]
fn dependency_join_matches_every_pair_of_small_sets() {
    use super::ContractDependency;

    let entries = |mask: u32| {
        (0..6)
            .filter(|bit| mask & (1 << bit) != 0)
            .collect::<Vec<_>>()
    };
    for left in 0..64 {
        for right in 0..64 {
            let mut dependency = ContractDependency {
                concrete: false,
                parameters: entries(left),
            };
            dependency.join(&ContractDependency {
                concrete: false,
                parameters: entries(right),
            });
            assert_eq!(dependency.parameters, entries(left | right));
        }
    }
}

#[test]
fn forwarded_reach_reuses_the_caller_rows() {
    use super::ContractDependency;

    let callee = ContractDependency {
        concrete: vec![1u32, 2],
        parameters: vec![0u32, 1, 2, 3],
    };
    let bindings = [(0, 4), (2, 0), (3, 4)];
    let selected = [2u32, 3, 3];
    let mut caller = ContractDependency {
        concrete: Vec::with_capacity(4),
        parameters: Vec::with_capacity(2),
    };
    caller.concrete.extend([0, 1]);
    caller.parameters.push(4);
    let concrete_storage = caller.concrete.as_ptr();
    let parameter_storage = caller.parameters.as_ptr();
    let mut reads = 0;
    for _ in 0..2 {
        caller
            .join_forwarded(&callee, &bindings, |binder| {
                assert_eq!(binder, 1);
                reads += 1;
                Ok::<_, ()>(&selected[..])
            })
            .unwrap();
    }
    assert_eq!(reads, 2);
    assert_eq!(caller.concrete, [0, 1, 2, 3]);
    assert_eq!(caller.parameters, [0, 4]);
    assert_eq!(caller.concrete.as_ptr(), concrete_storage);
    assert_eq!(caller.parameters.as_ptr(), parameter_storage);
    assert_eq!(caller.join_forwarded(&callee, &bindings, Err), Err(1));
}

#[test]
fn set_evaluation_keeps_only_distinct_entries() {
    use super::ContractDependency;

    let selected = [0u32, 1, 2, 3, 4, 5, 6, 7];
    let dependency = ContractDependency {
        concrete: selected.to_vec(),
        parameters: (0u32..64).collect::<Vec<_>>(),
    };
    let result = dependency.evaluate(|_| Ok::<_, ()>(&selected[..])).unwrap();
    assert_eq!(result, selected);
    assert_eq!(result.capacity(), dependency.concrete.capacity());
}

#[test]
fn set_evaluation_preserves_selection_order_and_errors() {
    use super::ContractDependency;

    let dependency = ContractDependency {
        concrete: vec![3u32, 1, 3],
        parameters: vec![2u32, 0, 2, 1],
    };
    let selections: [&[u32]; 3] = [&[3, 2, 2], &[], &[0, 3]];
    let mut visited = Vec::new();
    let result = dependency
        .evaluate(|binder| {
            visited.push(binder);
            Ok::<_, ()>(selections[binder as usize])
        })
        .unwrap();
    assert_eq!(result, [0, 1, 2, 3]);
    assert_eq!(visited, dependency.parameters);

    let missing = dependency.evaluate(|binder| {
        if binder == 1 {
            return Err(binder);
        }
        Ok(selections[binder as usize])
    });
    assert_eq!(missing, Err(1));
}

#[test]
fn set_dependency_join_and_substitution_normalize() {
    use super::ContractDependency;

    let mut left = ContractDependency {
        concrete: vec![3u32, 1],
        parameters: vec![2u32, 0, 2],
    };
    left.normalize();
    assert_eq!(left.concrete, vec![1, 3]);
    assert_eq!(left.parameters, vec![0, 2]);
    assert!(left.is_normalized());

    let substituted: ContractDependency<Vec<u32>, Vec<u32>> = left
        .substitute(|parameter_index| {
            Ok::<_, ()>(if parameter_index == 0 {
                ContractDependency {
                    concrete: vec![2],
                    parameters: vec![5],
                }
            } else {
                ContractDependency {
                    concrete: vec![1],
                    parameters: vec![],
                }
            })
        })
        .unwrap();
    assert_eq!(substituted.concrete, vec![1, 2, 3]);
    assert_eq!(substituted.parameters, vec![5]);
    assert_eq!(
        substituted
            .evaluate(|parameter_index| Ok::<_, ()>(if parameter_index == 5 {
                &[4u32][..]
            } else {
                &[]
            }))
            .unwrap(),
        vec![1, 2, 3, 4]
    );
}
