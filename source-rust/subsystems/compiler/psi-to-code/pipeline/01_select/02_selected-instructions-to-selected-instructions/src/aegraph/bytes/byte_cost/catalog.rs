// Audit every hosted target's selected-form catalog, x86 alias partitions, opt-in zero materialization, and indexed memory modes against the real ISA encoders.

use super::*;
use selected_instructions::MachineSemanticKind;

#[path = "catalog/shifted.rs"]
mod shifted;

fn hosted_targets() -> [(&'static str, NativeTarget); 6] {
    [
        ("linux_x86_64", NativeTarget::linux_x64()),
        ("macos_x86_64", NativeTarget::macos_x64()),
        ("windows_x86_64", NativeTarget::windows_x64()),
        ("linux_arm64", NativeTarget::linux_arm64()),
        ("macos_arm64", NativeTarget::macos_arm64()),
        ("windows_arm64", NativeTarget::windows_arm64()),
    ]
}

#[test]
fn hosted_catalog() {
    let trace = std::env::var_os("OMEGA_DAG_CATALOG").is_some();
    for (name, target) in hosted_targets() {
        let environment = baseline_target_register_environment(target).unwrap();
        let prepared = prepared_machine_effect_catalog(target, environment.constraints()).unwrap();
        let catalog = prepared.catalog();
        let keys = environment.selected_keys().declaration_keys();
        assert_eq!(keys.len(), catalog.declarations.len());
        let mut missing = Vec::new();
        let mut alternative_count = 0;
        let mut memory_count = 0;
        let mut conditional_count = 0;
        let mut opt_in_count = 0;
        for semantic in MachineSemanticKind::ALL {
            if catalog.declaration_by_semantic(semantic).is_none() {
                missing.push(semantic);
            }
        }
        for ((semantic, constraint), declaration) in keys.iter().zip(&catalog.declarations) {
            assert_eq!(
                (*semantic, *constraint),
                (declaration.semantic, declaration.constraint)
            );
            assert!(!declaration.alternatives.is_empty());
            memory_count += usize::from(declaration.memory != MachineMemoryEffect::NoneV1);
            for alternative in declaration.alternatives.iter() {
                alternative_count += 1;
                conditional_count += usize::from(
                    alternative.applicability != MachineAlternativeApplicability::Always,
                );
                opt_in_count += usize::from(matches!(
                    alternative.applicability,
                    MachineAlternativeApplicability::OptimizationSelected { .. }
                ));
                if trace {
                    println!(
                        "form\t{name}\t{semantic:?}\t{constraint:?}\t{:?}\t{}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}\t{:?}",
                        alternative.key.family,
                        alternative.key.variant,
                        alternative.applicability,
                        alternative.size,
                        declaration.memory,
                        declaration.barrier,
                        declaration.trap,
                        alternative.encoded
                    );
                }
            }
        }
        println!(
            "catalog {name} vocabulary={} missing={} declarations={} memory={memory_count} alternatives={alternative_count} conditional={conditional_count} opt_in={opt_in_count}",
            MachineSemanticKind::ALL.len(),
            missing.len(),
            keys.len()
        );
        if trace {
            println!("missing {name} {missing:?}");
        }
        // Every conditional alternative has a concrete encoder probe below.
        // New predicates need a corresponding positive and negative witness.
        let expected = if target.architecture == Architecture::X86_64 {
            (17, 1)
        } else {
            (0, 0)
        };
        assert_eq!((conditional_count, opt_in_count), expected, "{name}");
    }
}

#[test]
fn x86_alias_partitions_and_opt_in_zero_have_exact_encoder_witnesses() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use selected_instructions::SelectedInstructionKind as Kind;
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let accepted_fact = facts
        .exact_facts
        .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([0; 32]));
    for (_, target) in hosted_targets()
        .into_iter()
        .filter(|(_, target)| target.architecture == Architecture::X86_64)
    {
        let environment = baseline_target_register_environment(target).unwrap();
        let physical = environment.physical();
        let prepared = prepared_machine_effect_catalog(target, environment.constraints()).unwrap();
        let catalog = prepared.catalog();
        let flags = physical.model().view_named("condition_flags").unwrap();
        let view = |name| physical.model().view_named(name).unwrap().id;
        for kind in [
            Kind::ExactSubtractI64 {
                obligation,
                accepted_fact,
            },
            Kind::ExactMultiplyI64 {
                obligation,
                accepted_fact,
            },
            Kind::WrappingSubtractI64,
            Kind::WrappingMultiplyI64,
        ] {
            let declaration = catalog
                .declaration_by_semantic(machine_semantic_kind(kind))
                .unwrap();
            for (registers, variant, subtract_bytes, multiply_bytes) in [
                (["rax", "rax", "rax"], 0, 2, 4),
                (["r8", "r8", "r8"], 0, 3, 4),
                (["rax", "rcx", "rax"], 1, 3, 4),
                (["rax", "rcx", "rcx"], 2, 6, 4),
                (["rax", "rax", "rdx"], 3, 6, 7),
                (["rax", "rcx", "rdx"], 3, 6, 7),
            ] {
                let views = registers.map(view);
                let key = baseline_key(declaration, physical, &views).unwrap();
                assert_eq!(key.variant, variant);
                let expected = if matches!(
                    kind,
                    Kind::ExactMultiplyI64 { .. } | Kind::WrappingMultiplyI64
                ) {
                    multiply_bytes
                } else {
                    subtract_bytes
                };
                for alternative in declaration.alternatives.iter() {
                    let encoding = isa_x86_64::encode_x86_64_selected_form(
                        physical,
                        kind,
                        alternative.key,
                        &views,
                    );
                    if alternative.key != key {
                        assert!(encoding.is_err());
                        continue;
                    }
                    let encoding = encoding.unwrap();
                    assert_eq!(encoding.bytes().len(), expected);
                    assert_eq!(encoding.footprint().encoded, alternative.encoded);
                    assert_eq!(alternative.encoded.implicit_unit_clobbers, flags.units);
                }
            }
            assert_eq!(baseline_key(declaration, physical, &[view("rax")]), None);
        }
        let zero = tests::selected(target, ENode::Const(0));
        let one = tests::selected(target, ENode::Const(1));
        let declaration = catalog
            .declaration_by_semantic(machine_semantic_kind(zero.kind))
            .unwrap();
        for (register, baseline_bytes, xor_bytes) in [("rax", 5, 2), ("r8", 6, 3)] {
            let views = [view(register)];
            let baseline = baseline_key(declaration, physical, &views).unwrap();
            for alternative in declaration.alternatives.iter() {
                let encoding = isa_x86_64::encode_x86_64_selected_form(
                    physical,
                    zero.kind,
                    alternative.key,
                    &views,
                )
                .unwrap();
                assert_eq!(encoding.footprint().encoded, alternative.encoded);
                if alternative.key == baseline {
                    assert_eq!(encoding.bytes().len(), baseline_bytes);
                    assert!(!encoding.footprint().writes_rflags);
                } else {
                    assert_eq!(
                        alternative.applicability,
                        MachineAlternativeApplicability::OptimizationSelected {
                            optimization:
                                optimization_core::Optimization::X86SelectXorZeroI64Materialization
                        }
                    );
                    assert_eq!(encoding.bytes().len(), xor_bytes);
                    assert!(encoding.footprint().writes_rflags);
                    assert_eq!(alternative.encoded.implicit_unit_clobbers, flags.units);
                    assert!(
                        isa_x86_64::encode_x86_64_selected_form(
                            physical,
                            one.kind,
                            alternative.key,
                            &views
                        )
                        .is_err()
                    );
                }
            }
        }
    }
}

#[test]
fn indexed_load_and_store_modes_match_target_width_scale_and_displacement_rules() {
    use selected_instructions::SelectedInstructionKind as Kind;
    for (name, target) in hosted_targets() {
        let environment = baseline_target_register_environment(target).unwrap();
        let physical = environment.physical();
        let prepared = prepared_machine_effect_catalog(target, environment.constraints()).unwrap();
        let x86 = target.architecture == Architecture::X86_64;
        let views = if x86 {
            ["rax", "rcx", "rdx"]
        } else {
            ["x0", "x1", "x2"]
        }
        .map(|register| physical.model().view_named(register).unwrap().id);
        for byte_size in [1, 2, 4, 8] {
            for scale in [1, 2, 3, 4, 8] {
                for byte_offset in [i32::MIN, -129, -128, 0, 127, 128, i32::MAX] {
                    for kind in [
                        Kind::LoadIndexed {
                            byte_size,
                            scale,
                            byte_offset,
                            signed: false,
                        },
                        Kind::LoadIndexed {
                            byte_size,
                            scale,
                            byte_offset,
                            signed: true,
                        },
                        Kind::StoreIndexed {
                            byte_size,
                            scale,
                            byte_offset,
                        },
                    ] {
                        let declaration = prepared
                            .catalog()
                            .declaration_by_semantic(machine_semantic_kind(kind))
                            .unwrap();
                        let key = baseline_key(declaration, physical, &views).unwrap();
                        let displacement = i64::from(byte_offset);
                        let valid = !matches!(
                            kind,
                            Kind::LoadIndexed {
                                byte_size: 8,
                                signed: true,
                                ..
                            }
                        ) && if x86 {
                            matches!(scale, 1 | 2 | 4 | 8)
                        } else {
                            byte_offset == 0 && (scale == 1 || scale == byte_size)
                        };
                        let encoded = if x86 {
                            isa_x86_64::encode_x86_64_selected_memory_form(
                                physical,
                                kind,
                                key,
                                &views,
                                displacement,
                            )
                            .map(|encoding| encoding.footprint().encoded.clone())
                            .ok()
                        } else {
                            isa_aarch64::encode_aarch64_selected_memory_form(
                                physical,
                                kind,
                                key,
                                &views,
                                displacement,
                            )
                            .map(|encoding| encoding.footprint().encoded.clone())
                            .ok()
                        };
                        assert_eq!(
                            encoded.as_ref(),
                            valid.then_some(&declaration.alternatives[0].encoded),
                            "{name} {kind:?}"
                        );
                    }
                }
            }
        }
    }
}
