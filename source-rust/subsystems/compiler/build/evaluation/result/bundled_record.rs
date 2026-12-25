// Evaluated Build contributes to the handoff and review identities.
// No evaluated Build is restored from these bytes.
use super::{BuildSubjectValidation, ComputedBuildConfig, EvaluatedBuild};
use package_compilation::bundled_record::{
    write_commitment, write_compilation_inputs, write_evaluated_build_settings, write_option_with,
    write_retained_declaration, write_retained_provider_selection, write_slice_with,
};
use record_storage::{Record, RecordError, RecordWriter};
use source_declarations::declaration_selection::{
    ExecutedProductSelection, ProductEntryBinding, RootBindingSelection, TestEnginePolicy,
    TestFileExpectation, TestGroupConfiguration,
};

fn write_test_engine_policy(
    policy: TestEnginePolicy,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    let tag: u8 = match policy {
        TestEnginePolicy::IfAvailable => 0,
        TestEnginePolicy::Required => 1,
        TestEnginePolicy::Disabled => 2,
    };
    tag.write(output)
}

fn valid_test_group_tags(tags: &[Box<str>]) -> bool {
    tags.iter()
        .all(|tag| !tag.is_empty() && !tag.contains('\0'))
}

// A test invocation has the same identity whether equal buffers were
// allocated separately or share storage. Arc's record encoding tracks aliases.
fn write_contents(
    bytes: &std::sync::Arc<[u8]>,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        output.sequence(bytes.len())?;
        output.extend(bytes)
    })
}

fn write_test_group_config(
    config: &TestGroupConfiguration,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        if !valid_test_group_tags(&config.tags) {
            return Err(output.error("invalid test group tag"));
        }
        config.disabled.write(output)?;
        config.tags.write(output)?;
        write_slice_with(&config.providers, output, write_executed_product_selection)?;
        config.inputs.private_filesystem.write(output)?;
        write_option_with(config.inputs.stdin.as_ref(), output, write_contents)?;
        write_slice_with(&config.inputs.files, output, |(path, bytes), output| {
            output.record(|output| {
                path.write(output)?;
                write_contents(bytes, output)
            })
        })?;
        write_option_with(config.expected.stdout.as_ref(), output, write_contents)?;
        write_option_with(config.expected.stderr.as_ref(), output, write_contents)?;
        write_slice_with(&config.expected.files, output, |(path, exp), output| {
            output.record(|output| {
                path.write(output)?;
                match exp {
                    TestFileExpectation::Observe => 0u8.write(output),
                    TestFileExpectation::Missing => 1u8.write(output),
                    TestFileExpectation::Bytes(bytes) => {
                        2u8.write(output)?;
                        write_contents(bytes, output)
                    }
                }
            })
        })?;
        write_slice_with(&config.engines, output, |engine, output| {
            output.record(|output| {
                engine.target.write(output)?;
                write_test_engine_policy(engine.selection.psi, output)?;
                write_test_engine_policy(engine.selection.native, output)
            })
        })
    })
}

fn write_executed_product_selection(
    sel: &ExecutedProductSelection,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        write_option_with(sel.test_group.as_ref(), output, write_test_group_config)?;
        sel.static_environment.write(output)?;
        sel.target.write(output)?;
        sel.request.write(output)?;
        sel.selecting_machine.write(output)?;
        sel.composition.write(output)
    })
}

fn write_root_binding(
    binding: &ProductEntryBinding,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        binding.source_span.write(output)?;
        binding.slot.write(output)?;
        match &binding.implementation {
            RootBindingSelection::AuthoredPath(path) => {
                0u8.write(output)?;
                path.write(output)
            }
            RootBindingSelection::Described(desc) => {
                1u8.write(output)?;
                write_retained_declaration(&desc.declaration, output)?;
                desc.machine_name.write(output)?;
                desc.slot.write(output)
            }
        }
    })
}

fn write_computed_config(
    computed: &ComputedBuildConfig,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        computed.enabled_unsafe_atoms.write(output)?;
        computed.dependency_preparations.write(output)?;
        write_evaluated_build_settings(&computed.settings, output)?;
        computed.native_binding_evaluation.write(output)?;
        write_slice_with(&computed.root_binding_requests, output, write_root_binding)?;
        computed.declared_product_selections.write(output)?;
        write_slice_with(
            &computed.product_selection_requests,
            output,
            write_executed_product_selection,
        )?;
        computed.native_formations.write(output)?;
        write_slice_with(&computed.native_binding_requests, output, |req, output| {
            output.record(|output| {
                req.request.write(output)?;
                req.target.write(output)?;
                req.locator.write(output)?;
                req.selecting_machine.write(output)
            })
        })?;
        write_slice_with(&computed.native_export_requests, output, |req, output| {
            output.record(|output| {
                req.request.write(output)?;
                req.target.write(output)?;
                req.locator.write(output)?;
                req.selecting_machine.write(output)
            })
        })?;
        write_slice_with(
            &computed.behavior_exclusion_requests,
            output,
            |req, output| {
                output.record(|output| {
                    req.request.write(output)?;
                    req.code.write(output)?;
                    req.selecting_machine.write(output)
                })
            },
        )?;
        computed.project_declaration.write(output)?;
        computed.optimization_report_request.write(output)?;
        computed.evaluation_usage.write(output)?;
        computed.observation_summary.write(output)?;
        write_option_with(computed.executed_entry.as_ref(), output, |entry, output| {
            output.record(|output| {
                write_retained_declaration(&entry.declaration, output)?;
                entry.callable_identity.write(output)
            })
        })?;
        computed.generated_sources.write(output)
    })
}

pub fn write_evaluated_build(
    evaluated: &EvaluatedBuild,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        write_slice_with(&evaluated.preparations, output, |(path, config), output| {
            output.record(|output| {
                path.write(output)?;
                write_computed_config(config, output)
            })
        })?;
        write_computed_config(&evaluated.configuration, output)?;
        evaluated.restricted_build_requests.write(output)?;
        write_option_with(
            evaluated.base_source_consumption_commitment.as_ref(),
            output,
            |commitment, output| write_commitment(*commitment, output),
        )?;
        evaluated.constants.folded_under_providers.write(output)?;
        write_slice_with(&evaluated.constants.read, output, |read, output| {
            output.record(|output| {
                read.name.write(output)?;
                write_option_with(
                    read.declaration.as_ref(),
                    output,
                    write_retained_declaration,
                )?;
                read.value.write(output)
            })
        })?;
        let (overrides, defaults) =
            source_compiler::compile_product::interpreted_provider_selection_parts(
                &evaluated.interpreter_providers,
            );
        write_slice_with(overrides, output, write_retained_provider_selection)?;
        write_slice_with(defaults, output, write_retained_provider_selection)?;
        let validation_tag: u8 = match evaluated.subject_validation {
            BuildSubjectValidation::EntryOnly => 0,
            BuildSubjectValidation::NeedsOwnerCheck => 1,
            BuildSubjectValidation::Checked => 2,
        };
        validation_tag.write(output)?;
        write_slice_with(
            &evaluated.dependency_validation,
            output,
            |subject, output| {
                output.record(|output| {
                    subject.purpose.write(output)?;
                    write_compilation_inputs(&subject.inputs, output)?;
                    write_computed_config(&subject.configuration, output)
                })
            },
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::source_selections::ProductTarget;
    use source_declarations::declaration_selection::{
        TestEngineSelection, TestExpectations, TestInvocationInputs, TestTargetEngines,
    };
    use std::sync::Arc;

    #[test]
    fn test_group_identity_includes_files_tags_and_engine_policies() {
        let expected_files = vec![
            (
                b"exact.bin".to_vec(),
                TestFileExpectation::Bytes(Arc::from(b"payload".as_slice())),
            ),
            (b"gone.txt".to_vec(), TestFileExpectation::Missing),
            (b"obs.txt".to_vec(), TestFileExpectation::Observe),
        ];
        let original = TestGroupConfiguration {
            tags: vec!["unit".into(), "streams".into()],
            disabled: false,
            providers: Vec::new(),
            inputs: TestInvocationInputs {
                private_filesystem: true,
                stdin: Some(Arc::from(b"input".as_slice())),
                files: vec![(b"seed.txt".to_vec(), Arc::from(b"data".as_slice()))],
            },
            expected: TestExpectations {
                stdout: Some(Arc::from(b"ok\n".as_slice())),
                stderr: None,
                files: expected_files,
            },
            engines: vec![TestTargetEngines {
                target: ProductTarget::LinuxX86_64,
                selection: TestEngineSelection {
                    psi: TestEnginePolicy::Required,
                    native: TestEnginePolicy::Disabled,
                },
            }],
        };

        let limits = record_storage::RecordLimits::default();
        let encode = |config: &TestGroupConfiguration| {
            let mut writer = RecordWriter::new(limits);
            write_test_group_config(config, &mut writer).unwrap();
            writer.finish()
        };
        for disabled in [false, true] {
            for tagged in [false, true] {
                let mut config = original.clone();
                config.disabled = disabled;
                if !tagged {
                    config.tags.clear();
                }
                let bytes = encode(&config);
                assert_eq!(bytes[0], u8::from(disabled));
                let prefix: &[u8] = if tagged {
                    b"\x02\x04unit\x07streams"
                } else {
                    b"\x00"
                };
                assert!(bytes[1..].starts_with(prefix));
                // Shared with BuildEvaluationResultTests in the Omega compiler.
                let files = b"\x03\x09exact.bin\x02\x07payload\x08gone.txt\x01\x07obs.txt\x00";
                assert!(bytes.windows(files.len()).any(|field| field == files));

                config.engines[0].selection.native = TestEnginePolicy::Required;
                assert_ne!(bytes, encode(&config));
            }
        }

        let mut shared = original.clone();
        let content: Arc<[u8]> = Arc::from(b"same".as_slice());
        shared.inputs.stdin = Some(content.clone());
        shared.inputs.files[0].1 = content.clone();
        shared.expected.stdout = Some(content.clone());
        shared.expected.stderr = Some(content.clone());
        shared.expected.files[0].1 = TestFileExpectation::Bytes(content);
        let mut separate = shared.clone();
        separate.inputs.files[0].1 = Arc::from(b"same".as_slice());
        separate.expected.stdout = Some(Arc::from(b"same".as_slice()));
        separate.expected.stderr = Some(Arc::from(b"same".as_slice()));
        separate.expected.files[0].1 = TestFileExpectation::Bytes(Arc::from(b"same".as_slice()));
        assert_eq!(encode(&shared), encode(&separate));
        separate.expected.files[0].1 = TestFileExpectation::Bytes(Arc::from(b"diff".as_slice()));
        assert_ne!(encode(&shared), encode(&separate));

        for tag in ["", "bad\0tag"] {
            let mut invalid = original.clone();
            invalid.tags.push(tag.into());
            let mut writer = RecordWriter::new(limits);
            assert!(write_test_group_config(&invalid, &mut writer).is_err());
        }
    }
}
