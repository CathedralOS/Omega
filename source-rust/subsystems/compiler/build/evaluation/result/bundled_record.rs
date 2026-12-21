// Support module for `build_evaluation_result` providing bounded `record_storage`
// serialization and deserialization for bundled `EvaluatedBuild` records.
// @Volatile: variant discriminant tags (`0u8`, `1u8`, `2u8`) and field order
// must stay paired between each `write_*` and `read_*` function in this file.

use super::{
    BuildConfig, BuildConstants, BuildSubjectValidation, ComputedBuildConfig,
    DependencyValidationSubject, EvaluatedBuild, ExecutedBuildEntry,
};
use build_consent::RestrictedBuildRequest;
use build_consent::build_output::PackageGeneratedSource;
use build_model::behavior_exclusions::{AuthoredBehaviorExclusion, AuthoredBehaviorExclusionKind};
use build_model::contracts::BuildEvaluationUsage;
use build_model::receipts::{DependencyPreparations, NativeBuildEvaluation};
use language_core::core_vocabulary::UnsafeAtomSet;
use numeric_literals::EvaluatedConstant;
use package_compilation::BuildObservationSummary;
use package_compilation::build_declarations::{
    BuildDeclaration, BuildEntryPath, DependencyPurpose,
};
use package_compilation::bundled_record::{
    read_build_selection_origin, read_commitment, read_compilation_inputs,
    read_evaluated_build_settings, read_native_binding_producer, read_option_with,
    read_retained_declaration, read_retained_provider_selection, read_vec_with,
    write_build_selection_origin, write_commitment, write_compilation_inputs,
    write_evaluated_build_settings, write_native_binding_producer, write_option_with,
    write_retained_declaration, write_retained_provider_selection, write_slice_with,
};
use package_compilation::optimization_requests::OptimizationReportRequest;
use provider_choice_inputs::{
    NativeBindingSelection, NativeBuildSupply, ProviderApplicationId,
    ProviderOperatorFamilyCoordinate, ProviderOperatorFamilySelection, ProviderSelection,
    ProviderSelectionIdentity, ProviderSelectionSubject,
};
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use semantic_vocabulary::source_selections::{CompositionMode, ProductTarget};
use semantic_vocabulary::{
    CrashCause, ForeignExportCandidate, NativeBindingLocator, PackageKeyIdentity,
    TerminalAuthorityClass,
};
use source_compiler::representations::ConstantRead;
use source_declarations::declaration_selection::product_operands::ProductStaticEnvironment;
use source_declarations::declaration_selection::{
    DescribedProductEntry, EnumExclusionRequest, ExecutedEnumExclusion, ExecutedNativeBinding,
    ExecutedNativeExport, ExecutedProductSelection, NativeBindingFormation,
    ProductDeclarationRequest, ProductEntryBinding, RootBindingSelection, TestEnginePolicy,
    TestEngineSelection, TestExpectations, TestFileExpectation, TestGroupConfiguration,
    TestInvocationInputs, TestTargetEngines,
};
use source_declarations::source_selections::{
    RootBinding, ServiceAuditRegistration, TestGroupRegistration, WireCompatibilityDemand,
};
use source_text::SourceSpan;
use std::sync::Arc;
use symbols::SymbolHandle;
use symbols::root_grants::{AuthoredRootGrant, RootGrantSubject};

fn write_provider_identity(
    id: &ProviderSelectionIdentity,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        id.symbol.write(output)?;
        id.application.arena_index().write(output)?;
        id.application.generation().write(output)?;
        id.applied.write(output)?;
        id.application_identity.write(output)?;
        id.package.write(output)?;
        id.canonical_path.write(output)?;
        id.authored_path.write(output)
    })
}

fn read_provider_identity<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<ProviderSelectionIdentity, RecordError> {
    input.record(|input| {
        let symbol = SymbolHandle::read(input)?;
        let index = u32::read(input)?;
        let generation = u32::read(input)?;
        Ok(ProviderSelectionIdentity {
            symbol,
            application: ProviderApplicationId::from_parts(index, generation),
            applied: bool::read(input)?,
            application_identity: Option::<String>::read(input)?,
            package: Option::<PackageKeyIdentity>::read(input)?,
            canonical_path: String::read(input)?,
            authored_path: String::read(input)?,
        })
    })
}

fn write_provider_selection(
    sel: &ProviderSelection,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        sel.target.write(output)?;
        match &sel.subject {
            ProviderSelectionSubject::BoundaryTrait(id) => {
                0u8.write(output)?;
                write_provider_identity(id, output)?;
            }
            ProviderSelectionSubject::BoundaryRequirement(id) => {
                1u8.write(output)?;
                write_provider_identity(id, output)?;
            }
            ProviderSelectionSubject::BoundaryOperatorFamily(family) => {
                2u8.write(output)?;
                family.package.write(output)?;
                family.canonical_path.write(output)?;
                family.authored_path.write(output)?;
                write_slice_with(family.coordinates(), output, |coord, output| {
                    output.record(|output| {
                        coord.symbol.write(output)?;
                        coord.requirement_identity.write(output)?;
                        coord.static_parameter_count.write(output)
                    })
                })?;
            }
        }
        write_provider_identity(&sel.provider_type, output)?;
        sel.record_constants.write(output)?;
        sel.composition_mode.write(output)?;
        write_build_selection_origin(&sel.origin, output)
    })
}

fn read_provider_selection<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<ProviderSelection, RecordError> {
    input.record(|input| {
        let target = Option::<ProductTarget>::read(input)?;
        let subject = match u8::read(input)? {
            0 => ProviderSelectionSubject::BoundaryTrait(read_provider_identity(input)?),
            1 => ProviderSelectionSubject::BoundaryRequirement(read_provider_identity(input)?),
            2 => {
                let package = Option::<PackageKeyIdentity>::read(input)?;
                let canonical_path = String::read(input)?;
                let authored_path = String::read(input)?;
                let coords = read_vec_with(input, |input| {
                    input.record(|input| {
                        Ok(ProviderOperatorFamilyCoordinate {
                            symbol: SymbolHandle::read(input)?,
                            requirement_identity: String::read(input)?,
                            static_parameter_count: usize::read(input)?,
                        })
                    })
                })?;
                let family = ProviderOperatorFamilySelection::new(
                    package,
                    canonical_path,
                    authored_path,
                    coords,
                )
                .map_err(|reason| input.error(reason))?;
                ProviderSelectionSubject::BoundaryOperatorFamily(family)
            }
            _ => return Err(input.error("unknown ProviderSelectionSubject variant")),
        };
        Ok(ProviderSelection {
            target,
            subject,
            provider_type: read_provider_identity(input)?,
            record_constants: Vec::<SymbolHandle>::read(input)?,
            composition_mode: CompositionMode::read(input)?,
            origin: read_build_selection_origin(input)?,
        })
    })
}

fn write_native_build_supply(
    supply: &NativeBuildSupply,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        let sel = &supply.selection;
        write_option_with(sel.application.as_ref(), output, |app, output| {
            output.record(|output| {
                app.arena_index().write(output)?;
                app.generation().write(output)
            })
        })?;
        sel.subject.write(output)?;
        sel.requirement.write(output)?;
        sel.requirement_identity.write(output)?;
        sel.service_declaration.write(output)?;
        sel.target.write(output)?;
        sel.locator.write(output)?;
        write_native_binding_producer(&sel.producer, output)?;
        sel.source_occurrence_digest.write(output)?;
        sel.supplier_package.write(output)?;
        sel.source_span.write(output)?;
        supply.evaluation.write(output)
    })
}

fn read_native_build_supply<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<NativeBuildSupply, RecordError> {
    input.record(|input| {
        let application = read_option_with(input, |input| {
            input.record(|input| {
                let index = u32::read(input)?;
                let generation = u32::read(input)?;
                Ok(ProviderApplicationId::from_parts(index, generation))
            })
        })?;
        let selection = NativeBindingSelection {
            application,
            subject: SymbolHandle::read(input)?,
            requirement: SymbolHandle::read(input)?,
            requirement_identity: String::read(input)?,
            service_declaration: <[u8; 32]>::read(input)?,
            target: ProductTarget::read(input)?,
            locator: NativeBindingLocator::read(input)?,
            producer: read_native_binding_producer(input)?,
            source_occurrence_digest: <[u8; 32]>::read(input)?,
            supplier_package: PackageKeyIdentity::read(input)?,
            source_span: SourceSpan::read(input)?,
        };
        let evaluation = Arc::<NativeBuildEvaluation>::read(input)?;
        Ok(NativeBuildSupply {
            selection,
            evaluation,
        })
    })
}

fn write_authored_grant(
    grant: &AuthoredRootGrant,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        grant.selector.write(output)?;
        match &grant.subject {
            RootGrantSubject::Provider {
                declaration,
                application,
            } => {
                0u8.write(output)?;
                declaration.write(output)?;
                application.write(output)?;
            }
            RootGrantSubject::BoundaryRequirement {
                declaration,
                callable,
            } => {
                1u8.write(output)?;
                declaration.write(output)?;
                callable.write(output)?;
            }
            RootGrantSubject::AcceptedMachine {
                declaration,
                machine,
            } => {
                2u8.write(output)?;
                declaration.write(output)?;
                machine.write(output)?;
            }
        }
        grant.subject_package.write(output)?;
        grant.selecting_machine.write(output)?;
        grant.source_span.write(output)?;
        grant.selected_targets.write(output)
    })
}

fn read_authored_grant<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<AuthoredRootGrant, RecordError> {
    input.record(|input| {
        let selector = String::read(input)?;
        let subject = match u8::read(input)? {
            0 => RootGrantSubject::Provider {
                declaration: String::read(input)?,
                application: Option::<String>::read(input)?,
            },
            1 => RootGrantSubject::BoundaryRequirement {
                declaration: String::read(input)?,
                callable: String::read(input)?,
            },
            2 => RootGrantSubject::AcceptedMachine {
                declaration: String::read(input)?,
                machine: SymbolHandle::read(input)?,
            },
            _ => return Err(input.error("unknown RootGrantSubject variant")),
        };
        Ok(AuthoredRootGrant {
            selector,
            subject,
            subject_package: Option::<PackageKeyIdentity>::read(input)?,
            selecting_machine: SymbolHandle::read(input)?,
            source_span: SourceSpan::read(input)?,
            selected_targets: Vec::<String>::read(input)?,
        })
    })
}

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

fn read_test_engine_policy<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<TestEnginePolicy, RecordError> {
    match u8::read(input)? {
        0 => Ok(TestEnginePolicy::IfAvailable),
        1 => Ok(TestEnginePolicy::Required),
        2 => Ok(TestEnginePolicy::Disabled),
        _ => Err(input.error("unknown TestEnginePolicy variant")),
    }
}

fn valid_test_group_tags(tags: &[String]) -> bool {
    tags.iter()
        .all(|tag| !tag.is_empty() && !tag.contains('\0'))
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
        config.inputs.stdin.write(output)?;
        config.inputs.files.write(output)?;
        config.expected.stdout.write(output)?;
        config.expected.stderr.write(output)?;
        output.record(|output| {
            config.expected.files.len().write(output)?;
            for (path, exp) in &config.expected.files {
                output.record(|output| {
                    path.write(output)?;
                    match exp {
                        TestFileExpectation::Observe => 0u8.write(output),
                        TestFileExpectation::Missing => 1u8.write(output),
                        TestFileExpectation::Bytes(bytes) => {
                            2u8.write(output)?;
                            bytes.write(output)
                        }
                    }
                })?;
            }
            Ok(())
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

fn read_test_group_config<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<TestGroupConfiguration, RecordError> {
    input.record(|input| {
        let disabled = bool::read(input)?;
        let tags = Vec::<String>::read(input)?;
        if !valid_test_group_tags(&tags) {
            return Err(input.error("invalid test group tag"));
        }
        let providers = read_vec_with(input, read_executed_product_selection)?;
        let private_filesystem = bool::read(input)?;
        let stdin = Option::<Arc<[u8]>>::read(input)?;
        let input_files = normalize_sorted_path_entries(Vec::<(Vec<u8>, Arc<[u8]>)>::read(input)?);
        let stdout = Option::<Arc<[u8]>>::read(input)?;
        let stderr = Option::<Arc<[u8]>>::read(input)?;
        let expected_files = input.record(|input| {
            let len = usize::read(input)?;
            let mut expected_files = Vec::with_capacity(len.min(64));
            for _ in 0..len {
                let (path, exp) = input.record(|input| {
                    let path = Vec::<u8>::read(input)?;
                    let exp = match u8::read(input)? {
                        0 => TestFileExpectation::Observe,
                        1 => TestFileExpectation::Missing,
                        2 => TestFileExpectation::Bytes(Arc::<[u8]>::read(input)?),
                        _ => return Err(input.error("unknown TestFileExpectation variant")),
                    };
                    Ok((path, exp))
                })?;
                expected_files.push((path, exp));
            }
            Ok(normalize_sorted_path_entries(expected_files))
        })?;
        let engines = read_vec_with(input, |input| {
            input.record(|input| {
                Ok(TestTargetEngines {
                    target: ProductTarget::read(input)?,
                    selection: TestEngineSelection {
                        psi: read_test_engine_policy(input)?,
                        native: read_test_engine_policy(input)?,
                    },
                })
            })
        })?;
        Ok(TestGroupConfiguration {
            disabled,
            tags,
            providers,
            inputs: TestInvocationInputs {
                private_filesystem,
                stdin,
                files: input_files,
            },
            expected: TestExpectations {
                stdout,
                stderr,
                files: expected_files,
            },
            engines,
        })
    })
}

fn normalize_sorted_path_entries<V>(mut entries: Vec<(Vec<u8>, V)>) -> Vec<(Vec<u8>, V)> {
    if entries.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        return entries;
    }
    // Preserve `BTreeMap::insert` last-wins semantics if a record carried duplicate keys.
    entries.sort_by(|left, right| left.0.cmp(&right.0));
    let mut compacted: Vec<(Vec<u8>, V)> = Vec::with_capacity(entries.len());
    for (path, value) in entries {
        if let Some(last) = compacted.last_mut()
            && last.0 == path
        {
            last.1 = value;
        } else {
            compacted.push((path, value));
        }
    }
    compacted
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

fn read_executed_product_selection<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<ExecutedProductSelection, RecordError> {
    input.record(|input| {
        Ok(ExecutedProductSelection {
            test_group: read_option_with(input, read_test_group_config)?,
            static_environment: Option::<Arc<ProductStaticEnvironment>>::read(input)?,
            target: Option::<ProductTarget>::read(input)?,
            request: Arc::<ProductDeclarationRequest>::read(input)?,
            selecting_machine: Option::<SourceSpan>::read(input)?,
            composition: Option::<CompositionMode>::read(input)?,
        })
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

fn read_root_binding<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<ProductEntryBinding, RecordError> {
    input.record(|input| {
        let source_span = SourceSpan::read(input)?;
        let slot = String::read(input)?;
        let implementation = match u8::read(input)? {
            0 => RootBindingSelection::AuthoredPath(String::read(input)?),
            1 => RootBindingSelection::Described(DescribedProductEntry {
                declaration: read_retained_declaration(input)?,
                machine_name: String::read(input)?,
                slot: String::read(input)?,
            }),
            _ => return Err(input.error("unknown RootBindingSelection variant")),
        };
        Ok(ProductEntryBinding {
            source_span,
            slot,
            implementation,
        })
    })
}

fn write_build_config(config: &BuildConfig, output: &mut RecordWriter) -> Result<(), RecordError> {
    output.record(|output| {
        write_evaluated_build_settings(&config.settings, output)?;
        write_slice_with(&config.grants, output, write_authored_grant)?;
        write_slice_with(
            &config.provider_selections,
            output,
            write_provider_selection,
        )?;
        write_slice_with(
            &config.default_provider_selections,
            output,
            write_provider_selection,
        )?;
        write_slice_with(&config.native_bindings, output, write_native_build_supply)?;
        config.native_binding_evaluation.write(output)?;
        config.wire_compatibility_demands.write(output)?;
        write_slice_with(&config.root_bindings, output, |binding, output| {
            output.record(|output| {
                binding.slot.write(output)?;
                binding.implementation.write(output)?;
                binding.implementation_symbol.write(output)?;
                binding.source_span.write(output)
            })
        })?;
        write_slice_with(&config.behavior_exclusions, output, |ex, output| {
            output.record(|output| {
                match &ex.kind {
                    AuthoredBehaviorExclusionKind::CrashCause { cause, case_symbol } => {
                        0u8.write(output)?;
                        cause.write(output)?;
                        case_symbol.write(output)?;
                    }
                    AuthoredBehaviorExclusionKind::PhysicalAuthorityClass {
                        class,
                        case_symbol,
                    } => {
                        1u8.write(output)?;
                        class.write(output)?;
                        case_symbol.write(output)?;
                    }
                    AuthoredBehaviorExclusionKind::Service {
                        identity,
                        name,
                        service_symbol,
                    } => {
                        2u8.write(output)?;
                        identity.write(output)?;
                        name.write(output)?;
                        service_symbol.write(output)?;
                    }
                }
                ex.selecting_machine.write(output)?;
                ex.source_span.write(output)
            })
        })?;
        write_slice_with(&config.service_audits, output, |audit, output| {
            write_retained_declaration(&audit.declaration, output)
        })?;
        write_slice_with(&config.test_groups, output, |group, output| {
            output.record(|output| {
                write_test_group_config(&group.configuration, output)?;
                write_build_selection_origin(&group.origin, output)?;
                group.requirement.write(output)?;
                group.closed_requirement.write(output)?;
                group.adapter.write(output)?;
                group.selecting_machine.write(output)?;
                group.source_span.write(output)
            })
        })
    })
}

fn read_build_config<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<BuildConfig, RecordError> {
    input.record(|input| {
        let settings = read_evaluated_build_settings(input)?;
        let grants = read_vec_with(input, read_authored_grant)?;
        let provider_selections = read_vec_with(input, read_provider_selection)?;
        let default_provider_selections = read_vec_with(input, read_provider_selection)?;
        let native_bindings = read_vec_with(input, read_native_build_supply)?;
        let native_binding_evaluation = Option::<Arc<NativeBuildEvaluation>>::read(input)?;
        let wire_compatibility_demands = Vec::<WireCompatibilityDemand>::read(input)?;
        let root_bindings = read_vec_with(input, |input| {
            input.record(|input| {
                Ok(RootBinding {
                    slot: String::read(input)?,
                    implementation: String::read(input)?,
                    implementation_symbol: SymbolHandle::read(input)?,
                    source_span: Option::<SourceSpan>::read(input)?,
                })
            })
        })?;
        let behavior_exclusions = read_vec_with(input, |input| {
            input.record(|input| {
                let kind = match u8::read(input)? {
                    0 => AuthoredBehaviorExclusionKind::CrashCause {
                        cause: CrashCause::read(input)?,
                        case_symbol: SymbolHandle::read(input)?,
                    },
                    1 => AuthoredBehaviorExclusionKind::PhysicalAuthorityClass {
                        class: TerminalAuthorityClass::read(input)?,
                        case_symbol: SymbolHandle::read(input)?,
                    },
                    2 => AuthoredBehaviorExclusionKind::Service {
                        identity: String::read(input)?,
                        name: String::read(input)?,
                        service_symbol: SymbolHandle::read(input)?,
                    },
                    _ => return Err(input.error("unknown AuthoredBehaviorExclusionKind variant")),
                };
                Ok(AuthoredBehaviorExclusion {
                    kind,
                    selecting_machine: SymbolHandle::read(input)?,
                    source_span: SourceSpan::read(input)?,
                })
            })
        })?;
        let service_audits = read_vec_with(input, |input| {
            Ok(ServiceAuditRegistration {
                declaration: read_retained_declaration(input)?,
            })
        })?;
        let test_groups = read_vec_with(input, |input| {
            input.record(|input| {
                Ok(TestGroupRegistration {
                    configuration: read_test_group_config(input)?,
                    origin: read_build_selection_origin(input)?,
                    requirement: SymbolHandle::read(input)?,
                    closed_requirement: Option::<SymbolHandle>::read(input)?,
                    adapter: Option::<SymbolHandle>::read(input)?,
                    selecting_machine: SymbolHandle::read(input)?,
                    source_span: SourceSpan::read(input)?,
                })
            })
        })?;
        Ok(BuildConfig {
            settings,
            grants,
            provider_selections,
            default_provider_selections,
            native_bindings,
            native_binding_evaluation,
            wire_compatibility_demands,
            root_bindings,
            behavior_exclusions,
            service_audits,
            test_groups,
        })
    })
}

/// The capture depends on executed policy and its declaration anchors, but
/// resource accounting always belongs to the current Build invocation.
pub(crate) fn write_handoff_policy(
    computed: &ComputedBuildConfig,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    let mut policy = computed.clone();
    policy.evaluation_usage = None;
    write_computed_config(&policy, output)
}

fn write_computed_config(
    computed: &ComputedBuildConfig,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        computed.enabled_unsafe_atoms.write(output)?;
        computed.dependency_preparations.write(output)?;
        write_build_config(&computed.config, output)?;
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

fn read_computed_config<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<ComputedBuildConfig, RecordError> {
    input.record(|input| {
        let enabled_unsafe_atoms = UnsafeAtomSet::read(input)?;
        let dependency_preparations = Arc::<DependencyPreparations>::read(input)?;
        let config = read_build_config(input)?;
        let root_binding_requests = read_vec_with(input, read_root_binding)?;
        let declared_product_selections = Vec::<Arc<ProductDeclarationRequest>>::read(input)?;
        let product_selection_requests = read_vec_with(input, read_executed_product_selection)?;
        let native_formations = Vec::<NativeBindingFormation>::read(input)?;
        let native_binding_requests = read_vec_with(input, |input| {
            input.record(|input| {
                Ok(ExecutedNativeBinding {
                    request: Arc::<ProductDeclarationRequest>::read(input)?,
                    target: ProductTarget::read(input)?,
                    locator: NativeBindingLocator::read(input)?,
                    selecting_machine: SourceSpan::read(input)?,
                })
            })
        })?;
        let native_export_requests = read_vec_with(input, |input| {
            input.record(|input| {
                Ok(ExecutedNativeExport {
                    request: Arc::<ProductDeclarationRequest>::read(input)?,
                    target: ProductTarget::read(input)?,
                    locator: ForeignExportCandidate::read(input)?,
                    selecting_machine: SourceSpan::read(input)?,
                })
            })
        })?;
        let behavior_exclusion_requests = read_vec_with(input, |input| {
            input.record(|input| {
                Ok(ExecutedEnumExclusion {
                    request: EnumExclusionRequest::read(input)?,
                    code: u64::read(input)?,
                    selecting_machine: SourceSpan::read(input)?,
                })
            })
        })?;
        let project_declaration = Option::<BuildDeclaration>::read(input)?;
        let optimization_report_request = OptimizationReportRequest::read(input)?;
        let evaluation_usage = Option::<BuildEvaluationUsage>::read(input)?;
        let observation_summary = Option::<BuildObservationSummary>::read(input)?;
        let executed_entry = read_option_with(input, |input| {
            input.record(|input| {
                Ok(ExecutedBuildEntry {
                    declaration: read_retained_declaration(input)?,
                    callable_identity: String::read(input)?,
                })
            })
        })?;
        let generated_sources = Vec::<PackageGeneratedSource>::read(input)?;
        let entry_schema = package_compilation::build_declarations::CheckedEntrySchema::check(
            project_declaration.as_ref(),
            &root_binding_requests,
            &product_selection_requests,
            &native_binding_requests,
            &native_export_requests,
        )
        .map_err(|reason| input.error(reason))?;
        Ok(ComputedBuildConfig {
            entry_schema,
            enabled_unsafe_atoms,
            accepted_builds: Vec::new(),
            dependency_preparations,
            config,
            root_binding_requests,
            declared_product_selections,
            product_selection_requests,
            native_formations,
            native_binding_requests,
            native_export_requests,
            behavior_exclusion_requests,
            project_declaration,
            optimization_report_request,
            evaluation_usage,
            observation_summary,
            executed_entry,
            generated_sources,
        })
    })
}

pub fn write_evaluated_build(
    evaluated: &EvaluatedBuild,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        write_slice_with(&evaluated.preparations, output, |(path, cfg), output| {
            output.record(|output| {
                path.write(output)?;
                write_computed_config(cfg, output)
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

pub fn read_evaluated_build<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<EvaluatedBuild, RecordError> {
    input.record(|input| {
        let preparations = read_vec_with(input, |input| {
            input.record(|input| {
                let path = BuildEntryPath::read(input)?;
                let cfg = Arc::new(read_computed_config(input)?);
                Ok((path, cfg))
            })
        })?;
        let configuration = Arc::new(read_computed_config(input)?);
        let restricted_build_requests = Vec::<RestrictedBuildRequest>::read(input)?;
        let base_source_consumption_commitment = read_option_with(input, read_commitment)?;
        let folded_under_providers = bool::read(input)?;
        let read = read_vec_with(input, |input| {
            input.record(|input| {
                Ok(ConstantRead {
                    name: String::read(input)?,
                    declaration: read_option_with(input, read_retained_declaration)?,
                    value: Option::<EvaluatedConstant>::read(input)?,
                })
            })
        })?;
        let overrides = read_vec_with(input, read_retained_provider_selection)?;
        let defaults = read_vec_with(input, read_retained_provider_selection)?;
        let interpreter_providers =
            source_compiler::compile_product::interpreted_provider_selections_from_parts(
                overrides, defaults,
            );
        let subject_validation = match u8::read(input)? {
            0 => BuildSubjectValidation::EntryOnly,
            1 => BuildSubjectValidation::NeedsOwnerCheck,
            2 => BuildSubjectValidation::Checked,
            _ => return Err(input.error("unknown BuildSubjectValidation variant")),
        };
        let dependency_validation = read_vec_with(input, |input| {
            input.record(|input| {
                Ok(DependencyValidationSubject {
                    purpose: DependencyPurpose::read(input)?,
                    inputs: read_compilation_inputs(input)?,
                    configuration: Arc::new(read_computed_config(input)?),
                })
            })
        })?;
        Ok(EvaluatedBuild {
            preparations,
            configuration,
            restricted_build_requests,
            base_source_consumption_commitment,
            constants: BuildConstants {
                folded_under_providers,
                read,
            },
            interpreter_providers,
            subject_validation,
            dependency_validation,
            source_completion_accounting: Default::default(),
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_group_config_streams_file_expectations_and_engines_round_trip() {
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
        for disabled in [false, true] {
            for tagged in [false, true] {
                let mut config = original.clone();
                config.disabled = disabled;
                if !tagged {
                    config.tags.clear();
                }
                let mut writer = RecordWriter::new(limits);
                write_test_group_config(&config, &mut writer).unwrap();
                let mut bytes = writer.finish();
                assert_eq!(bytes[0], u8::from(disabled));
                let prefix: &[u8] = if tagged {
                    b"\x02\x04unit\x07streams"
                } else {
                    b"\x00"
                };
                assert!(bytes[1..].starts_with(prefix));
                let mut reader = RecordReader::<()>::new(&bytes, limits).unwrap();
                assert_eq!(read_test_group_config(&mut reader).unwrap(), config);
                reader.finish().unwrap();

                if tagged {
                    let mut invalid = bytes.clone();
                    invalid[3] = 0;
                    let mut reader = RecordReader::<()>::new(&invalid, limits).unwrap();
                    assert!(read_test_group_config(&mut reader).is_err());
                }
                bytes[0] |= 2;
                let mut reader = RecordReader::<()>::new(&bytes, limits).unwrap();
                assert!(read_test_group_config(&mut reader).is_err());
            }
        }
    }
}
