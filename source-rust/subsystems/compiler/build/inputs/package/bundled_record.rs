// Bounded `record_storage` write helpers used to compute canonical in-memory
// digests for bundled Build handoffs, compilation inputs, and evaluated Build
// settings.

use super::{PackageBuildHandoff, PackageCompilationInputs};
use crate::PackageSourceConsumptionCommitment;
use crate::normalized_build_settings::EvaluatedBuildSettings;
use record_storage::{Record, RecordError, RecordWriter};
use retained_product_selections::{
    CapturedNativeDeclaration, RetainedProductApplication, RetainedProviderSelection,
    RetainedProviderSubject,
};
use semantic_vocabulary::source_selections::NativeBindingProducer;
use source_admission::RetainedDeclaration;
use source_declarations::declaration_selection::{
    BuildSelectionOrigin, CapturedNativeIntent, NativeBindingSource,
};
use target::HostedApplicationIntent;

pub fn write_retained_declaration(
    declaration: &RetainedDeclaration,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        let mut source = declaration.source().clone();
        // Normalize `source_id` to `SourceId(0)` so canonical digests do not
        // depend on process-local source allocation order.
        source.source_id = source_text::SourceId(0);
        source.write(output)?;
        declaration.span().write(output)?;
        declaration.kind().write(output)
    })
}

pub fn write_commitment(
    value: PackageSourceConsumptionCommitment,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    value.digest().write(output)
}

pub fn write_slice_with<T>(
    items: &[T],
    output: &mut RecordWriter,
    mut write_item: impl FnMut(&T, &mut RecordWriter) -> Result<(), RecordError>,
) -> Result<(), RecordError> {
    output.record(|output| {
        items.len().write(output)?;
        for item in items {
            write_item(item, output)?;
        }
        Ok(())
    })
}

pub fn write_option_with<T>(
    value: Option<&T>,
    output: &mut RecordWriter,
    write_some: impl FnOnce(&T, &mut RecordWriter) -> Result<(), RecordError>,
) -> Result<(), RecordError> {
    output.record(|output| match value {
        None => 0u8.write(output),
        Some(inner) => {
            1u8.write(output)?;
            write_some(inner, output)
        }
    })
}

pub fn write_build_selection_origin(
    origin: &BuildSelectionOrigin,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        write_retained_declaration(origin.activation(), output)?;
        write_retained_declaration(origin.author(), output)?;
        origin.occurrence().write(output)?;
        origin.event_ordinal().write(output)
    })
}

pub fn write_retained_product_application(
    app: &RetainedProductApplication,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        app.graph.write(output)?;
        app.sources.write(output)?;
        app.identity.write(output)
    })
}

pub fn write_retained_provider_selection(
    selection: &RetainedProviderSelection,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        match &selection.subject {
            RetainedProviderSubject::Declaration {
                declaration,
                identity,
                application,
            } => {
                0u8.write(output)?;
                write_retained_declaration(declaration, output)?;
                identity.write(output)?;
                write_option_with(
                    application.as_ref(),
                    output,
                    write_retained_product_application,
                )?;
            }
            RetainedProviderSubject::OperatorFamily(family) => {
                1u8.write(output)?;
                family.canonical_path.write(output)?;
                write_slice_with(family.coordinates(), output, |coord, output| {
                    output.record(|output| {
                        write_retained_declaration(&coord.declaration, output)?;
                        coord.requirement_identity.write(output)?;
                        coord.static_parameter_count.write(output)
                    })
                })?;
            }
        }
        write_retained_declaration(&selection.provider, output)?;
        write_slice_with(
            &selection.record_constants,
            output,
            write_retained_declaration,
        )?;
        selection.provider_identity.write(output)?;
        write_option_with(
            selection.provider_application.as_ref(),
            output,
            write_retained_product_application,
        )?;
        selection.target.write(output)?;
        selection.composition_mode.write(output)?;
        write_build_selection_origin(&selection.origin, output)
    })
}

pub fn write_native_binding_producer(
    producer: &NativeBindingProducer,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        producer.package.write(output)?;
        producer.declaration_path.write(output)?;
        producer.callable_identity.write(output)
    })
}

fn write_native_binding_source(
    source: &NativeBindingSource,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        write_native_binding_producer(&source.producer, output)?;
        source.requirement_path.write(output)?;
        source.source_occurrence_digest.write(output)?;
        source.resolution_stratum.write(output)
    })
}

fn write_captured_native_declaration(
    declaration: &CapturedNativeDeclaration,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        write_option_with(
            declaration.application.as_ref(),
            output,
            write_retained_product_application,
        )?;
        write_native_binding_source(&declaration.source, output)?;
        write_retained_declaration(&declaration.requirement, output)?;
        declaration.requirement_identity.write(output)?;
        declaration.service_declaration.write(output)?;
        declaration.dependency_alias.write(output)
    })
}

fn write_captured_native_intent(
    intent: &CapturedNativeIntent,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        intent.declaration.write(output)?;
        intent.target.write(output)?;
        intent.locator.write(output)
    })
}

pub fn write_evaluated_build_settings(
    settings: &EvaluatedBuildSettings,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        let intent_tag: u8 = match settings.application_intent {
            None => 0,
            Some(HostedApplicationIntent::Console) => 1,
            Some(HostedApplicationIntent::Gui) => 2,
        };
        intent_tag.write(output)?;
        let identifier = settings
            .application_identifier
            .as_ref()
            .map(|id| id.as_str().to_owned());
        identifier.write(output)?;
        settings.subsystem.write(output)?;
        write_slice_with(settings.optimizations.as_slice(), output, |opt, output| {
            opt.build_case_name().to_owned().write(output)
        })?;
        settings.x86_deployment_claim.write(output)?;
        settings.cpu_features.write(output)?;
        write_slice_with(
            settings.elf_interpreters.explicit_plans(),
            output,
            |plan, output| {
                output.record(|output| {
                    plan.target().write(output)?;
                    plan.interpreter_path().to_vec().write(output)
                })
            },
        )?;
        settings.tests_disabled.write(output)?;
        settings.proof_index_expansion_terms.write(output)
    })
}

pub fn write_build_handoff(
    handoff: &PackageBuildHandoff,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        handoff.package().write(output)?;
        handoff.purpose().write(output)?;
        handoff.target().write(output)?;
        handoff.build_execution_profile().write(output)?;
        handoff.dependency_closure().write(output)?;
        write_commitment(handoff.source_consumption_commitment(), output)?;
        write_slice_with(handoff.sources(), output, |source, output| {
            source.write(output)
        })?;
        write_slice_with(
            handoff.provider_selections(),
            output,
            write_retained_provider_selection,
        )?;
        handoff.selection_observation().write(output)?;
        write_slice_with(
            handoff.native_declarations(),
            output,
            write_captured_native_declaration,
        )?;
        write_slice_with(
            handoff.native_intents(),
            output,
            write_captured_native_intent,
        )?;
        write_option_with(handoff.native_evaluation(), output, |eval, output| {
            eval.write(output)
        })?;
        handoff.enabled_unsafe_atoms().write(output)?;
        write_slice_with(
            handoff.deferred_services(),
            output,
            |(path, declaration), output| {
                output.record(|output| {
                    path.write(output)?;
                    declaration.write(output)
                })
            },
        )
    })
}

pub fn write_compilation_inputs(
    inputs: &PackageCompilationInputs,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        inputs.source.write(output)?;
        inputs.target.purpose.write(output)?;
        write_slice_with(
            &inputs.target.dependency_build_handoffs,
            output,
            |(key, handoff), output| {
                output.record(|output| {
                    key.write(output)?;
                    write_build_handoff(handoff, output)
                })
            },
        )?;
        output.sequence(inputs.target.accepted_semantic_bindings.len())?;
        for (role, binding) in &inputs.target.accepted_semantic_bindings {
            role.write(output)?;
            binding.write(output)?;
        }
        output.sequence(inputs.target.independent_component_descriptions.len())?;
        for (package, description) in &inputs.target.independent_component_descriptions {
            package.write(output)?;
            description.write(output)?;
        }
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::normalized_build_settings::CpuFeatureRow;
    use record_storage::RecordLimits;
    use semantic_vocabulary::PackageKeyIdentity;
    use target::TargetProfile;

    fn encode_settings(settings: &EvaluatedBuildSettings) -> Vec<u8> {
        let mut writer = RecordWriter::new(RecordLimits::default());
        write_evaluated_build_settings(settings, &mut writer).unwrap();
        writer.finish()
    }

    #[test]
    fn evaluated_build_settings_encoding_distinguishes_settings_deterministically() {
        let mut base = EvaluatedBuildSettings::default();
        base.cpu_features.push(CpuFeatureRow {
            profile: TargetProfile::LinuxX64,
            features: Vec::new(),
        });
        base.elf_interpreters.set_explicit(
            target::normalize_elf_interpreter_plan(
                b"/lib64/ld-linux-x86-64.so.2".to_vec(),
                TargetProfile::LinuxX64,
            )
            .unwrap(),
        );
        assert_eq!(encode_settings(&base), encode_settings(&base));

        let mut changed = base.clone();
        changed.tests_disabled = !base.tests_disabled;
        assert_ne!(encode_settings(&base), encode_settings(&changed));
    }

    #[test]
    fn compilation_inputs_encoding_is_deterministic_with_handoffs_and_bindings() {
        use crate::{
            AcceptedSemanticBinding, AcceptedSemanticBindingRole, BuildDeclarationKind,
            PackageDependencyBinding, PackageSourceBinding, build_declarations::DependencyPurpose,
        };
        use build_providers::plans::ServiceSchemaDigest;

        let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
            "bundled-record-encode",
            false,
        )
        .unwrap();
        let root_dir = temporary.path().join("root");
        let dep_dir = temporary.path().join("dep");
        std::fs::create_dir(&root_dir).unwrap();
        std::fs::create_dir(&dep_dir).unwrap();

        let root_pkg = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let dep_pkg = PackageKeyIdentity::from_digest([2; 32]).unwrap();

        let mut base = PackageCompilationInputs::new(
            root_pkg,
            BuildDeclarationKind::Application,
            vec![
                PackageSourceBinding::new(root_pkg, "root", root_dir),
                PackageSourceBinding::new(dep_pkg, "dep", dep_dir),
            ],
            vec![PackageDependencyBinding::for_purpose(
                root_pkg,
                "dep",
                dep_pkg,
                DependencyPurpose::Product,
            )],
        )
        .unwrap();

        let binding = AcceptedSemanticBinding::new_service(
            AcceptedSemanticBindingRole::TimeHostService,
            root_pkg,
            "Clock",
            ServiceSchemaDigest::from_digest([9; 32]),
        )
        .unwrap();
        base = base.with_accepted_semantic_bindings(vec![binding]).unwrap();

        let dep_handoff = PackageBuildHandoff::from_source_consumption(
            dep_pkg,
            DependencyPurpose::Product,
            TargetProfile::LinuxX64,
            None,
            base.dependency_closure_for(dep_pkg),
            PackageSourceConsumptionCommitment::from_retained_digest([5; 32]),
            Vec::new(),
        );
        base = base
            .with_complete_dependency_build_handoffs(vec![dep_handoff])
            .unwrap();

        let encode = |inputs: &PackageCompilationInputs| {
            let mut writer = RecordWriter::new(RecordLimits::default());
            write_compilation_inputs(inputs, &mut writer).unwrap();
            writer.finish()
        };
        let first = encode(&base);
        let second = encode(&base);
        assert_eq!(first, second);
        assert!(!first.is_empty());
    }
}
