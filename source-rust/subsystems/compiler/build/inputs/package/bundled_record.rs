// Bounded `record_storage` serialization helpers for bundled Build handoffs,
// compilation inputs, and evaluated Build settings.

use super::{
    PackageBuildHandoff, PackageCompilationInputs, PackageCompilationSourceInputs,
    PackageCompilationTargetInputs, PackageDependencyClosure,
};
use crate::PackageSourceConsumptionCommitment;
use crate::normalized_build_settings::{
    ElfInterpreterSelections, EvaluatedBuildSettings, X86DeploymentClaim,
};
use build_consent::build_output::PackageGeneratedSource;
use build_model::receipts::NativeBuildEvaluation;
use language_core::core_vocabulary::UnsafeAtomSet;
use optimization_selections::{Optimization, OptimizationSelections};
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use retained_product_selections::{
    CapturedNativeDeclaration, RetainedOperatorCoordinate, RetainedOperatorFamily,
    RetainedProductApplication, RetainedProviderSelection, RetainedProviderSubject,
};
use semantic_vocabulary::PackageKeyIdentity;
use semantic_vocabulary::source_selections::{
    CompositionMode, NativeBindingProducer, ProductTarget,
};
use source_admission::{RetainedDeclaration, SourceFile, SourceResolutionStratum};
use source_declarations::declaration_selection::{
    BuildSelectionOrigin, CapturedNativeIntent, NativeBindingSource,
    product_operands::ProductStaticOperandGraph,
};
use source_symbol_table::source_inputs::SourceMap;
use std::sync::Arc;
use symbols::SymbolKind;
use target::{ApplicationIdentifier, HostedApplicationIntent, TargetProfile};

pub fn write_retained_declaration(
    decl: &RetainedDeclaration,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        let mut source = decl.source().clone();
        // `read_retained_declaration` normalizes restored sources to `SourceId(0)`;
        // writing the same canonical source ID keeps live and restored encodings identical.
        source.source_id = source_text::SourceId(0);
        source.write(output)?;
        decl.span().write(output)?;
        decl.kind().write(output)
    })
}

pub fn read_retained_declaration<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<RetainedDeclaration, RecordError> {
    input.record(|input| {
        let source = SourceFile::read(input)?;
        let span = source_text::Span::read(input)?;
        let kind = SymbolKind::read(input)?;
        RetainedDeclaration::from_retained_parts(source, span, kind)
            .map_err(|reason| input.error(reason))
    })
}

pub fn write_commitment(
    value: PackageSourceConsumptionCommitment,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    value.digest().write(output)
}

pub fn read_commitment<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<PackageSourceConsumptionCommitment, RecordError> {
    Ok(PackageSourceConsumptionCommitment::from_retained_digest(
        <[u8; 32]>::read(input)?,
    ))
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

pub fn read_vec_with<T, Context>(
    input: &mut RecordReader<'_, Context>,
    mut read_item: impl FnMut(&mut RecordReader<'_, Context>) -> Result<T, RecordError>,
) -> Result<Vec<T>, RecordError> {
    input.record(|input| {
        let len = usize::read(input)?;
        // Cap initial capacity so a corrupted length prefix cannot trigger an
        // oversized allocation before the reader hits EOF.
        let mut items = Vec::with_capacity(len.min(4096));
        for _ in 0..len {
            items.push(read_item(input)?);
        }
        Ok(items)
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

pub fn read_option_with<T, Context>(
    input: &mut RecordReader<'_, Context>,
    read_some: impl FnOnce(&mut RecordReader<'_, Context>) -> Result<T, RecordError>,
) -> Result<Option<T>, RecordError> {
    input.record(|input| match u8::read(input)? {
        0 => Ok(None),
        1 => read_some(input).map(Some),
        _ => Err(input.error("unknown Option variant")),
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

pub fn read_build_selection_origin<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<BuildSelectionOrigin, RecordError> {
    input.record(|input| {
        let activation = read_retained_declaration(input)?;
        let author = read_retained_declaration(input)?;
        let occurrence = source_text::Span::read(input)?;
        let event_ordinal = Option::<u64>::read(input)?;
        BuildSelectionOrigin::from_retained_parts(activation, author, occurrence, event_ordinal)
            .map_err(|reason| input.error(reason))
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

pub fn read_retained_product_application<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<RetainedProductApplication, RecordError> {
    input.record(|input| {
        Ok(RetainedProductApplication {
            graph: ProductStaticOperandGraph::read(input)?,
            sources: Arc::<SourceMap>::read(input)?,
            identity: Box::<str>::read(input)?,
        })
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

pub fn read_retained_provider_selection<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<RetainedProviderSelection, RecordError> {
    input.record(|input| {
        let subject = match u8::read(input)? {
            0 => RetainedProviderSubject::Declaration {
                declaration: read_retained_declaration(input)?,
                identity: Box::<str>::read(input)?,
                application: read_option_with(input, read_retained_product_application)?,
            },
            1 => {
                let canonical_path = Box::<str>::read(input)?;
                let coordinates = read_vec_with(input, |input| {
                    input.record(|input| {
                        Ok(RetainedOperatorCoordinate {
                            declaration: read_retained_declaration(input)?,
                            requirement_identity: Box::<str>::read(input)?,
                            static_parameter_count: usize::read(input)?,
                        })
                    })
                })?;
                RetainedProviderSubject::OperatorFamily(
                    RetainedOperatorFamily::new(canonical_path, coordinates)
                        .map_err(|reason| input.error(reason))?,
                )
            }
            _ => return Err(input.error("unknown RetainedProviderSubject variant")),
        };
        Ok(RetainedProviderSelection {
            subject,
            provider: read_retained_declaration(input)?,
            record_constants: read_vec_with(input, read_retained_declaration)?,
            provider_identity: Box::<str>::read(input)?,
            provider_application: read_option_with(input, read_retained_product_application)?,
            target: Option::<ProductTarget>::read(input)?,
            composition_mode: CompositionMode::read(input)?,
            origin: read_build_selection_origin(input)?,
        })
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

pub fn read_native_binding_producer<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<NativeBindingProducer, RecordError> {
    input.record(|input| {
        Ok(NativeBindingProducer {
            package: PackageKeyIdentity::read(input)?,
            declaration_path: std::sync::Arc::<str>::read(input)?,
            callable_identity: std::sync::Arc::<str>::read(input)?,
        })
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

fn read_native_binding_source<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<NativeBindingSource, RecordError> {
    input.record(|input| {
        Ok(NativeBindingSource {
            producer: read_native_binding_producer(input)?,
            requirement_path: Box::<str>::read(input)?,
            source_occurrence_digest: <[u8; 32]>::read(input)?,
            resolution_stratum: SourceResolutionStratum::read(input)?,
        })
    })
}

fn write_captured_native_declaration(
    decl: &CapturedNativeDeclaration,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        write_option_with(
            decl.application.as_ref(),
            output,
            write_retained_product_application,
        )?;
        write_native_binding_source(&decl.source, output)?;
        write_retained_declaration(&decl.requirement, output)?;
        decl.requirement_identity.write(output)?;
        decl.service_declaration.write(output)?;
        decl.dependency_alias.write(output)
    })
}

fn read_captured_native_declaration<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<CapturedNativeDeclaration, RecordError> {
    input.record(|input| {
        Ok(CapturedNativeDeclaration {
            application: read_option_with(input, read_retained_product_application)?,
            source: read_native_binding_source(input)?,
            requirement: read_retained_declaration(input)?,
            requirement_identity: Box::<str>::read(input)?,
            service_declaration: <[u8; 32]>::read(input)?,
            dependency_alias: Option::<Box<str>>::read(input)?,
        })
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

fn read_captured_native_intent<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<CapturedNativeIntent, RecordError> {
    input.record(|input| {
        Ok(CapturedNativeIntent {
            declaration: u32::read(input)?,
            target: ProductTarget::read(input)?,
            locator: semantic_vocabulary::NativeBindingLocator::read(input)?,
        })
    })
}

pub fn write_evaluated_build_settings(
    settings: &EvaluatedBuildSettings,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        // @Volatile: Tag bytes 0/1/2 must stay in sync with `read_evaluated_build_settings`.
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

pub fn read_evaluated_build_settings<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<EvaluatedBuildSettings, RecordError> {
    input.record(|input| {
        let application_intent = match u8::read(input)? {
            0 => None,
            1 => Some(HostedApplicationIntent::Console),
            2 => Some(HostedApplicationIntent::Gui),
            _ => return Err(input.error("unknown HostedApplicationIntent variant")),
        };
        let application_identifier = Option::<String>::read(input)?
            .map(|text| {
                ApplicationIdentifier::new(text.as_bytes()).map_err(|reason| input.error(reason))
            })
            .transpose()?;
        let subsystem = u16::read(input)?;
        let opt_names = read_vec_with(input, String::read)?;
        let opts = opt_names
            .iter()
            .map(|name| {
                Optimization::from_build_case_name(name)
                    .ok_or_else(|| input.error("unknown Optimization name"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let optimizations =
            OptimizationSelections::new(opts).map_err(|_| input.error("duplicate Optimization"))?;
        let x86_deployment_claim = X86DeploymentClaim::read(input)?;
        let cpu_features = Vec::<crate::normalized_build_settings::CpuFeatureRow>::read(input)?;
        for (index, row) in cpu_features.iter().enumerate() {
            if cpu_features[..index]
                .iter()
                .any(|prior| prior.profile == row.profile)
            {
                return Err(input.error("duplicate CpuFeatureRow target profile"));
            }
            row.policies(x86_deployment_claim)
                .map_err(|reason| input.error(reason))?;
        }
        let interpreter_rows = read_vec_with(input, |input| {
            input.record(|input| {
                let target = TargetProfile::read(input)?;
                let path = Vec::<u8>::read(input)?;
                target::normalize_elf_interpreter_plan(path, target)
                    .map_err(|_| input.error("invalid NormalizedElfInterpreterPlan"))
            })
        })?;
        let mut elf_interpreters = ElfInterpreterSelections::default();
        for row in interpreter_rows {
            if elf_interpreters.explicit(row.target()).is_some() {
                return Err(input.error("duplicate NormalizedElfInterpreterPlan target"));
            }
            elf_interpreters.set_explicit(row);
        }
        let tests_disabled = bool::read(input)?;
        let proof_index_expansion_terms = u64::read(input)?;
        if proof_index_expansion_terms == 0 {
            return Err(input.error("proof_index_expansion_terms must be positive"));
        }
        Ok(EvaluatedBuildSettings {
            application_intent,
            application_identifier,
            subsystem,
            optimizations,
            x86_deployment_claim,
            cpu_features,
            elf_interpreters,
            tests_disabled,
            proof_index_expansion_terms,
        })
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

pub fn read_build_handoff<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<PackageBuildHandoff, RecordError> {
    input.record(|input| {
        let package = PackageKeyIdentity::read(input)?;
        let purpose = crate::build_declarations::DependencyPurpose::read(input)?;
        let target = TargetProfile::read(input)?;
        let build_execution_profile = Option::<TargetProfile>::read(input)?;
        let dependency_closure = PackageDependencyClosure::read(input)?;
        let source_consumption_commitment = read_commitment(input)?;
        let sources = Vec::<PackageGeneratedSource>::read(input)?;
        let selections = read_vec_with(input, read_retained_provider_selection)?;
        let selection_observation = Option::<[u8; 32]>::read(input)?;
        let declarations = read_vec_with(input, read_captured_native_declaration)?;
        let intents = read_vec_with(input, read_captured_native_intent)?;
        let evaluation = Option::<Arc<NativeBuildEvaluation>>::read(input)?;
        let enabled_unsafe_atoms = UnsafeAtomSet::read(input)?;
        let deferred_services = read_vec_with(input, |input| {
            input.record(|input| {
                let path = Box::<str>::read(input)?;
                let declaration = <[u8; 32]>::read(input)?;
                Ok((path, declaration))
            })
        })?;
        let handoff = PackageBuildHandoff::from_source_consumption(
            package,
            purpose,
            target,
            build_execution_profile,
            dependency_closure,
            source_consumption_commitment,
            sources,
        )
        .with_retained_provider_selections(selections, selection_observation)
        .map_err(|reason| input.error(reason))?
        .with_native_binding_outputs(declarations, intents, evaluation)
        .map_err(|reason| input.error(reason))?
        .with_enabled_unsafe_atoms(enabled_unsafe_atoms)
        .with_deferred_services(deferred_services);
        Ok(handoff)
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

pub fn read_compilation_inputs<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<PackageCompilationInputs, RecordError> {
    input.record(|input| {
        let source = Arc::<PackageCompilationSourceInputs>::read(input)?;
        let purpose = crate::build_declarations::DependencyPurpose::read(input)?;
        let handoff_entries = read_vec_with(input, |input| {
            input.record(|input| {
                let key = <(
                    PackageKeyIdentity,
                    crate::build_declarations::DependencyPurpose,
                )>::read(input)?;
                let handoff = read_build_handoff(input)?;
                Ok((key, handoff))
            })
        })?;
        let mut dependency_build_handoffs: Vec<(
            (
                PackageKeyIdentity,
                crate::build_declarations::DependencyPurpose,
            ),
            PackageBuildHandoff,
        )> = Vec::with_capacity(handoff_entries.len());
        for (key, handoff) in handoff_entries {
            if (handoff.package(), handoff.purpose()) != key {
                return Err(input.error("dependency build handoff key mismatch"));
            }
            if dependency_build_handoffs
                .last()
                .is_some_and(|(last, _)| *last < key)
                || dependency_build_handoffs.is_empty()
            {
                dependency_build_handoffs.push((key, handoff));
            } else {
                match super::search_sorted_by(&dependency_build_handoffs, |(existing, _)| {
                    existing.cmp(&key)
                }) {
                    Ok(_) => return Err(input.error("duplicate map key")),
                    Err(index) => dependency_build_handoffs.insert(index, (key, handoff)),
                }
            }
        }
        let binding_count = input.sequence::<(
            crate::AcceptedSemanticBindingRole,
            crate::AcceptedSemanticBinding,
        )>()?;
        let mut accepted_semantic_bindings = Vec::with_capacity(binding_count);
        for _ in 0..binding_count {
            let role = crate::AcceptedSemanticBindingRole::read(input)?;
            let binding = crate::AcceptedSemanticBinding::read(input)?;
            if binding.role() != role {
                return Err(input.error("accepted semantic binding role mismatch"));
            }
            if accepted_semantic_bindings
                .last()
                .is_some_and(|(last, _)| *last < role)
                || accepted_semantic_bindings.is_empty()
            {
                accepted_semantic_bindings.push((role, binding));
            } else {
                match super::search_sorted_by(&accepted_semantic_bindings, |(existing, _)| {
                    existing.cmp(&role)
                }) {
                    Ok(_) => return Err(input.error("duplicate map key")),
                    Err(index) => accepted_semantic_bindings.insert(index, (role, binding)),
                }
            }
        }
        let description_count =
            input.sequence::<(PackageKeyIdentity, crate::IndependentComponentDescription)>()?;
        let mut independent_component_descriptions = Vec::with_capacity(description_count);
        for _ in 0..description_count {
            let package = PackageKeyIdentity::read(input)?;
            let description = crate::IndependentComponentDescription::read(input)?;
            if description.package() != package {
                return Err(input.error("independent component description package mismatch"));
            }
            if independent_component_descriptions
                .last()
                .is_none_or(|(last, _)| *last < package)
            {
                independent_component_descriptions.push((package, description));
            } else {
                match super::search_sorted_by(
                    &independent_component_descriptions,
                    |(existing, _)| existing.cmp(&package),
                ) {
                    Ok(_) => return Err(input.error("duplicate map key")),
                    Err(index) => {
                        independent_component_descriptions.insert(index, (package, description));
                    }
                }
            }
        }
        let target = PackageCompilationTargetInputs {
            purpose,
            dependency_build_handoffs,
            accepted_semantic_bindings,
            independent_component_descriptions,
        };
        PackageCompilationInputs::from_parts(source, target)
            .map_err(|_| input.error("invalid restored PackageCompilationInputs"))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::normalized_build_settings::CpuFeatureRow;
    use record_storage::RecordLimits;

    fn encode_settings(settings: &EvaluatedBuildSettings) -> Vec<u8> {
        let mut writer = RecordWriter::new(RecordLimits::default());
        write_evaluated_build_settings(settings, &mut writer).unwrap();
        writer.finish()
    }

    fn decode_settings(bytes: &[u8]) -> Result<EvaluatedBuildSettings, RecordError> {
        let mut reader = RecordReader::<()>::new(bytes, RecordLimits::default())?;
        let settings = read_evaluated_build_settings(&mut reader)?;
        reader.finish()?;
        Ok(settings)
    }

    #[test]
    fn evaluated_build_settings_decode_rejects_zero_proof_terms_and_duplicate_target_rows() {
        let mut valid = EvaluatedBuildSettings::default();
        valid.cpu_features.push(CpuFeatureRow {
            profile: TargetProfile::LinuxX64,
            features: Vec::new(),
        });
        valid.elf_interpreters.set_explicit(
            target::normalize_elf_interpreter_plan(
                b"/lib64/ld-linux-x86-64.so.2".to_vec(),
                TargetProfile::LinuxX64,
            )
            .unwrap(),
        );
        let valid_bytes = encode_settings(&valid);
        assert_eq!(decode_settings(&valid_bytes).unwrap(), valid);

        // Zero proof_index_expansion_terms must be rejected on decode.
        let zero_proof = EvaluatedBuildSettings {
            proof_index_expansion_terms: 0,
            ..valid.clone()
        };
        assert!(decode_settings(&encode_settings(&zero_proof)).is_err());

        // Duplicate CpuFeatureRow for the same TargetProfile must be rejected.
        let mut dup_cpu = valid.clone();
        dup_cpu.cpu_features.push(CpuFeatureRow {
            profile: TargetProfile::LinuxX64,
            features: Vec::new(),
        });
        assert!(decode_settings(&encode_settings(&dup_cpu)).is_err());

        // Duplicate ELF interpreter rows for the same TargetProfile must be rejected.
        let mut writer = RecordWriter::new(RecordLimits::default());
        writer
            .record(|output| {
                1u8.write(output)?;
                None::<String>.write(output)?;
                valid.subsystem.write(output)?;
                write_slice_with(valid.optimizations.as_slice(), output, |opt, output| {
                    opt.build_case_name().to_owned().write(output)
                })?;
                valid.x86_deployment_claim.write(output)?;
                valid.cpu_features.write(output)?;
                let dup_plans = [
                    (TargetProfile::LinuxX64, b"/lib64/ld-a.so".to_vec()),
                    (TargetProfile::LinuxX64, b"/lib64/ld-b.so".to_vec()),
                ];
                write_slice_with(&dup_plans, output, |(target, path), output| {
                    output.record(|output| {
                        target.write(output)?;
                        path.write(output)
                    })
                })?;
                valid.tests_disabled.write(output)?;
                valid.proof_index_expansion_terms.write(output)
            })
            .unwrap();
        assert!(decode_settings(&writer.finish()).is_err());
    }

    #[test]
    fn compilation_inputs_decode_rejects_duplicate_handoffs_and_key_mismatches() {
        use crate::{
            AcceptedSemanticBinding, AcceptedSemanticBindingRole, BuildDeclarationKind,
            PackageDependencyBinding, PackageSourceBinding, build_declarations::DependencyPurpose,
        };
        use build_providers::plans::ServiceSchemaDigest;

        let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
            "bundled-record-decode",
            false,
        )
        .unwrap();
        let root_dir = temporary.path().join("root");
        let dep_dir = temporary.path().join("dep");
        std::fs::create_dir(&root_dir).unwrap();
        std::fs::create_dir(&dep_dir).unwrap();

        let root_pkg = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let dep_pkg = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let other_pkg = PackageKeyIdentity::from_digest([3; 32]).unwrap();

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
        base = base
            .with_accepted_semantic_bindings(vec![binding.clone()])
            .unwrap();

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
            .with_complete_dependency_build_handoffs(vec![dep_handoff.clone()])
            .unwrap();

        let mut valid_writer = RecordWriter::new(RecordLimits::default());
        write_compilation_inputs(&base, &mut valid_writer).unwrap();
        let valid_bytes = valid_writer.finish();
        let mut valid_reader =
            RecordReader::<()>::new(&valid_bytes, RecordLimits::default()).unwrap();
        let roundtripped = read_compilation_inputs(&mut valid_reader).unwrap();
        valid_reader.finish().unwrap();
        assert_eq!(roundtripped, base);

        let encode_forged =
            |handoffs: &[((PackageKeyIdentity, DependencyPurpose), PackageBuildHandoff)],
             bindings: &[(AcceptedSemanticBindingRole, AcceptedSemanticBinding)]| {
                let mut writer = RecordWriter::new(RecordLimits::default());
                writer
                    .record(|output| {
                        base.source.write(output)?;
                        base.target.purpose.write(output)?;
                        write_slice_with(handoffs, output, |(key, handoff), output| {
                            output.record(|output| {
                                key.write(output)?;
                                write_build_handoff(handoff, output)
                            })
                        })?;
                        output.sequence(bindings.len())?;
                        for (role, item) in bindings {
                            role.write(output)?;
                            item.write(output)?;
                        }
                        output.sequence(0)?;
                        Ok(())
                    })
                    .unwrap();
                writer.finish()
            };

        let decode_inputs = |bytes: &[u8]| {
            let mut reader = RecordReader::<()>::new(bytes, RecordLimits::default())?;
            let decoded = read_compilation_inputs(&mut reader)?;
            reader.finish()?;
            Ok::<_, RecordError>(decoded)
        };

        // Duplicate handoff key must be rejected instead of silently overwritten.
        let dup_handoff_bytes = encode_forged(
            &[
                ((dep_pkg, DependencyPurpose::Product), dep_handoff.clone()),
                ((dep_pkg, DependencyPurpose::Product), dep_handoff.clone()),
            ],
            &[(
                AcceptedSemanticBindingRole::TimeHostService,
                binding.clone(),
            )],
        );
        assert!(decode_inputs(&dup_handoff_bytes).is_err());

        // Mismatched handoff key (wire key != handoff package/purpose) must be rejected.
        let mismatched_handoff_bytes = encode_forged(
            &[((other_pkg, DependencyPurpose::Product), dep_handoff.clone())],
            &[(
                AcceptedSemanticBindingRole::TimeHostService,
                binding.clone(),
            )],
        );
        assert!(decode_inputs(&mismatched_handoff_bytes).is_err());

        // Mismatched accepted semantic binding role key must be rejected.
        let mismatched_binding_bytes = encode_forged(
            &[((dep_pkg, DependencyPurpose::Product), dep_handoff)],
            &[(AcceptedSemanticBindingRole::FilesystemHostService, binding)],
        );
        assert!(decode_inputs(&mismatched_binding_bytes).is_err());
    }
}
