//! Independently replay object custody, bytes, geometry and settlements.
//!
//! Every read checks the object against its current producer chain: the
//! resolved machine program, its contracts and the facts the driver carried.
//! Comparing the object with what stages 02 and 04 lowered belongs to the
//! `TargetOperationCorrespondence` validator in published-object verification,
//! which reads the outputs a compile retains only when it requested an audit
//! (wiki/spec/build/command_line.md "Independent stage validators").

// `validate_available` is the audit entry point for an `ObjectArtifact`. When
// a `FragmentReplay` is attached (`validate_function_fragment_object_artifact`),
// we verify same-text custody and—for uncomposed single-object artifacts—run
// `validate_original` to re-check privileged termination, deployment profile,
// publication identity, call origins, foreign call plans, and temporary-stack
// peaks directly against the retained original instructions.
//
// `validate_current` then checks physical-entry binding, delegates composed
// private-object artifacts to `private_object_composition::validate_composition`,
// and for single-object artifacts verifies carried stack facts and re-derives
// sections, pools, image-data selections, port effects, semantic attributions,
// stack envelopes (`stack::validate`), structural parameters/calls, and
// boundary settlements against `artifact.emission_input`.

mod stack;

use super::{Error, attribution, host, source};
use crate::ObjectArtifact;

pub(crate) fn validate_available(artifact: &ObjectArtifact) -> Result<(), Error> {
    if let Some(replay) = &artifact.fragment_replay {
        validate_function_fragment_object_artifact(replay, artifact)
    } else {
        validate_current(artifact)
    }
}

pub(crate) fn validate_function_fragment_object_artifact(
    replay: &super::replay::FragmentReplay,
    artifact: &ObjectArtifact,
) -> Result<(), Error> {
    let source = replay.fragment_source();
    if !source
        .publication()
        .same_text(artifact.emission_input.publication())
    {
        return Err(Error::Mismatch("composition source custody changed"));
    }
    if artifact.composition_source.is_none() && artifact.private_functions.is_empty() {
        validate_original(replay, artifact)?;
    }
    validate_current(artifact)
}

fn validate_current(artifact: &ObjectArtifact) -> Result<(), Error> {
    crate::entries::physical_entry::validate_binding(artifact).map_err(Error::PhysicalEntry)?;
    if artifact.composition_source.is_some() {
        crate::object::private_object_composition::validate_composition(artifact)?;
        if let Some(binding) = artifact.hosted_receiver_binding() {
            crate::entries::hosted_receiver::validate_binding(artifact, binding)
                .map_err(|_| Error::Mismatch("composed hosted receiver binding differs"))?;
        }
        return Ok(());
    }
    if !artifact.private_functions.is_empty() {
        return Err(Error::Mismatch(
            "private object composition source was not retained (ReplayUnavailable)",
        ));
    }
    if !crate::object_artifact::stack_demand::validate_carried_stack_facts(artifact) {
        return Err(Error::Mismatch(
            "carried physical stack facts differ from the emitted call graph",
        ));
    }
    validate(&artifact.emission_input, artifact)
}

fn validate_original(
    replay: &crate::FragmentReplay,
    artifact: &ObjectArtifact,
) -> Result<(), Error> {
    let source = replay.fragment_source();
    if artifact.emission_input.as_ref()
        != &crate::object_input::ObjectEmissionInput::from_issued(
            source.publication(),
            source.shared_sections(),
        )
    {
        return Err(Error::Mismatch(
            "body readback records differ from retained original",
        ));
    }
    installation_admission::selected::verify_privileged_termination(
        source.installation_authority().installed_entry_execution(),
        &replay
            .original_encoding()
            .ok_or(Error::Mismatch(
                "original physical instructions were not retained (ReplayUnavailable)",
            ))?
            .physical,
    )?;
    if source.emission_facts().physical.termination.is_err() {
        return Err(Error::Mismatch(
            "privileged termination obligation differs from original",
        ));
    }
    if artifact.profile != source.emission_facts().physical.contracts.profile() {
        return Err(Error::Mismatch("object deployment profile changed"));
    }
    if artifact.publication() != &source.publication() {
        return Err(Error::Mismatch(
            "current object publication differs from retained original",
        ));
    }
    // The fixed-frame audit reconstructs these projections from retained instructions
    // and replays stage 14's object construction. An object readback checks its
    // current, immutable publication against the carried facts.
    if artifact.call_origins() != &source.emission_facts().physical.calls {
        return Err(Error::Mismatch(
            "object call origins differ from retained publication",
        ));
    }
    if source.emission_facts().physical.foreign_calls.as_ref().ok()
        != Some(&artifact.foreign_call_plans)
    {
        return Err(Error::Mismatch(
            "object foreign call plans differ from retained publication",
        ));
    }
    if source::replayed_temporary_stack_bytes_by_function(replay)?.as_slice()
        != source::temporary_stack_bytes_by_function(&artifact.emission_input)?.as_ref()
    {
        return Err(Error::Mismatch(
            "temporary stack plan differs from retained instructions",
        ));
    }
    Ok(())
}

fn validate(
    source: &crate::object_input::ObjectEmissionInput,
    artifact: &ObjectArtifact,
) -> Result<(), Error> {
    source
        .termination
        .as_ref()
        .map_err(|detail| Error::PhysicalSourceObservation(detail.clone()))?;
    if artifact.profile != source::profile(source)
        || artifact.emission_input.as_ref() != source
        || source.emission_facts().physical.foreign_calls.as_ref().ok()
            != Some(&artifact.foreign_call_plans)
    {
        return Err(Error::Mismatch(
            "object differs from its current publication input",
        ));
    }
    let sections = source.sections();
    fn arc_eq<T: ?Sized + PartialEq>(left: &std::sync::Arc<T>, right: &std::sync::Arc<T>) -> bool {
        std::sync::Arc::ptr_eq(left, right) || **left == **right
    }
    fn opt_arc_eq<T: PartialEq>(
        left: &Option<std::sync::Arc<T>>,
        right: &Option<std::sync::Arc<T>>,
    ) -> bool {
        match (left, right) {
            (Some(left), Some(right)) => arc_eq(left, right),
            (None, None) => true,
            _ => false,
        }
    }
    if !artifact.private_functions.is_empty()
        || !arc_eq(&artifact.object, &sections.object)
        || !arc_eq(&artifact.relocations, &sections.relocations)
        || !arc_eq(&artifact.text_bytes, &sections.text_bytes)
        || !arc_eq(&artifact.data_bytes, &sections.data_bytes)
        || !arc_eq(&artifact.foreign_calls, &sections.foreign_calls)
        || artifact.retained_entry_storage != sections.retained_entry_storage
        || !opt_arc_eq(&artifact.byte_literal_pool, &sections.byte_literal_pool)
        || !opt_arc_eq(
            &artifact.code_descriptor_pool,
            &sections.code_descriptor_pool,
        )
        || !opt_arc_eq(
            &artifact.native_code_layout_pool,
            &sections.native_code_layout_pool,
        )
    {
        return Err(Error::Mismatch(
            "shared object sections differ from stage 14 publication",
        ));
    }
    let text = source.text_section();
    let image_data = super::image_data::ObjectImageData::prepare(source)?;
    if image_data != artifact.image_data {
        return Err(Error::Mismatch(
            "object image data differs from its retained physical source",
        ));
    }
    super::code_descriptors::validate_selections(artifact, image_data.selections.as_ref())?;
    super::native_code_layouts::validate_selections(artifact, image_data.selections.as_ref())?;
    let facts_index = source::function_facts_index(source);
    let rosters = source::FunctionRosters::build(source);
    if artifact.psi != text.psi
        || artifact.target != text.target
        || artifact.compiled_root_entry() != text.semantic_entry
        || artifact.object.target != text.target
        || artifact.relocations.target != text.target
        || &*artifact.port_effects != super::port_effects::produce(source, &rosters)?.as_slice()
        || artifact.functions.len() != text.functions.len()
        || artifact.functions.len() != sections.functions.len()
    {
        return Err(Error::Mismatch(
            "shared object root or unsupported effect roster changed",
        ));
    }
    let temporary_stack_bytes = if text.functions.is_empty() {
        Vec::new()
    } else {
        let replayed = source::decoded_temporary_stack_bytes_by_function(source)?;
        if replayed.as_slice() != source::temporary_stack_bytes_by_function(source)?.as_ref() {
            return Err(Error::Mismatch(
                "temporary stack plan differs from independently decoded instruction effects",
            ));
        }
        replayed
    };
    let frame_index = source::frame_index(source);
    let internal_calls = source::InternalCallIndex::build(source);
    let mut rows_scratch = Vec::new();
    let mut attribution_cursor = 0usize;
    for ((placed, function), expected_location) in text
        .functions
        .iter()
        .zip(artifact.functions.iter())
        .zip(sections.functions.iter())
    {
        let original_machine = source
            .emission_facts()
            .physical
            .contracts
            .original_machine(placed.machine);
        let abstracted = facts_index.unique(
            original_machine,
            "shared function has no unique current source",
        )?;
        let abi = source::function_abi(source, placed.machine)?;
        let fragment = rosters
            .fragment(placed.machine)
            .ok_or(Error::Mismatch("missing current fragment"))?;
        let attachment = fragment.attachment;
        let provenance = &fragment.provenance;
        let offset = expected_location.text_offset;
        let length = expected_location.byte_count;
        let parameter_abi_matches = |published: Option<(
            &calling_conventions::CallPlan,
            &[target_vocabulary::ScalarAbiValue],
            &[target_vocabulary::TargetStructuralParameter],
        )>| match (&function.parameter_abi, published) {
            (None, None) => true,
            (Some(actual), Some((call_plan, parameters, _))) => {
                actual.call_plan == *call_plan && actual.parameters == parameters
            }
            _ => false,
        };
        if function.location != *expected_location
            || function.machine != placed.machine
            || function.attachment != attachment
            || function.provenance != *provenance
            || function.scalar_abi != abi.scalar
            || function.mixed_structural_scalar_abi != abi.mixed_structural_scalar
            || !parameter_abi_matches(abi.parameter_abi())
        {
            return Err(Error::Mismatch(
                "shared object function or symbol differs from current data",
            ));
        }
        let start = attribution_cursor;
        while let Some(row) = artifact.semantic_code_attribution.get(attribution_cursor) {
            if row.machine != placed.machine {
                break;
            }
            if offset.checked_add(row.attribution.code_offset) != Some(row.text_offset)
                || row
                    .attribution
                    .code_offset
                    .checked_add(row.attribution.byte_count)
                    .is_none_or(|end| end > length)
            {
                return Err(Error::Mismatch(
                    "shared attribution is outside its function",
                ));
            }
            attribution_cursor += 1;
        }
        rows_scratch.clear();
        rows_scratch.extend(
            artifact.semantic_code_attribution[start..attribution_cursor]
                .iter()
                .map(|row| row.attribution),
        );
        {
            let unit = matches!(
                abstracted.result,
                operation_operands::values::AbstractFunctionResult::Unit
            );
            let frame = Some(frame_index.unique(
                placed.machine,
                "shared frame has no unique function geometry",
            )?);
            let calls = source::stack_calls_indexed(
                source,
                &rosters,
                placed.machine,
                source::callable_invocations(source)?,
                &internal_calls,
            )?;
            stack::validate(
                unit,
                (
                    frame.map_or(0, |frame| frame.frame_size_bytes),
                    frame.map_or(16, |frame| frame.abi_stack_alignment_bytes),
                    frame.is_some_and(|frame| frame.contains_call),
                ),
                text.target.architecture,
                temporary_stack_bytes
                    [source::temporary_stack_index(&temporary_stack_bytes, placed.machine)?]
                .byte_count,
                &calls,
                function.unit_stack,
                function.scalar_stack,
                &function.unit_call_stacks,
                &function.scalar_call_stacks,
            )?;
            let ordinary_rows = super::structural::validate_settlement_attributions(
                source,
                &rosters,
                placed.machine,
                &rows_scratch,
            )?;
            attribution::validate_current(
                fragment,
                source::publication_function(source, placed.machine)?,
                &ordinary_rows,
            )?;
            super::structural::validate_function(
                &rosters,
                function,
                &rows_scratch,
                artifact.fragment_replay.is_some() || cfg!(test),
            )?;
        }
    }
    if attribution_cursor != artifact.semantic_code_attribution.len() {
        return Err(Error::Mismatch(
            "shared object retains a foreign semantic attribution",
        ));
    }
    super::structural::validate_settlements(source, &rosters, &artifact.boundary_settlements)?;
    if let Some(binding) = artifact.hosted_receiver_binding() {
        crate::entries::hosted_receiver::validate_binding(artifact, binding)
            .map_err(|_| Error::Mismatch("hosted receiver binding differs from replayed object"))?;
    }
    Ok(())
}
