#![deny(clippy::wildcard_enum_match_arm)]
// We admit receiver-supplied private entry RAM bytes against an artifact's exact
// borrowed entry row and admitted target layout before either execution path
// (interpreter or native) can consume the memory.
//
// `admit_private_entry_ram` verifies four invariants in order:
//   1. The `PrivateEntryRamRecipe` names an exact `SharedBorrow` or `MutableBorrow`
//      row in `access_view_inputs` for the requested entry machine, with no
//      qualifications and non-linear multiplicity.
//   2. The admitted target geometry supplies a placed `access_view_plan` and
//      `AccessRamCorrespondence` whose base congruence admits offset 0 and whose
//      nonempty byte extent (`1..=65536`) matches `recipe.contents.len()`.
//   3. `initialize_record` decodes every plain scalar field against the artifact's
//      `ClosedTypeCatalog` (checking non-overlapping byte spans, canonical boolean
//      bytes, whole-byte integer widths, range/refinement literals, and zeroed
//      padding bytes across a 64-byte-word bitset).
//   4. Any field writable through the access plan (`changing`) cannot require
//      field-level evidence or participate in `schema.requires`, because future raw
//      writes could break an invariant that only held on the initial bytes.
//
// Scope boundary: this crate admits plain no-code-cleanup scalar records only; it
// does not establish linear custody, domain qualifications, erased fields, or
// declaration predicates.
//
// Provenance: unit tests for record requirements, integer bounds/refinements,
// mutable-field refusal, identity pairs, and bitset padding live in `tests.rs`.
#![forbid(unsafe_code)]

use semantic_vocabulary::{
    ClosedScalarType, IntegerSign, IntegerValue, ScalarTerm, ScalarType, StructuralTypeId,
};
use terminal_psi::{StructuralFieldType, StructuralPathSegment, StructuralTypeShape};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrivateEntryRamInitialization {
    pub position: u32,
    pub contents: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrivateEntryRamRecipe {
    pub input: terminal_psi::TerminalAccessViewInput,
    pub contents: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedPrivateEntryRamRecipe {
    terminal: terminal_psi::TerminalPsiIdentity,
    layouts: psi_target_layouts::AdmittedTargetLayouts,
    input: terminal_psi::TerminalAccessViewInput,
    parameter: terminal_psi::StructuralParameterDeclaration,
    schema: StructuralTypeId,
    alignment: u64, // `max(schema_alignment, required_base.modulus())`.
    correspondence: terminal_psi::AccessRamCorrespondence,
    contents: Vec<u8>, // Exact initialized bytes (`1..=65536`), with all padding bytes verified zero.
    fields: Vec<PrivateEntryRamScalarInitialization>, // Decoded scalar initializers in field order.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrivateEntryRamScalarInitialization {
    pub field: semantic_vocabulary::StructuralFieldId,
    pub byte_offset: usize,
    pub byte_width: usize,
    pub value: ScalarTerm,
}

pub const OBSERVATION_HEADER_LEN: usize = 84;

impl CheckedPrivateEntryRamRecipe {
    pub const fn terminal(&self) -> terminal_psi::TerminalPsiIdentity {
        self.terminal
    }
    pub fn layouts(&self) -> &psi_target_layouts::AdmittedTargetLayouts {
        &self.layouts
    }
    pub fn target(&self) -> &str {
        self.layouts.target()
    }
    pub fn input(&self) -> &terminal_psi::TerminalAccessViewInput {
        &self.input
    }
    /// The exact entry parameter checked against this access-view row at admission.
    pub fn parameter(&self) -> &terminal_psi::StructuralParameterDeclaration {
        &self.parameter
    }
    pub const fn schema(&self) -> StructuralTypeId {
        self.schema
    }
    pub const fn alignment(&self) -> u64 {
        self.alignment
    }
    pub fn correspondence(&self) -> &terminal_psi::AccessRamCorrespondence {
        &self.correspondence
    }
    pub fn observation_header_bytes(&self) -> [u8; OBSERVATION_HEADER_LEN] {
        let mut header = [0u8; OBSERVATION_HEADER_LEN];
        header[0..8].copy_from_slice(b"OMEGARAM");
        header[8..40].copy_from_slice(self.terminal.program_fingerprint.as_bytes());
        header[40..72].copy_from_slice(&self.input.placement_commitment);
        header[72..76].copy_from_slice(&self.input.position.to_le_bytes());
        header[76..80].copy_from_slice(&self.input.runtime_position.to_le_bytes());
        header[80..84].copy_from_slice(&(self.contents.len() as u32).to_le_bytes());
        header
    }

    pub fn observation_header(&self) -> Vec<u8> {
        self.observation_header_bytes().to_vec()
    }

    pub fn fields(&self) -> &[PrivateEntryRamScalarInitialization] {
        &self.fields
    }
    pub fn contents(&self) -> &[u8] {
        &self.contents
    }
}

pub fn private_entry_ram_identity_pair(
    module: &terminal_psi::TerminalModule,
    index: usize,
) -> Option<(u64, u64)> {
    let maximum = module
        .machines
        .iter()
        .flat_map(|machine| machine.structural_places.iter())
        .map(|place| place.id.get())
        .max()
        .unwrap_or(0)
        .max(1);
    let root = maximum
        .checked_add(1)?
        .checked_add(u64::try_from(index).ok()?.checked_mul(2)?)?;
    Some((root, root.checked_add(1)?))
}

pub fn admit_private_entry_ram(
    artifact: terminal_codec::TerminalArtifactView<'_>,
    layouts: &psi_target_layouts::AdmittedTargetLayouts,
    entry: semantic_vocabulary::MachineId,
    recipe: &PrivateEntryRamRecipe,
) -> Result<CheckedPrivateEntryRamRecipe, String> {
    let module = artifact.module();
    if recipe.input.machine != entry
        || module
            .access
            .access_view_inputs
            .iter()
            .filter(|row| *row == &recipe.input)
            .count()
            != 1
        || !matches!(
            recipe.input.access,
            terminal_psi::StructuralAccess::SharedBorrow
                | terminal_psi::StructuralAccess::MutableBorrow
        )
    {
        return Err("private entry RAM recipe must answer an exact borrowed entry row".into());
    }
    let parameter = terminal_semantics::access_view_input_parameter(module, &recipe.input)
        .map_err(|reason| format!("private entry RAM row has invalid ingress: {reason:?}"))?;
    if !parameter_allows_private_entry_ram(parameter) {
        return Err("private entry RAM does not supply qualifications or linear custody".into());
    }
    if !layouts.target_facts().little_endian {
        return Err("private entry RAM requires a little-endian target".into());
    }
    let geometry = layouts
        .geometry(artifact)
        .map_err(|reason| format!("private entry RAM lost selected geometry: {reason:?}"))?;
    let declarations = geometry.declarations().cloned().collect::<Vec<_>>();
    let mut matching_plans = module
        .access
        .access_view_plans
        .iter()
        .filter(|plan| plan.carrier == parameter.structural_type);
    let (Some(plan), None) = (matching_plans.next(), matching_plans.next()) else {
        return Err("private entry RAM has no exact unique placed plan".into());
    };
    let correspondence = terminal_semantics::access_ram_plan_correspondence(
        &declarations,
        &module.access.access_view_plans,
        plan,
        plan.schema,
    )?;
    let (byte_count, schema_alignment) =
        terminal_semantics::reference_storage_layout(declarations.iter(), plan.schema)
            .ok_or("private entry RAM schema has no complete storage")?;
    if !schema_alignment.is_power_of_two() {
        return Err("private entry RAM schema alignment is not a power of two".into());
    }
    if !correspondence.required_base.admits(0) {
        return Err(
            "private entry RAM cannot meet a nonzero base congruence at its original typed root"
                .into(),
        );
    }
    let alignment = schema_alignment.max(correspondence.required_base.modulus());
    if byte_count == 0 || byte_count > 65536 || recipe.contents.len() as u64 != byte_count {
        return Err(
            "private entry RAM requires the complete nonempty bounded schema extent".into(),
        );
    }
    let schema = unique_schema_declaration(&declarations, plan.schema)
        .ok_or("private entry RAM schema declaration is missing or ambiguous")?;
    // A source field stays fixed only if the selected placement precludes
    // every changing transfer on that slot. Its correspondence supplies
    // the field identity used in the original record's requirements.
    let access = plan.placement.access();
    let mut changed_slots = Vec::new();
    for (key, permissions) in access
        .field_descriptors()
        .iter()
        .map(|field| (field.key(), field.permissions()))
        .chain(
            access
                .field_regions()
                .iter()
                .map(|region| (region.key(), region.permissions())),
        )
    {
        let mut atomic_changes = permissions.atomic;
        atomic_changes.load = false;
        if permissions.write || permissions.take || permissions.swap || atomic_changes.any() {
            changed_slots.push(key.slot());
        }
    }
    let changing: Vec<_> = if changed_slots.is_empty() {
        Vec::new()
    } else {
        if changed_slots.len() > 1 {
            if !changed_slots.is_sorted() {
                changed_slots.sort_unstable();
            }
            changed_slots.dedup();
        }
        let mut changing: Vec<_> = correspondence
            .fields
            .iter()
            .filter(|field| sorted_slice_contains(&changed_slots, &field.access_slot))
            .map(|field| field.source_field)
            .collect();
        if changing.len() > 1 {
            if !changing.is_sorted() {
                changing.sort_unstable();
            }
            changing.dedup();
        }
        changing
    };
    let initializers = initialize_record(
        module,
        artifact.closed_module().closed_types(),
        &declarations,
        schema,
        &changing,
        &recipe.contents,
    )?;
    Ok(CheckedPrivateEntryRamRecipe {
        terminal: artifact.identity(),
        layouts: layouts.clone(),
        input: recipe.input.clone(),
        parameter: parameter.clone(),
        schema: plan.schema,
        alignment,
        correspondence,
        contents: recipe.contents.clone(),
        fields: initializers,
    })
}

fn parameter_allows_private_entry_ram(
    parameter: &terminal_psi::StructuralParameterDeclaration,
) -> bool {
    parameter.qualifications.is_empty()
        && parameter.projected_qualifications.is_empty()
        && parameter.additional_input_qualifications.is_empty()
        && parameter.multiplicity != terminal_psi::StructuralMultiplicity::Linear
}

fn unique_schema_declaration(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    schema_id: StructuralTypeId,
) -> Option<&terminal_psi::StructuralTypeDeclaration> {
    let mut matches = declarations
        .iter()
        .filter(|declaration| declaration.id == schema_id);
    match (matches.next(), matches.next()) {
        (Some(declaration), None) => Some(declaration),
        _ => None,
    }
}

fn sorted_slice_contains<T: Ord>(items: &[T], needle: &T) -> bool {
    let Some(first) = items.first() else {
        return false;
    };
    if needle <= first {
        return needle == first;
    }
    let last_index = items.len() - 1;
    let last = &items[last_index];
    if needle >= last {
        return needle == last;
    }
    if last_index <= 1 {
        return false;
    }
    items[1..last_index].binary_search(needle).is_ok()
}

fn field_is_changing(
    changing: &[semantic_vocabulary::StructuralFieldId],
    id: semantic_vocabulary::StructuralFieldId,
) -> bool {
    let Some(first) = changing.first() else {
        return false;
    };
    if let Some(slot) = id
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && changing.get(slot) == Some(&id)
    {
        return true;
    }
    if id <= *first {
        return id == *first;
    }
    let last_index = changing.len() - 1;
    let last = changing[last_index];
    if id >= last {
        return id == last;
    }
    if last_index <= 1 {
        return false;
    }
    changing[1..last_index].binary_search(&id).is_ok()
}

/// Decode the supplied bytes against the selected declaration before its
/// value and the resulting loan become observable.
fn initialize_record(
    module: &terminal_psi::TerminalModule,
    catalog: &terminal_codec::ClosedTypeCatalog,
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    schema: &terminal_psi::StructuralTypeDeclaration,
    changing: &[semantic_vocabulary::StructuralFieldId],
    contents: &[u8],
) -> Result<Vec<PrivateEntryRamScalarInitialization>, String> {
    let StructuralTypeShape::Record { fields, .. } = &schema.shape else {
        return Err("private entry RAM currently constructs plain scalar records".into());
    };
    if !schema.no_code_affine_cleanup
        || schema.owns_linear_claim
        || schema.has_erased_lifetimes
        || schema.nominal_cleanup.is_some()
        || schema.multiplicity == terminal_psi::StructuralMultiplicity::Linear
    {
        return Err("private entry RAM requires checked no-code cleanup custody".into());
    }
    if schema.scalar_restriction.is_some() || schema.quotient_carrier.is_some() {
        return Err("private entry RAM does not establish declaration predicates".into());
    }
    let mut initialized = vec![0u64; contents.len().div_ceil(64)];
    let mut initializers = Vec::with_capacity(fields.len());
    for field in fields {
        let scalar = match &field.field_type {
            StructuralFieldType::Scalar(scalar) => *scalar,
            StructuralFieldType::BoundedInteger(bounds) => {
                ScalarType::Integer(bounds.integer_type())
            }
            StructuralFieldType::RefinedScalar(refinement) => refinement.carrier(),
            StructuralFieldType::Atomic(_)
            | StructuralFieldType::AtomicBoundedInteger(_)
            | StructuralFieldType::IeeeFloat(_)
            | StructuralFieldType::ByteSequence(_)
            | StructuralFieldType::PredicateByteSequence { .. }
            | StructuralFieldType::Structural(_)
            | StructuralFieldType::Erased { .. } => {
                return Err("private entry RAM requires an ordinary scalar field".into());
            }
        };
        if !terminal_semantics::scalar_qualifications::field_qualifications(module, field.id)
            .is_empty()
        {
            return Err(
                "private entry RAM does not establish a declared scalar field domain".into(),
            );
        }
        if field_is_changing(changing, field.id)
            && terminal_semantics::scalar_field_requires_evidence(&field.field_type)
        {
            return Err(
                "a private entry write needs proof that it preserves the field declaration".into(),
            );
        }
        if field.relevance.is_erased() {
            return Err("private entry RAM does not establish erased custody".into());
        }
        let projection = terminal_semantics::reference_storage_projection(
            declarations.iter(),
            schema.id,
            &[StructuralPathSegment::Field(field.identity)],
        )
        .ok_or("private entry RAM field has no scalar storage projection")?;
        let width = terminal_semantics::reference_storage_byte_width(projection.stored_scalar)
            .ok_or("private entry RAM scalar has no complete codec")? as usize;
        let start = usize::try_from(projection.byte_offset)
            .map_err(|_| "private entry RAM field offset overflows")?;
        let end = start
            .checked_add(width)
            .ok_or("private entry RAM field extent overflows")?;
        let bytes = contents
            .get(start..end)
            .ok_or("private entry RAM field lies outside its allocation")?;
        let overlaps = (start..end).any(|bit_position| {
            (initialized[bit_position >> 6] & (1u64 << (bit_position & 63))) != 0
        });
        if overlaps || projection.logical_scalar != scalar {
            return Err(
                "private entry RAM field encoding overlaps or changes its scalar carrier".into(),
            );
        }
        // The recipe decodes storage in this artifact, not an independently
        // chosen host carrier. Retain its exact closed logical and stored
        // descriptors before performing byte-width or sign arithmetic.
        let logical = catalog.scalar(scalar).map_err(|reason| {
            format!("private entry RAM logical scalar is not closed: {reason:?}")
        })?;
        let stored = catalog.scalar(projection.stored_scalar).map_err(|reason| {
            format!("private entry RAM stored scalar is not closed: {reason:?}")
        })?;
        match logical {
            ClosedScalarType::UnsizedBoolean => {
                return Err("private entry RAM cannot store unsized bool".into());
            }
            ClosedScalarType::BooleanBits(carrier) => {
                if bytes.is_empty()
                    || bytes.len() != usize::from(carrier.bytes())
                    || bytes[0] > 1
                    || bytes[1..].iter().any(|byte| *byte != 0)
                {
                    return Err("private entry RAM boolean initialization is not canonical".into());
                }
            }
            ClosedScalarType::Integer(integer) => {
                if integer.is_address() || integer.bits() == 0 || !integer.bits().is_multiple_of(8)
                {
                    return Err(
                        "private entry RAM requires ordinary whole-byte integer fields".into(),
                    );
                }
            }
            ClosedScalarType::IeeeFloat(_) | ClosedScalarType::Callable(_) => {}
        }
        let value = match stored {
            ClosedScalarType::UnsizedBoolean => {
                return Err("private entry RAM cannot store unsized bool".into());
            }
            ClosedScalarType::BooleanBits(stored_carrier) => {
                let ClosedScalarType::BooleanBits(_) = logical else {
                    return Err("private entry RAM codec changes scalar class".into());
                };
                if bytes.is_empty()
                    || bytes.len() != usize::from(stored_carrier.bytes())
                    || bytes[0] > 1
                    || bytes[1..].iter().any(|byte| *byte != 0)
                {
                    return Err("private entry RAM boolean initialization is not canonical".into());
                }
                ScalarTerm::Boolean(bytes[0] == 1)
            }
            ClosedScalarType::Integer(stored)
                if width > 0
                    && width <= 16
                    && !stored.is_address()
                    && stored.bits() > 0
                    && stored.bits().is_multiple_of(8)
                    && usize::from(stored.bits() / 8) == width =>
            {
                let mut encoded = [0u8; 16];
                encoded[..width].copy_from_slice(bytes);
                let bits = u128::from_le_bytes(encoded);
                let integer = match stored.sign() {
                    IntegerSign::Unsigned => IntegerValue::Unsigned(bits),
                    IntegerSign::Signed => IntegerValue::Signed(
                        ((bits << (128 - stored.bits())) as i128) >> (128 - stored.bits()),
                    ),
                };
                let ClosedScalarType::Integer(logical) = logical else {
                    return Err("private entry RAM codec changes scalar class".into());
                };
                if !logical.as_checking().admits(integer) {
                    return Err(
                        "private entry RAM initializer does not inhabit its complete scalar type"
                            .into(),
                    );
                }
                ScalarTerm::Integer {
                    scalar_type: logical.as_checking(),
                    value: integer,
                }
            }
            ClosedScalarType::Integer(_)
            | ClosedScalarType::IeeeFloat(_)
            | ClosedScalarType::Callable(_) => {
                return Err("private entry RAM does not supply this storage codec".into());
            }
        };
        if !terminal_semantics::scalar_field_accepts_literal(&field.field_type, &value) {
            return Err("private entry RAM initializer violates its declaration".into());
        }
        initializers.push(PrivateEntryRamScalarInitialization {
            field: field.id,
            byte_offset: start,
            byte_width: width,
            value,
        });
        for byte_position in start..end {
            initialized[byte_position >> 6] |= 1u64 << (byte_position & 63);
        }
    }
    if initializers.len() > 1 {
        let mut field_ids: Vec<_> = initializers.iter().map(|row| row.field).collect();
        if !field_ids.windows(2).all(|pair| pair[0] < pair[1]) {
            field_ids.sort_unstable();
            if field_ids.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err("private entry RAM record repeats a field identity".into());
            }
        }
    }
    for (word_idx, &word) in initialized.iter().enumerate() {
        if word == u64::MAX {
            continue;
        }
        let base = word_idx << 6;
        let chunk = &contents[base..(base + 64).min(contents.len())];
        for (bit, &byte) in chunk.iter().enumerate() {
            if (word & (1u64 << bit)) == 0 && byte != 0 {
                return Err(
                    "private entry RAM padding must be initialized to canonical zero".into(),
                );
            }
        }
    }
    // The initial bytes prove a fact about this loan only while its inputs
    // stay fixed. The raw accessor's scalar contract cannot preserve a
    // relationship between future writes and another field.
    let mut depends_on_changing_field = false;
    terminal_semantics::structural::decoded_record::check_decoded_record_requirements(
        &schema.requires,
        &mut initializers,
        |field| field.field,
        |field| {
            depends_on_changing_field |= field_is_changing(changing, field.field);
            Some(field.value.clone())
        },
    )
    .map_err(|error| error.reason().to_owned())?;
    if depends_on_changing_field {
        return Err(
            "a private entry write needs proof that it preserves the record requirement".into(),
        );
    }
    Ok(initializers)
}

#[cfg(test)]
mod tests;
