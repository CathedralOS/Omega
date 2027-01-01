// Placed access references over RAM allocations, resident provider storage, and
// borrowed external provider views.
//
// An `AccessReference` pairs a projected presentation value with one of three
// physical `AccessStorage` backings: `Ram` (an owned allocation in an active
// call frame or a `PrivateEntryRamAllocation` materialized at machine entry),
// `Resident` (a live provider-owned allocation whose custody is tracked in
// `provider_storage`), or `External` (a borrowed provider view validated
// against an `AccessResourceCompatibility` profile). Every boundary call
// targeting a `TerminalAccessViewPlan` validates live backing liveness via
// `validate_access_backing` and checks field/region policy via
// `authorize_ram_transfer` before dispatching to `scalar`, `transfer`, or
// resident structure execution. For private entry RAM, `observe_private_entry_ram`
// serializes the final scalar cells back into little-endian bytes only after a
// normal `Unit` return with all loans retired.

// Scope boundary: layout-plan admission, resource-profile compatibility, and
// borrow-polarity authorization live in `access_admission` and
// `storage_access`. This module enforces those admitted plans against live
// interpreter frames and provider descriptors, and refuses structural
// transfers whenever the backing cannot retain resident custody.

// Submodules: `scalar` (scalar read/write/take/swap), `transfer` (structural
// ownership transfers on frame-backed RAM), and `view` (establishing external
// provider views).

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalStructuralValue,
};
use crate::engine::custody::whole_path_discard;
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::{MachineId, PlaceId};
use terminal_psi::{
    Operation, StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralTypeShape,
};

mod scalar;
mod transfer;
pub(crate) mod view;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AccessReference {
    storage: AccessStorage, // Physical backing (frame/entry RAM, resident provider, or external view).
    pub(crate) presentation: TerminalStructuralValue, // Current projected view type seen by the guest.
    pub(crate) access: StructuralAccess, // Borrow authority granted by this reference (SharedBorrow or MutableBorrow).
    pub(crate) selected_field: Option<u32>, // Access slot index once projected into a view plan's field accessor.
    projection: Vec<terminal_psi::StructuralPathSegment>, // Path accumulated beneath `selected_field` inside a region accessor.
    pub(crate) source: TerminalStructuralValue, // Original underlying allocation or provider carrier value.
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AccessStorage {
    Ram {
        correspondence: terminal_semantics::AccessRamCorrespondence,
        home: AccessRamHome,
        byte_offset: u64, // Byte offset of `source` within the root allocation.
    },
    External {
        carrier: semantic_vocabulary::StructuralTypeId,
        owner: StructuralRuntimePlace, // Provider descriptor home checked for liveness on every access.
        binding: crate::storage::provider_storage::ProviderStorageBinding,
        compatibility: access_admission::AccessResourceCompatibility, // Admitted supply compatibility for borrowed external transfers.
    },
}

impl AccessReference {
    fn ram(
        source: &TerminalStructuralValue,
        access: StructuralAccess,
        correspondence: terminal_semantics::AccessRamCorrespondence,
        home: AccessRamHome,
        byte_offset: u64,
    ) -> Self {
        let mut presentation = source.clone();
        presentation.structural_type = correspondence.carrier;
        presentation.qualifications.clear();
        presentation.projected_qualifications.clear();
        Self {
            storage: AccessStorage::Ram {
                correspondence,
                home,
                byte_offset,
            },
            presentation,
            access,
            selected_field: None,
            projection: Vec::new(),
            source: source.clone(),
        }
    }

    fn authorize_ram_transfer(
        &self,
        plan: &terminal_psi::TerminalAccessViewPlan,
        field: &terminal_psi::TerminalAccessFieldPlan,
        kind: terminal_psi::TerminalAccessorKind,
        byte_offset: u64,
        width: u16,
    ) -> Result<(), TerminalInterpretError> {
        use crate::storage_access::AccessAuthorization;
        use access_vocabulary::{
            AccessOperation, ObservationModel, extent_contracts::LoanPolarity,
        };
        use terminal_psi::TerminalAccessorKind;

        let event = match kind {
            TerminalAccessorKind::Read => AccessOperation::Read,
            TerminalAccessorKind::Take => AccessOperation::Take,
            TerminalAccessorKind::Write => AccessOperation::Write,
            TerminalAccessorKind::Swap => AccessOperation::Swap,
        };
        let source_borrow = match self.access {
            StructuralAccess::MutableBorrow => LoanPolarity::Exclusive,
            StructuralAccess::SharedBorrow => LoanPolarity::Shared,
            StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => return Err(malformed()),
        };
        let access = plan.placement.access();
        let key = access
            .plan()
            .entries()
            .get(field.access_slot as usize)
            .ok_or(malformed())?
            .key();
        let authorized = if access.field_region(key).is_some() {
            access.authorize_region_projection(
                key,
                byte_offset,
                width,
                event.receiver_polarity(),
                source_borrow,
                event,
            )
        } else {
            access.authorize(key, event.receiver_polarity(), source_borrow, event)
        }
        .map_err(|reason| TerminalInterpretError::AccessReference(reason.to_string().into()))?;
        let descriptor = authorized.descriptor();
        if descriptor.effect_footprint().byte_offset() != byte_offset
            || descriptor.transfer_width_bits() != width
            || (matches!(
                kind,
                TerminalAccessorKind::Take | TerminalAccessorKind::Swap
            ) && descriptor.observation() != ObservationModel::Stable)
        {
            return Err(malformed());
        }
        Ok(())
    }

    pub(crate) fn carrier(&self) -> semantic_vocabulary::StructuralTypeId {
        match &self.storage {
            AccessStorage::Ram { correspondence, .. } => correspondence.carrier,
            AccessStorage::External { carrier, .. } => *carrier,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AccessRamHome {
    Frame {
        depth: usize, // Call-stack frame depth owning `place`.
        machine: MachineId,
        place: PlaceId,
        allocation: TerminalStructuralValue, // Exact allocation value expected to remain live at `(depth, place)`.
    },
    Scalar(ScalarHome),
    PrivateEntry {
        recipe: psi_entry_memory::CheckedPrivateEntryRamRecipe,
        allocation: TerminalStructuralValue, // Synthetic entry allocation observed on normal Unit return.
    },
}

// A scalar recast borrows a storage endpoint, never a synthetic record.
// Reuse primitive storage to retain the original loan across calls.
#[derive(Clone, PartialEq, Eq)]
struct ScalarHome {
    storage: crate::storage::primitive_storage::PrimitiveStorage,
    scalar: semantic_vocabulary::ScalarType,
    place: PlaceId,
}

impl std::fmt::Debug for ScalarHome {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ScalarHome")
            .field("place", &self.place)
            .field("scalar", &self.scalar)
            .finish_non_exhaustive()
    }
}

pub(crate) struct PrivateEntryRamAllocation {
    pub(crate) recipe: psi_entry_memory::CheckedPrivateEntryRamRecipe, // Checked entry-RAM field layout and initial contents.
    pub(crate) allocation: TerminalStructuralValue, // Live structural identity whose scalar fields hold the mutable entry bytes.
}

impl TerminalExecution<'_> {
    pub(crate) fn retain_returned_access_interpretation(
        &self,
        projected: &mut super::ResolvedStructuralProjection,
        actual: &super::ReferenceReferent,
        referent: semantic_vocabulary::StructuralTypeId,
        access: StructuralAccess,
    ) -> Result<(), TerminalInterpretError> {
        let Some(captured) = &actual.placed else {
            return Ok(());
        };
        self.validate_access_backing(captured)?;
        if projected.placed.is_some() {
            return Ok(());
        }
        if captured.selected_field.is_none()
            && captured.presentation.structural_type == referent
            && captured.carrier() == referent
            && captured.source == actual.view
            && projected.value == captured.source
            && projected.view_tip.is_none()
            && actual.aggregate_view.is_none()
            && super::access_covers(captured.access, access)
        {
            projected.placed = Some(captured.clone());
        }
        Ok(())
    }

    pub(crate) fn validate_access_backing(
        &self,
        captured: &AccessReference,
    ) -> Result<(), TerminalInterpretError> {
        let home = match &captured.storage {
            AccessStorage::Ram { home, .. } => home,
            AccessStorage::External { owner, binding, .. } => {
                return if self.provider_storage.descriptors.get(owner) == Some(binding)
                    && self.is_live_provider_descriptor(owner, binding)
                {
                    Ok(())
                } else {
                    Err(TerminalInterpretError::ContentTransformationMismatch(
                        "resident reference lost its original live owner or backing",
                    ))
                };
            }
        };
        self.validate_ram_home(home)
    }

    fn validate_ram_home(&self, home: &AccessRamHome) -> Result<(), TerminalInterpretError> {
        match home {
            AccessRamHome::Frame {
                depth,
                machine,
                place,
                allocation,
            } => {
                let (actual_machine, values) = crate::storage_primitives::frame_fields!(
                    self,
                    *depth => current_machine, structural_values
                );
                if *actual_machine != *machine || values.get(place) != Some(allocation) {
                    return Err(malformed());
                }
            }
            AccessRamHome::Scalar(home) => {
                let value = self.read_primitive_storage(
                    home.place,
                    home.storage.clone(),
                    home.scalar,
                    home.scalar,
                    false,
                )?;
                if !crate::engine::scalar_operations::terminal_scalar_belongs_to_type(&value) {
                    return Err(malformed());
                }
            }
            AccessRamHome::PrivateEntry { recipe, allocation } => {
                if self.result.is_some()
                    || !self.private_entry_ram.iter().any(|original| {
                        original.recipe == *recipe && original.allocation == *allocation
                    })
                {
                    return Err(malformed());
                }
            }
        }
        Ok(())
    }

    pub(crate) fn establish_private_entry_ram(
        &mut self,
        recipes: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
        establishments: &[terminal_semantics::entry_values::TerminalAccessViewEstablishment],
    ) -> Result<(), TerminalInterpretError> {
        for recipe in recipes {
            if recipe.terminal() != self.program.identity.semantic()
                || recipe.input().machine != self.current_machine
            {
                return Err(malformed());
            }
            let establishment = establishments
                .iter()
                .find(|loan| loan.input == *recipe.input())
                .ok_or(malformed())?;
            if establishment.referent.structural_type != recipe.schema()
                || !establishment.referent.path.is_empty()
                || !establishment.referent.qualifications.is_empty()
                || self.private_entry_ram.iter().any(|original| {
                    original.allocation.opaque_identity == establishment.referent.opaque_identity
                })
            {
                return Err(malformed());
            }
            let allocation = establishment.referent.clone();
            for field in recipe.fields() {
                let value = match field.value {
                    semantic_vocabulary::ScalarTerm::Boolean(value) => {
                        crate::TerminalScalarValue::BooleanBits(
                            value,
                            semantic_vocabulary::BooleanWidth::BYTE,
                        )
                    }
                    semantic_vocabulary::ScalarTerm::Integer { scalar_type, value } => {
                        crate::TerminalScalarValue::Integer { scalar_type, value }
                    }
                    semantic_vocabulary::ScalarTerm::DeclarationApplication { .. }
                    | semantic_vocabulary::ScalarTerm::Application { .. }
                    | semantic_vocabulary::ScalarTerm::StructuralRead { .. }
                    | semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
                    | semantic_vocabulary::ScalarTerm::Value { .. }
                    | semantic_vocabulary::ScalarTerm::BooleanField { .. }
                    | semantic_vocabulary::ScalarTerm::IntegerField { .. }
                    | semantic_vocabulary::ScalarTerm::IeeeFloatField { .. }
                    | semantic_vocabulary::ScalarTerm::ViewExtent { .. }
                    | semantic_vocabulary::ScalarTerm::BooleanNot { .. }
                    | semantic_vocabulary::ScalarTerm::BooleanEqual { .. }
                    | semantic_vocabulary::ScalarTerm::IntegerEqual { .. }
                    | semantic_vocabulary::ScalarTerm::IntegerLessThan { .. }
                    | semantic_vocabulary::ScalarTerm::IntegerLessOrEqual { .. }
                    | semantic_vocabulary::ScalarTerm::IntegerBitwiseAnd { .. }
                    | semantic_vocabulary::ScalarTerm::IntegerBitwiseNot { .. }
                    | semantic_vocabulary::ScalarTerm::IntegerWiden { .. }
                    | semantic_vocabulary::ScalarTerm::IntegerExactCast { .. }
                    | semantic_vocabulary::ScalarTerm::IntegerBitwiseOr { .. }
                    | semantic_vocabulary::ScalarTerm::IntegerBitwiseXor { .. }
                    | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftLeft { .. }
                    | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftRight { .. }
                    | semantic_vocabulary::ScalarTerm::ExactIntegerShiftLeft { .. }
                    | semantic_vocabulary::ScalarTerm::ExactIntegerShiftRight { .. }
                    | semantic_vocabulary::ScalarTerm::ExactIntegerAdd { .. }
                    | semantic_vocabulary::ScalarTerm::ExactIntegerSubtract { .. }
                    | semantic_vocabulary::ScalarTerm::ExactIntegerMultiply { .. }
                    | semantic_vocabulary::ScalarTerm::ExactIntegerDivide { .. }
                    | semantic_vocabulary::ScalarTerm::ExactIntegerRemainder { .. }
                    | semantic_vocabulary::ScalarTerm::WrappingIntegerDivide { .. }
                    | semantic_vocabulary::ScalarTerm::WrappingIntegerRemainder { .. }
                    | semantic_vocabulary::ScalarTerm::SaturatingIntegerDivide { .. }
                    | semantic_vocabulary::ScalarTerm::SaturatingIntegerRemainder { .. }
                    | semantic_vocabulary::ScalarTerm::WrappingIntegerAdd { .. }
                    | semantic_vocabulary::ScalarTerm::SaturatingIntegerAdd { .. }
                    | semantic_vocabulary::ScalarTerm::WrappingIntegerSubtract { .. }
                    | semantic_vocabulary::ScalarTerm::SaturatingIntegerSubtract { .. }
                    | semantic_vocabulary::ScalarTerm::WrappingIntegerMultiply { .. }
                    | semantic_vocabulary::ScalarTerm::SaturatingIntegerMultiply { .. }
                    | semantic_vocabulary::ScalarTerm::ByteSequencePredicate { .. }
                    | semantic_vocabulary::ScalarTerm::WideInteger { .. }
                    | semantic_vocabulary::ScalarTerm::IeeeFloatBits { .. } => {
                        return Err(malformed());
                    }
                };
                if self
                    .structural_scalar_fields
                    .insert(
                        StructuralScalarRuntimeField::member(
                            StructuralRuntimePlace::from(&allocation),
                            field.field,
                        ),
                        value,
                    )?
                    .is_some()
                {
                    return Err(malformed());
                }
            }
            let occurrence = self
                .access_view_occurrences
                .get_mut(recipe.input())
                .ok_or(malformed())?;
            let parameter = terminal_semantics::access_view_input_parameter(
                &self.program.catalogs,
                recipe.input(),
            )
            .map_err(|_| malformed())?;
            let presentation = self.structural_values.require(&parameter.place)?.clone();
            occurrence.ram = Some(AccessReference {
                storage: AccessStorage::Ram {
                    correspondence: recipe.correspondence().clone(),
                    home: AccessRamHome::PrivateEntry {
                        recipe: recipe.clone(),
                        allocation: allocation.clone(),
                    },
                    byte_offset: 0,
                },
                presentation,
                access: recipe.input().access,
                selected_field: None,
                projection: Vec::new(),
                source: allocation.clone(),
            });
            self.private_entry_ram.push(PrivateEntryRamAllocation {
                recipe: recipe.clone(),
                allocation,
            });
        }
        Ok(())
    }

    pub(crate) fn observe_private_entry_ram(
        &self,
    ) -> Result<Vec<(u32, Vec<u8>)>, TerminalInterpretError> {
        if self.private_entry_ram.is_empty() {
            return Ok(Vec::new());
        }
        if self.result != Some(crate::TerminalExecutionResult::Unit) || !self.call_stack.is_empty()
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "private entry RAM observation requires normal Unit return and retired loans",
            ));
        }
        self.private_entry_ram
            .iter()
            .map(|original| {
                let mut bytes = vec![0; original.recipe.contents().len()];
                for field in original.recipe.fields() {
                    let value = self
                        .scalar_field_contents(&StructuralScalarRuntimeField::member(
                            StructuralRuntimePlace::from(&original.allocation),
                            field.field,
                        ))?
                        .ok_or(malformed())?;
                    let bits = match value {
                        crate::TerminalScalarValue::BooleanBits(value, _) => u128::from(value),
                        crate::TerminalScalarValue::Integer {
                            value: semantic_vocabulary::IntegerValue::Unsigned(value),
                            ..
                        } => value,
                        crate::TerminalScalarValue::Integer {
                            value: semantic_vocabulary::IntegerValue::Signed(value),
                            ..
                        } => value as u128,
                        crate::TerminalScalarValue::UnsizedBoolean(_)
                        | crate::TerminalScalarValue::WideInteger { .. }
                        | crate::TerminalScalarValue::IeeeFloat(_)
                        | crate::TerminalScalarValue::Callable { .. }
                        | crate::TerminalScalarValue::HostAddress { .. }
                        | crate::TerminalScalarValue::UndeterminedNaN(_) => return Err(malformed()),
                    };
                    write_private_entry_ram_field_bytes(
                        &mut bytes,
                        field.byte_offset,
                        field.byte_width,
                        bits,
                    )?;
                }
                Ok((original.recipe.input().position, bytes))
            })
            .collect()
    }

    fn capture_access_ram_home(
        &self,
        source: TerminalStructuralValue,
        access: StructuralAccess,
        correspondence: terminal_semantics::AccessRamCorrespondence,
    ) -> Result<AccessReference, TerminalInterpretError> {
        let original = self.original_owned_allocation(&source)?;
        let depth = original.depth;
        let machine = original.machine;
        let place = original.place;
        let allocation = original.value;
        if terminal_semantics::contains_access_carrier(
            &self.program.catalogs,
            allocation.structural_type,
        ) {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "placed RAM original allocation contains placed backing",
            ));
        }
        let path = &source.path[allocation.path.len()..];
        let types = self.structural_types();
        let (size, alignment) =
            terminal_semantics::reference_storage_layout(types, allocation.structural_type)
                .ok_or(malformed())?;
        let region =
            terminal_semantics::reference_storage_region(types, allocation.structural_type, path)
                .ok_or(malformed())?;
        let tip = terminal_semantics::runtime_structural_path_tip(
            types,
            allocation.structural_type,
            path,
        )
        .ok_or(malformed())?;
        if tip.id != correspondence.schema
            || region.scalar.is_some()
            || region.byte_length != correspondence.source_byte_length
            || !region
                .byte_offset
                .checked_add(region.byte_length)
                .is_some_and(|end| end <= size)
            || alignment % correspondence.required_base.modulus() != 0
            || !correspondence.required_base.admits(region.byte_offset)
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "placed RAM source does not meet its captured allocation geometry",
            ));
        }
        let captured = AccessReference::ram(
            &source,
            access,
            correspondence,
            AccessRamHome::Frame {
                depth,
                machine,
                place,
                allocation,
            },
            region.byte_offset,
        );
        let StructuralTypeShape::Record { fields, .. } =
            &self.structural_declaration(source.structural_type)?.shape
        else {
            return Err(malformed());
        };
        for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
            let Some(scalar) = field.field_type.scalar_type() else {
                let root = field.field_type.as_structural().ok_or(malformed())?;
                // Structural access transfers the actual subtree. Its validated layout and
                // source custody supply the backing, without flattening it into scalar cells.
                if let AccessStorage::Ram { correspondence, .. } = &captured.storage
                    && correspondence.fields.iter().any(|source| {
                        source.source_field == field.id
                            && matches!(
                                source.codec,
                                terminal_psi::AccessRamFieldCodec::Structural(_)
                            )
                    })
                {
                    continue;
                }
                let (scalar, count) = self
                    .structural_types()
                    .scalar_array_leaf_shape(root)
                    .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                        "placed RAM initialization requires a supported scalar storage tree",
                    ))?;
                let AccessStorage::Ram {
                    home:
                        AccessRamHome::Frame {
                            depth,
                            machine,
                            place,
                            allocation,
                        },
                    ..
                } = &captured.storage
                else {
                    return Err(malformed());
                };
                let home = crate::storage::primitive_storage::PrimitiveStorageHome::captured_frame(
                    *depth,
                    *machine,
                    *place,
                    allocation.structural_type,
                );
                let mut path = source.path[allocation.path.len()..].to_vec();
                path.push(terminal_psi::StructuralPathSegment::Field(field.identity));
                let prefix_length = path.len();
                for ordinal in 0..count {
                    path.truncate(prefix_length);
                    path.extend(
                        self.structural_types()
                            .scalar_array_leaf_path(root, ordinal)
                            .ok_or(malformed())?,
                    );
                    let value = self.read_primitive_home(home, &path, scalar)?;
                    if !crate::engine::scalar_operations::terminal_scalar_belongs_to_type(&value) {
                        return Err(malformed());
                    }
                }
                continue;
            };
            let value = self
                .scalar_field_contents(&StructuralScalarRuntimeField::member(
                    StructuralRuntimePlace::from(&source),
                    field.id,
                ))?
                .ok_or(malformed())?;
            if value.scalar_type() != scalar || !value.satisfies_field(&field.field_type) {
                return Err(malformed());
            }
        }
        self.validate_access_backing(&captured)?;
        Ok(captured)
    }

    fn capture_scalar_ram_home(
        &self,
        source: &StructuralArgument,
        backing: &TerminalStructuralValue,
        access: StructuralAccess,
        correspondence: terminal_semantics::AccessRamCorrespondence,
        projected: &super::ResolvedStructuralProjection,
    ) -> Result<AccessReference, TerminalInterpretError> {
        let scalar = correspondence.whole_scalar().ok_or(malformed())?;
        let length = correspondence.source_byte_length;
        let StructuralTypeShape::Record { fields, .. } =
            &self.structural_declaration(backing.structural_type)?.shape
        else {
            return Err(malformed());
        };
        let [field] = fields.as_slice() else {
            return Err(malformed());
        };
        if field.id != correspondence.fields[0].source_field
            || field.field_type.scalar_type() != Some(scalar)
        {
            return Err(malformed());
        }
        let segment = terminal_psi::StructuralPathSegment::Field(field.identity);
        let (storage, observed) = match (projected.view_tip, &projected.byte_region) {
            (None, Some(region)) => {
                // A byte loan proves no stronger base alignment. Never infer alignment
                // from the presentation, or invent a record allocation at the index.
                if correspondence.required_base.modulus() != 1
                    || region.byte_length as u64 != length
                {
                    return Err(malformed());
                }
                self.captured_byte_region_access(backing, region, &[segment])?
            }
            (
                Some(
                    tip @ super::AggregateViewTip::Aggregate {
                        view,
                        backing: backing_type,
                    },
                ),
                None,
            ) if view.byte_length == length => {
                // A typed scalar/aggregate view proves the backing type's alignment
                // at `view.byte_offset` (e.g. `@mutable u64 as @mutable U64Cell`).
                let (_, alignment) = terminal_semantics::reference_storage_layout(
                    self.structural_types(),
                    backing_type,
                )
                .ok_or(malformed())?;
                if alignment % correspondence.required_base.modulus() != 0
                    || !correspondence.required_base.admits(view.byte_offset)
                {
                    return Err(malformed());
                }
                let (storage, observed, _) = self.aggregate_view_primitive_access(
                    &projected.value,
                    tip,
                    &[segment],
                    projected.collection_home.as_ref(),
                    access == StructuralAccess::MutableBorrow,
                )?;
                (storage, observed)
            }
            _ => return Err(malformed()),
        };
        if observed != scalar {
            return Err(malformed());
        }
        let value =
            self.read_primitive_storage(source.place, storage.clone(), scalar, scalar, false)?;
        if !value.satisfies_field(&field.field_type) {
            return Err(malformed());
        }
        Ok(AccessReference::ram(
            backing,
            access,
            correspondence,
            AccessRamHome::Scalar(ScalarHome {
                storage,
                scalar,
                place: source.place,
            }),
            0,
        ))
    }

    pub(crate) fn establish_access_reference(
        &mut self,
        operation: &Operation,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        let projected =
            self.resolve_live_storage_projection(source.place, &source.path, source.access)?;
        let mut backing = projected.value.clone();
        let recast = match projected.view_tip {
            Some(super::AggregateViewTip::Aggregate { view, .. }) => {
                backing.structural_type = view.structural_type;
                Some(view)
            }
            Some(_) => return Err(malformed()),
            None => None,
        };
        if result.multiplicity != StructuralMultiplicity::Affine
            || !result.qualifications.is_empty()
            || !result.projected_qualifications.is_empty()
            || !result.claims.is_empty()
            || self.structural_values.contains_key(&result.place)
            || self.live_affine_discard_at(result.place).is_some()
        {
            return Err(malformed());
        }
        let (_, access) = self.reference_contract(result.structural_type)?;
        let terminal_psi::OperationKind::EstablishAccessReference { resident, .. } = operation.kind
        else {
            return Err(malformed());
        };
        if resident.is_some() {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "resident reference has no live original resident claim",
            ));
        }
        let correspondence = terminal_semantics::access_reference_correspondence(
            &self.program.catalogs,
            backing.structural_type,
            result.structural_type,
            source.access,
        )
        .map_err(|reason| TerminalInterpretError::AccessReference(reason.into()))?;
        let captured = if recast.is_some() || projected.byte_region.is_some() {
            self.capture_scalar_ram_home(source, &backing, access, correspondence, &projected)?
        } else {
            self.capture_access_ram_home(backing.clone(), access, correspondence)?
        };
        let mut identity_cursor = self.local_structural_identities.cursor();
        let carrier = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut identity_cursor)?,
            result.structural_type,
            Vec::new(),
        );
        let mut referent_row = crate::storage::runtime_rows::RuntimeRows::from_rows(
            self.account.as_ref(),
            [(
                StructuralRuntimePlace::from(&carrier),
                super::ReferenceReferent {
                    placed: Some(captured),
                    ..super::ReferenceReferent::from_view(backing)
                },
            )],
        )?;
        let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows(
            self.account.as_ref(),
            [(result.place, carrier)],
        )?;
        self.reference_referents.validate_append(&referent_row)?;
        self.structural_values.validate_append(&value_row)?;
        self.reference_referents.append(&mut referent_row)?;
        self.structural_values.append(&mut value_row)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        self.live_affine_frontier
            .insert(whole_path_discard(result.place, result.structural_type));
        Ok(())
    }
    pub(crate) fn project_access_presentation(
        &self,
        captured: &mut AccessReference,
        prefix: &[terminal_psi::StructuralPathSegment],
        presentation: &TerminalStructuralValue,
    ) -> Result<(), TerminalInterpretError> {
        self.validate_access_backing(captured)?;
        if !prefix.is_empty() {
            let plan = self
                .program
                .catalogs
                .access
                .access_view_plans
                .iter()
                .find(|plan| plan.carrier == captured.carrier())
                .ok_or(malformed())?;
            let (field, relative) = if let Some(slot) = captured.selected_field {
                (
                    plan.fields
                        .iter()
                        .find(|field| field.access_slot == slot)
                        .ok_or(malformed())?,
                    prefix,
                )
            } else {
                let Some((terminal_psi::StructuralPathSegment::Field(identity), relative)) =
                    prefix.split_first()
                else {
                    return Err(malformed());
                };
                (
                    plan.fields
                        .iter()
                        .find(|field| field.view_field == *identity)
                        .ok_or(malformed())?,
                    relative,
                )
            };
            let mut projection = captured.projection.clone();
            projection.extend_from_slice(relative);
            let selected = terminal_semantics::runtime_structural_path_tip(
                self.structural_types(),
                field.accessor,
                &projection,
            )
            .ok_or(malformed())?;
            if presentation.structural_type != selected.id {
                return Err(malformed());
            }
            captured.selected_field = Some(field.access_slot);
            captured.projection = projection;
        }
        captured.presentation = presentation.clone();
        Ok(())
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn execute_access_boundary(
        &mut self,
        operation: &Operation,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
        arguments: &[crate::boundary::values::TerminalScalarValue],
        structural_arguments: &[StructuralArgument],
    ) -> Result<bool, TerminalInterpretError> {
        if self.program.catalogs.access.access_view_plans.is_empty() {
            return Ok(false);
        }
        let program = std::sync::Arc::clone(&self.program);
        let mut operations = program
            .catalogs
            .access
            .access_view_plans
            .iter()
            .flat_map(|plan| {
                plan.fields.iter().flat_map(move |field| {
                    field
                        .operations
                        .iter()
                        .filter(move |accessor| accessor.boundary == declaration.id)
                        .map(move |accessor| (plan, field, accessor.kind))
                })
            });
        let Some((plan, field, kind)) = operations.next() else {
            return Ok(false);
        };
        if operations.next().is_some() {
            return Err(malformed());
        }
        let Some((argument, operands)) = structural_arguments.split_first() else {
            return Err(malformed());
        };
        let (presentation, captured) = self.resolve_live_access_projection(argument)?;
        let structural_transfer = operation.result.structural().is_some() || !operands.is_empty();
        if structural_transfer
            && !matches!(
                captured.as_ref().map(|view| &view.storage),
                Some(AccessStorage::Ram { .. })
            )
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "placed structural transfer requires backing that retains the resident value",
            ));
        }
        let Some(ram) = captured else {
            return Ok(false);
        };
        self.validate_access_backing(&ram)?;
        let terminal_psi::OperationKind::BoundaryCall {
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return Err(malformed());
        };
        let required = match kind {
            terminal_psi::TerminalAccessorKind::Read => StructuralAccess::SharedBorrow,
            terminal_psi::TerminalAccessorKind::Write
            | terminal_psi::TerminalAccessorKind::Take
            | terminal_psi::TerminalAccessorKind::Swap => StructuralAccess::MutableBorrow,
        };
        if argument.access != required
            || !super::access_covers(ram.access, required)
            || ram.carrier() != plan.carrier
            || ram.selected_field != Some(field.access_slot)
            || !declaration
                .structural_parameters
                .first()
                .is_some_and(|parameter| presentation.structural_type == parameter.structural_type)
        {
            return Err(malformed());
        }
        let mut presentations = vec![presentation];
        presentations.extend(self.resolve_reference_call_arguments(operands)?);
        crate::engine::custody::validate_active_structural_arguments(
            &declaration.structural_parameters,
            &presentations,
            &self.structural_types(),
            &self.array_initialization.cases(&self.structural_cases),
        )?;
        crate::engine::custody::validate_boundary_requirements(declaration, |index| {
            presentations.get(index)
        })?;
        let structural_ram = match &ram.storage {
            AccessStorage::Ram { correspondence, .. } => correspondence
                .fields
                .iter()
                .find(|source| source.access_slot == field.access_slot)
                .and_then(|source| match source.codec {
                    terminal_psi::AccessRamFieldCodec::Structural(value) => Some((source, value)),
                    terminal_psi::AccessRamFieldCodec::Scalar { .. } => None,
                }),
            AccessStorage::External { .. } => None,
        };
        if let Some((source, value)) = structural_ram {
            if !arguments.is_empty() {
                return Err(malformed());
            }
            self.transfer_placed_value(operation, plan, field, kind, &ram, source, value)?;
        } else {
            if structural_transfer || !completion_receipts.is_empty() {
                return Err(malformed());
            }
            self.execute_placed_scalar(
                operation,
                declaration,
                plan,
                field,
                kind,
                &ram,
                argument,
                arguments,
            )?;
        }
        self.effects
            .push(crate::boundary::effects::TerminalEffect::BoundaryCall {
                float_evaluation: self.float_evaluation,
                site: crate::TerminalEffectWait {
                    program: self.program.identity.clone(),
                    machine: self.current_machine,
                    block: self.current,
                    operation: operation.id,
                    boundary: declaration.id,
                },
                arguments: arguments.to_vec(),
                byte_sequence_arguments: vec![None; presentations.len()],
                structural_arguments: presentations,
                completion_receipts: completion_receipts.to_vec(),
                result: declaration.result.clone(),
            });
        Ok(true)
    }
}

fn write_private_entry_ram_field_bytes(
    bytes: &mut [u8],
    byte_offset: usize,
    byte_width: usize,
    bits: u128,
) -> Result<(), TerminalInterpretError> {
    if byte_width == 0 {
        return Err(malformed());
    }
    let end = byte_offset.checked_add(byte_width).ok_or(malformed())?;
    let le_bytes = bits.to_le_bytes();
    let source = le_bytes.get(..byte_width).ok_or(malformed())?;
    bytes
        .get_mut(byte_offset..end)
        .ok_or(malformed())?
        .copy_from_slice(source);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{
        AccessRamHome, TerminalExecution, TerminalStructuralValue,
        write_private_entry_ram_field_bytes,
    };
    use crate::boundary::errors::TerminalInterpretError;
    use crate::engine::calls::frames::tests::empty_program;
    use semantic_vocabulary::{MachineId, PlaceId, StructuralTypeId};

    #[test]
    fn captured_frame_requires_the_same_machine_place_and_allocation() {
        let mut execution = TerminalExecution::start_with_program(
            empty_program(),
            &[],
            Default::default(),
            None,
            None,
        )
        .unwrap();
        let place = PlaceId::new(1).unwrap();
        let structural_type = StructuralTypeId::new(1).unwrap();
        let allocation = TerminalStructuralValue::minted(42, structural_type, vec![]);
        execution
            .structural_values
            .insert(place, allocation.clone())
            .unwrap();
        let depth = execution.call_stack.current();
        let machine = execution.current_machine;
        let captured = |depth, place| AccessRamHome::Frame {
            depth,
            machine,
            place,
            allocation: allocation.clone(),
        };
        let home = captured(depth, place);
        execution.validate_ram_home(&home).unwrap();
        assert!(
            execution
                .validate_ram_home(&captured(depth + 1, place))
                .is_err()
        );
        let other_place = PlaceId::new(2).unwrap();
        assert!(
            execution
                .validate_ram_home(&captured(depth, other_place))
                .is_err()
        );
        execution.current_machine = MachineId::new(2).unwrap();
        assert!(execution.validate_ram_home(&home).is_err());
        execution.current_machine = machine;
        execution
            .structural_values
            .insert(
                place,
                TerminalStructuralValue::minted(43, structural_type, vec![]),
            )
            .unwrap();
        assert!(execution.validate_ram_home(&home).is_err());
    }

    #[test]
    fn private_entry_ram_preserves_every_scalar_width_and_neighboring_bytes() {
        let bits = 0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10;
        let expected = [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1];
        for width in 1..=expected.len() {
            let mut bytes = [0xaa; 18];
            write_private_entry_ram_field_bytes(&mut bytes, 1, width, bits).unwrap();
            assert_eq!(&bytes[1..=width], &expected[..width]);
            assert_eq!(bytes[0], 0xaa);
            assert!(bytes[1 + width..].iter().all(|&byte| byte == 0xaa));
        }
    }

    #[test]
    fn private_entry_ram_field_bytes_writes_valid_widths_and_rejects_oversized_or_oob() {
        let mut buffer = [0u8; 24];
        write_private_entry_ram_field_bytes(&mut buffer, 2, 4, 0x1122_3344).unwrap();
        assert_eq!(&buffer[2..6], &[0x44, 0x33, 0x22, 0x11]);

        write_private_entry_ram_field_bytes(
            &mut buffer,
            8,
            16,
            0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10,
        )
        .unwrap();
        assert_eq!(
            &buffer[8..24],
            &0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10_u128.to_le_bytes()
        );

        let snapshot = buffer;
        // Zero width and oversized width (> 16 bytes for u128) must fail closed without panicking.
        assert!(matches!(
            write_private_entry_ram_field_bytes(&mut buffer, 0, 0, 7),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(matches!(
            write_private_entry_ram_field_bytes(&mut buffer, 0, 17, 7),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        // Offset + width overflow and buffer out-of-bounds must fail closed.
        assert!(matches!(
            write_private_entry_ram_field_bytes(&mut buffer, usize::MAX, 1, 7),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(matches!(
            write_private_entry_ram_field_bytes(&mut buffer, 22, 4, 7),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert_eq!(buffer, snapshot);
    }
}
