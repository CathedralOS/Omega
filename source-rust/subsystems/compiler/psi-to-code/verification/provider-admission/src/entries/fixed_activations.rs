// Support module settling reached caller-funded fixed-activation boundaries
// against the target's native structural layout and calling convention.

use crate::{
    AdmissionSource, AdmittedBoundaryExecution, AdmittedBoundarySettlement,
    AdmittedTerminalMechanism, SettledCompilerBuiltin, TerminalAuthorityPolicy,
};
use calling_conventions::terminal_layout::{NativeGeometry, structural_parameter_shape};
use calling_conventions::{CallSignature, CallingPolicy, ValueShape};
use diagnostics::Diagnostic;
use language_core::sealed_intrinsics::ActivationOperation;
use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, StructuralTypeId};
use target_vocabulary::{
    BoundarySettlementRealization, FixedActivationAction, FixedActivationCall, FixedCase,
    FixedField, NormalizedForeignCallBinding, NormalizedForeignCallMechanism,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind,
    CheckedBoundaryExecution, TerminalModule,
};
use terminal_semantics::calls::owned_activation;

const fn profile_supports_fixed_activation(profile: target::TargetProfile) -> bool {
    matches!(
        profile,
        target::TargetProfile::LinuxX64
            | target::TargetProfile::LinuxArm64
            | target::TargetProfile::MacosArm64
            | target::TargetProfile::MacosX64
            | target::TargetProfile::WindowsX64
            | target::TargetProfile::WindowsArm64
            | target::TargetProfile::Wasm32Wasi
            | target::TargetProfile::Wasm32Freestanding
            | target::TargetProfile::Wasm32WasiP2
            | target::TargetProfile::Wasm64Wasi
            | target::TargetProfile::Wasm64Freestanding
    )
}

struct OwnedActivationIndex<'a> {
    entries: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        &'a BoundaryMachineDeclaration,
        ActivationOperation,
    )>, // Sorted and deduplicated by `BoundaryMachineId` once length exceeds `LINEAR_THRESHOLD`.
}

impl<'a> OwnedActivationIndex<'a> {
    const LINEAR_THRESHOLD: usize = 8;

    fn collect(boundaries: &'a [BoundaryMachineDeclaration]) -> Self {
        let mut entries = Vec::new();
        for decl in boundaries {
            if let Some(CheckedBoundaryExecution::OwnedActivation(operation)) =
                decl.declaration.as_ref().map(|row| row.execution)
            {
                entries.push((decl.id, decl, operation));
            }
        }
        if entries.len() > Self::LINEAR_THRESHOLD {
            if !entries.is_sorted_by_key(|(id, _, _)| *id) {
                entries.sort_by_key(|(id, _, _)| *id);
            }
            entries.dedup_by_key(|(id, _, _)| *id);
        }
        Self { entries }
    }

    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    fn find(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<(usize, &'a BoundaryMachineDeclaration, ActivationOperation)> {
        if self.entries.len() <= Self::LINEAR_THRESHOLD {
            self.entries
                .iter()
                .enumerate()
                .find_map(|(slot, &(id, decl, op))| (id == boundary).then_some((slot, decl, op)))
        } else {
            self.entries
                .binary_search_by_key(&boundary, |(id, _, _)| *id)
                .ok()
                .map(|slot| {
                    let (_, decl, op) = self.entries[slot];
                    (slot, decl, op)
                })
        }
    }
}

enum SeenActivationSlots {
    Inline(u64),
    Overflow(Vec<bool>),
}

impl SeenActivationSlots {
    fn new(count: usize) -> Self {
        if count <= 64 {
            Self::Inline(0)
        } else {
            Self::Overflow(vec![false; count])
        }
    }

    #[inline]
    fn insert(&mut self, slot: usize) -> bool {
        match self {
            Self::Inline(mask) => {
                let bit = 1u64 << slot;
                if (*mask & bit) != 0 {
                    false
                } else {
                    *mask |= bit;
                    true
                }
            }
            Self::Overflow(flags) => {
                if flags[slot] {
                    false
                } else {
                    flags[slot] = true;
                    true
                }
            }
        }
    }
}

pub(crate) fn settle<'a>(
    input: &AdmissionSource,
    profile: target::TargetProfile,
    policy: &TerminalAuthorityPolicy,
) -> Result<
    (
        Vec<AdmittedBoundarySettlement<'a>>,
        Vec<AdmittedTerminalMechanism>,
    ),
    Vec<Diagnostic>,
> {
    let module = input.module();
    let owned_activations = OwnedActivationIndex::collect(&module.interfaces.boundary_machines);
    if owned_activations.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let owned_activation_count = owned_activations.len();
    let catalog = &input.plan().structural_types;
    let profile_supported = profile_supports_fixed_activation(profile);
    let pointer_size = u32::try_from(profile.native_target().pointer_size);
    let policy_abi = CallingPolicy::native_for_target(profile.native_target());
    let mut geometry = None;
    let mut settled = Vec::new();
    let mut mechanisms = Vec::new();
    let mut seen = SeenActivationSlots::new(owned_activation_count);
    for op in input.plan().operations() {
        let abstract_operations::AbstractOperation::BoundaryCall { boundary, .. } = op else {
            continue;
        };
        let Some((slot, decl, operation)) = owned_activations.find(*boundary) else {
            continue;
        };
        if !seen.insert(slot) {
            continue;
        }
        let fail = |reason: &str| {
            vec![
                Diagnostic::error(format!(
                    "native fixed activation {operation:?} at {boundary:?}: {reason}"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]
        };
        if !profile_supported {
            return Err(fail(
                "caller-funded activation transfer requires a hosted x86-64, AArch64, or WebAssembly target",
            ));
        }
        let geometry = match geometry.as_ref() {
            Some(layout) => layout,
            None => geometry.insert(
                NativeGeometry::with_storage_inputs(catalog.as_slice(), catalog.storage_inputs())
                    .map_err(|_| {
                    fail("activation storage catalog has duplicate or missing identities")
                })?,
            ),
        };
        let pointer_size = pointer_size.map_err(|_| fail("target pointer size exceeds u32"))?;
        let signature = signature(decl, geometry, pointer_size).map_err(fail)?;
        let plan =
            calling_conventions::evaluate_ordinary_boundary_entry_plan(policy_abi, &signature)
                .map_err(|_| fail("activation call has no ordinary target ABI transport"))?;
        let action =
            action(module, decl, operation, &signature, geometry, pointer_size).map_err(fail)?;
        let mechanism =
            native_intrinsics::CompilerIntrinsicExecutionIdentity::FixedActivation(operation);
        policy
            .classify(mechanism)
            .map_err(|_| fail("compiler mechanism has no receiving classification"))?;
        let builtin = SettledCompilerBuiltin::from_identity(mechanism, *boundary, None)
            .ok_or_else(|| fail("compiler execution catalog does not describe this operation"))?;
        if settled.is_empty() {
            settled.reserve(owned_activation_count);
            mechanisms.reserve(owned_activation_count);
        }
        settled.push(AdmittedBoundarySettlement {
            boundary: *boundary,
            execution: AdmittedBoundaryExecution::CompilerBuiltin(builtin),
            realization: BoundarySettlementRealization::NormalizedForeignCall(
                NormalizedForeignCallBinding {
                    boundary_entry_plan: plan.plan().clone(),
                    mechanism: NormalizedForeignCallMechanism::FixedActivation(
                        FixedActivationCall {
                            boundary: *boundary,
                            target: profile,
                            action,
                        },
                    ),
                },
            ),
        });
        mechanisms.push(AdmittedTerminalMechanism {
            boundary: *boundary,
            mechanism: mechanism.into(),
        });
        if settled.len() == owned_activation_count {
            break;
        }
    }
    Ok((settled, mechanisms))
}

fn signature(
    boundary: &BoundaryMachineDeclaration,
    geometry: &NativeGeometry<'_>,
    pointer_size: u32,
) -> Result<CallSignature, &'static str> {
    let mut scalars = boundary.scalar_parameters.iter();
    let mut structures = boundary.structural_parameters.iter();
    let mut parameters = Vec::with_capacity(boundary.parameter_order.len());
    for kind in &boundary.parameter_order {
        parameters.push(
            match kind {
                BoundaryParameterKind::Scalar => {
                    scalars.next().and_then(|s| ValueShape::for_scalar(*s))
                }
                BoundaryParameterKind::Structural => structures.next().and_then(|s| {
                    let declaration = geometry.declaration(s.structural_type).ok()?;
                    if declaration.shape.is_borrowed_byte_carrier()
                        && s.access != terminal_psi::StructuralAccess::Owned
                        && s.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted
                    {
                        // The foreign adapter receives the view itself: a pointer and
                        // the declared length, or just the address for bounded views.
                        geometry.shape(s.structural_type).ok()
                    } else if s.access != terminal_psi::StructuralAccess::Owned {
                        // Foreign calls pass non-byte-descriptor borrows as raw pointer
                        // words (`ParameterLane::Foreign`), not `BorrowedReference`.
                        let pointer_align = u16::try_from(pointer_size).ok()?;
                        Some(ValueShape::integer(pointer_size, pointer_align))
                    } else {
                        structural_parameter_shape(
                            s.structural_type,
                            s.access,
                            s.multiplicity,
                            geometry,
                        )
                    }
                }),
            }
            .ok_or("activation parameter has no physical carrier")?,
        );
    }
    if scalars.next().is_some() || structures.next().is_some() {
        return Err("activation parameter order is incomplete");
    }
    let result = match &boundary.result {
        BoundaryMachineResult::Unit => None,
        BoundaryMachineResult::Scalar(s) => {
            Some(ValueShape::for_scalar(s.scalar_type).ok_or("unclosed activation scalar result")?)
        }
        BoundaryMachineResult::Structural(s) => Some(
            geometry
                .shape(s.structural_type)
                .map_err(|_| "unclosed activation structural result")?,
        ),
    };
    Ok(CallSignature { parameters, result })
}

fn action(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    operation: ActivationOperation,
    sig: &CallSignature,
    geometry: &NativeGeometry<'_>,
    pointer_size: u32,
) -> Result<FixedActivationAction, &'static str> {
    let scalar_ref_layout = runtime_abi::ScalarReferenceLayout::for_pointer_width(pointer_size);
    let tag = |root| {
        let layout = geometry
            .sum_layout(root)
            .map_err(|_| "activation result has no native sum layout")?;
        if layout.discriminant != calling_conventions::SumDiscriminantEncoding::Tagged {
            return Err("activation result requires a separate native tag");
        }
        Ok::<_, &'static str>(FixedField {
            offset: layout.tag_byte_offset,
            bytes: layout.tag_shape.byte_size,
        })
    };
    let anchor = |index: usize, id| {
        let root = boundary
            .structural_parameters
            .get(index)
            .ok_or("activation anchor parameter is missing")?
            .structural_type;
        let field = geometry
            .declaration(root)
            .map_err(|_| "missing publication or role")?
            .shape
            .fields()
            .find(|f| f.id == id && !f.relevance.is_erased())
            .ok_or("activation role has no checked anchor field")?;
        let mut location = field_at(geometry, root, field, 0)?;
        // When the anchor field is a scalar reference carrier (address + tag/meta),
        // point directly at the embedded address word rather than the whole carrier.
        if location.bytes == scalar_ref_layout.byte_size {
            location.offset = location
                .offset
                .checked_add(scalar_ref_layout.address_byte_offset)
                .ok_or("activation anchor address overflows field offset")?;
            location.bytes = scalar_ref_layout.address_byte_size;
        }
        Ok(location)
    };
    use FixedActivationAction as A;
    Ok(match operation {
        ActivationOperation::Prepare => {
            let s = owned_activation::prepare_shape(module, boundary)?;
            A::Prepare {
                storage: s.selected.storage,
                worker: s.selected.entry_machine,
                tag: tag(s.result)?,
                ready: case(geometry, s.result, s.ready, [s.owner])?,
                rejected: case(geometry, s.result, s.rejected, [s.arguments, s.retained])?,
            }
        }
        ActivationOperation::StepFixed | ActivationOperation::StepFixedProgress => {
            let s = owned_activation::step_shape(
                module,
                boundary,
                owned_activation::preparation_for(module, boundary)?,
            )?;
            A::Step {
                worker: s.selected.entry_machine,
                progress: operation == ActivationOperation::StepFixedProgress,
                tag: tag(s.result)?,
                returned: case(geometry, s.result, s.returned, [s.value, s.retained])?,
                parked: case(geometry, s.result, s.parked, [s.owner])?,
            }
        }
        ActivationOperation::StepSplit | ActivationOperation::StepSplitProgress => {
            let s = owned_activation::step_shape(
                module,
                boundary,
                owned_activation::preparation_for(module, boundary)?,
            )?;
            let (rejected_case, rejected_owner) = s
                .rejected
                .ok_or("step_split result lacks its Rejected case")?;
            A::StepSplit {
                worker: s.selected.entry_machine,
                progress: operation == ActivationOperation::StepSplitProgress,
                tag: tag(s.result)?,
                returned: case(geometry, s.result, s.returned, [s.value, s.retained])?,
                parked: case(geometry, s.result, s.parked, [s.owner])?,
                rejected: case(geometry, s.result, rejected_case, [rejected_owner])?,
            }
        }
        ActivationOperation::Park => {
            let s = owned_activation::park_shape(module, boundary)?;
            A::Park {
                anchor: anchor(0, s.anchor)?,
                reply_type: s.reply,
                reply_bytes: sig.result.map_or(0, |shape| shape.byte_size),
            }
        }
        ActivationOperation::Resume => {
            let s = owned_activation::resume_shape(
                module,
                boundary,
                owned_activation::preparation_for(module, boundary)?,
            )?;
            A::Resume {
                worker: s.selected.entry_machine,
                anchor: anchor(1, s.permit.anchor)?,
                reply_type: s.permit.reply,
                reply_bytes: sig
                    .parameters
                    .get(2)
                    .ok_or("missing activation reply")?
                    .byte_size,
                tag: tag(s.result)?,
                ready: case(geometry, s.result, s.ready, [s.ready_field])?,
                mismatch: case(
                    geometry,
                    s.result,
                    s.mismatch,
                    [s.mismatch_owner, s.mismatch_permit, s.mismatch_value],
                )?,
            }
        }
        ActivationOperation::ParkShared | ActivationOperation::ParkMutable => {
            let s = owned_activation::lease_park_shape(module, boundary)?;
            A::ParkLease {
                mode: s.mode.code() as u8,
                anchor: anchor(0, s.anchor)?,
                payload_type: s.payload,
                reply_type: s.reply,
                reply_bytes: sig.result.map_or(0, |shape| shape.byte_size),
            }
        }
        ActivationOperation::OpenLease => {
            let s = owned_activation::open_lease_shape(
                module,
                boundary,
                owned_activation::preparation_for(module, boundary)?,
            )?;
            A::OpenLease {
                worker: s.selected.entry_machine,
                mode: s.mode.code() as u8,
                anchor: anchor(1, s.anchor)?,
                payload_type: s.payload,
                reply_type: s.reply,
                tag: tag(s.result)?,
                leased: case(geometry, s.result, s.leased, [s.leased_field])?,
                mismatch: case(
                    geometry,
                    s.result,
                    s.mismatch,
                    [s.mismatch_owner, s.mismatch_permit],
                )?,
            }
        }
        ActivationOperation::LeaseGet | ActivationOperation::LeaseGetMutable => {
            let s = owned_activation::lease_get_shape(
                module,
                boundary,
                owned_activation::preparation_for(module, boundary)?,
            )?;
            A::LeaseGet {
                worker: s.selected.entry_machine,
                mutable_access: s.mutable_access,
            }
        }
        ActivationOperation::ResumeLease => {
            let s = owned_activation::resume_lease_shape(
                module,
                boundary,
                owned_activation::preparation_for(module, boundary)?,
            )?;
            A::ResumeLease {
                worker: s.selected.entry_machine,
                mode: s.mode.code() as u8,
                payload_type: s.payload,
                reply_type: s.reply,
                reply_bytes: sig
                    .parameters
                    .get(1)
                    .ok_or("missing activation lease reply")?
                    .byte_size,
            }
        }
    })
}

fn field_at(
    geometry: &NativeGeometry<'_>,
    root: StructuralTypeId,
    field: &terminal_psi::StructuralFieldDeclaration,
    conventional: u32,
) -> Result<FixedField, &'static str> {
    let location = geometry
        .field_placement(field, root, conventional)
        .map_err(|_| "activation field has no target storage")?;
    Ok(FixedField {
        offset: location.byte_offset,
        bytes: location.shape.byte_size,
    })
}

fn case<const N: usize>(
    geometry: &NativeGeometry<'_>,
    root: StructuralTypeId,
    id: StructuralCaseId,
    roles: [StructuralFieldId; N],
) -> Result<FixedCase<N>, &'static str> {
    let native = geometry
        .sum_layout(root)
        .map_err(|_| "activation result has no native layout")?;
    let (ordinal, case) = geometry
        .declaration(root)
        .map_err(|_| "activation result is absent")?
        .shape
        .cases()
        .iter()
        .enumerate()
        .find(|(_, case)| case.id == id)
        .ok_or("result has no selected case")?;
    let fields = &native
        .cases
        .get(ordinal)
        .ok_or("native layout has no selected case")?
        .fields;
    let mut places = [FixedField {
        offset: 0,
        bytes: 0,
    }; N];
    for (slot, role) in places.iter_mut().zip(roles) {
        let (field, packed) = case
            .fields
            .iter()
            .filter(|field| !field.relevance.is_erased())
            .zip(fields)
            .find(|(field, _)| field.id == role)
            .ok_or("case has no selected field")?;
        *slot = field_at(geometry, root, field, packed.byte_offset)?;
    }
    Ok(FixedCase {
        tag: native
            .case_selector(ordinal)
            .ok_or("activation result has no native tag for its selected case")?,
        fields: places,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn profile_supports_fixed_activation_matches_hosted_and_wasm_allowlist() {
        for supported in [
            target::TargetProfile::LinuxX64,
            target::TargetProfile::LinuxArm64,
            target::TargetProfile::MacosArm64,
            target::TargetProfile::MacosX64,
            target::TargetProfile::WindowsX64,
            target::TargetProfile::WindowsArm64,
            target::TargetProfile::Wasm32Wasi,
            target::TargetProfile::Wasm32Freestanding,
            target::TargetProfile::Wasm32WasiP2,
            target::TargetProfile::Wasm64Wasi,
            target::TargetProfile::Wasm64Freestanding,
        ] {
            assert!(profile_supports_fixed_activation(supported));
        }
        assert!(!profile_supports_fixed_activation(
            target::TargetProfile::UefiX64
        ));
    }

    #[test]
    fn seen_activation_slots_handles_inline_and_overflow() {
        let mut inline = SeenActivationSlots::new(64);
        assert!(matches!(inline, SeenActivationSlots::Inline(_)));
        for slot in [0usize, 1, 31, 32, 63] {
            assert!(inline.insert(slot));
            assert!(!inline.insert(slot));
        }

        let mut overflow = SeenActivationSlots::new(72);
        assert!(matches!(overflow, SeenActivationSlots::Overflow(_)));
        for slot in [0usize, 63, 64, 71] {
            assert!(overflow.insert(slot));
            assert!(!overflow.insert(slot));
        }
    }
}
