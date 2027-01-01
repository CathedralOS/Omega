// We retain completed calling-policy applications (`BoundaryCallingApplication`),
// their source-free signature and callback geometry (`BoundarySignatureGeometry`),
// and their candidate recovery and commitment verification
// (`BoundaryCallingApplicationCandidate::validate`, `recomputed_commitment`).
// `NativeCallProjection` maps public semantic formals to native parameter
// ordinals while omitting a `dispatch_only_formal` (such as a vtable pointer
// consumed at the call site) without shifting private callback rows.

// We deliberately keep source handles and policy evaluation out of this module.
// Native consumers join our stored geometry to their requirements without
// re-running the source evaluator, and receiving admission recovers an untrusted
// `BoundaryCallingApplicationCandidate` by re-classifying every shape,
// re-validating the `BoundaryEntryPlan`, and checking `recomputed_commitment()`
// against the independently selected method commitment.

// Submodules own the three supporting pieces: `callback_catalog.rs` validates
// inline callback slot paths and authenticates private placements,
// `native_telescope.rs` closes semantic and direct-callback parameters into a
// contiguous native order, and `terminal_telescope.rs` cross-checks a proposed
// application against a `TerminalModule` declaration. Unit tests for projection
// and candidate rejection live in `projection_tests` below.

use crate::{
    BoundaryEntryPlan, BoundaryNativeParameterOrigin, BoundaryValueClass, BoundaryValueField,
    BoundaryValueGraph, BoundaryValueShape, CallSignature, ValidatedBoundaryEntryPlan, ValueClass,
    ValueShape,
};
use arena::{Arena, HandleSpan};
use std::sync::Arc;
use target::NativeTarget;

mod callback_catalog;
mod native_telescope;
mod terminal_telescope;

pub use callback_catalog::{
    BoundaryCallbackLayout, CallbackDataGeometry, CallbackInlineFieldGeometry,
    CallbackSlotGeometry, PrivateCallbackPlacements, encode_private_callback_placements,
};
pub use native_telescope::{NativeParameterTelescope, validate_fresh_native_parameter_identity};
pub use terminal_telescope::TerminalCallingTelescope;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryCallingApplication {
    pub abi: semantic_vocabulary::CallingAbiIdentity,
    pub calling_owner_application: Option<Arc<str>>, // Non-empty when present; bound into `commitment`.
    pub requirement_identity: Arc<str>,              // Must equal `abi.requirement_identity`.
    pub target: NativeTarget,
    pub report_fingerprint: u64,
    pub commitment: [u8; 32], // Must equal `recomputed_commitment()` after validation.
    pub plan: ValidatedBoundaryEntryPlan,
    pub dispatch_only_formal: Option<u32>, // Semantic formal omitted from `plan.call.parameters` when present.
    pub signature: BoundarySignatureGeometry,
    pub opaque_applications: Vec<BoundaryOpaqueApplication>,
    pub callback_context: crate::CallbackMaterializationContext,
    pub callback_context_closed: bool, // True once `callback_context` is finalized and checked against `plan`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundarySignatureGeometry {
    pub shapes: Vec<BoundaryValueShape>,
    pub fields: Vec<BoundaryValueField>,
    pub parameters: Vec<u16>, // Shape roots into `shapes`, in semantic formal order.
    pub result: Option<u16>,  // Optional result shape root into `shapes`.
    pub native_parameters: Arena<BoundaryNativeParameterGeometry>,
    pub native_parameter_rows: HandleSpan<BoundaryNativeParameterGeometry>, // Contiguous 0..len native ordinals.
    pub callback_layouts: Arena<BoundaryCallbackLayout>,
    pub callback_layout_rows: HandleSpan<BoundaryCallbackLayout>,
    pub callback_bindings: Arena<BoundaryCallbackBinding>,
    pub callback_binding_rows: HandleSpan<BoundaryCallbackBinding>, // Strictly increasing `static_machine_ordinal`.
}

// Tracks seen indices in a single `u64` bitmask for signatures with <= 64
// parameters to avoid heap allocation on the common path, spilling to `Vec<bool>`
// only for wider signatures.
pub(super) enum CompactSeenSet {
    Inline { mask: u64, len: usize },
    Heap(Vec<bool>),
}

impl CompactSeenSet {
    pub(super) fn new(len: usize) -> Self {
        if len <= 64 {
            Self::Inline { mask: 0, len }
        } else {
            Self::Heap(vec![false; len])
        }
    }

    /// Marks `index` seen, returning `None` if out of bounds, `Some(true)` if
    /// already seen, or `Some(false)` if freshly marked.
    #[inline]
    pub(super) fn mark(&mut self, index: usize) -> Option<bool> {
        match self {
            Self::Inline { mask, len } => {
                if index >= *len {
                    return None;
                }
                let bit = 1u64 << index;
                let was_set = (*mask & bit) != 0;
                *mask |= bit;
                Some(was_set)
            }
            Self::Heap(flags) => {
                let slot = flags.get_mut(index)?;
                Some(std::mem::replace(slot, true))
            }
        }
    }

    #[inline]
    pub(super) fn has_unseen(&self) -> bool {
        match self {
            Self::Inline { mask, len } => {
                let expected = if *len == 64 {
                    u64::MAX
                } else {
                    (1u64 << *len) - 1
                };
                *mask != expected
            }
            Self::Heap(flags) => flags.contains(&false),
        }
    }
}

pub struct NativeCallProjection<'geometry> {
    parameters: &'geometry [BoundaryNativeParameterGeometry],
    dispatch_only_formal: Option<u32>,
    dispatch_only_native_ordinal: Option<usize>,
}

impl<'geometry> NativeCallProjection<'geometry> {
    // A dispatch-only table remains one exact semantic formal even when
    // native-only callbacks precede it. Omitting a prefix changes the other
    // arguments as soon as the table is not first in declaration order.
    pub fn new(
        parameters: &'geometry [BoundaryNativeParameterGeometry],
        semantic_parameter_count: usize,
        dispatch_only_formal: Option<u32>,
    ) -> Result<Self, String> {
        if dispatch_only_formal.is_some_and(|formal| formal as usize >= semantic_parameter_count) {
            return Err("dispatch formal is outside the public semantic telescope".into());
        }
        // Switch from linear scan to a sorted index above 8 parameters so small
        // signatures pay zero allocation while wide ones stay O(n log n).
        let sorted_identities: Option<Vec<(crate::NativeParameterId, usize)>> =
            (parameters.len() > 8).then(|| {
                let mut rows: Vec<_> = parameters
                    .iter()
                    .enumerate()
                    .map(|(index, parameter)| (parameter.identity, index))
                    .collect();
                if !rows.is_sorted() {
                    rows.sort_unstable();
                }
                rows
            });
        let mut semantic_seen = CompactSeenSet::new(semantic_parameter_count);
        let mut dispatch_only_native_ordinal = None;
        for (ordinal, parameter) in parameters.iter().enumerate() {
            let duplicate_identity = match &sorted_identities {
                Some(indexed) => {
                    let position = indexed.partition_point(|&(id, _)| id < parameter.identity);
                    indexed.get(position).is_some_and(|&(id, first_index)| {
                        id == parameter.identity && first_index < ordinal
                    })
                }
                None => parameters[..ordinal]
                    .iter()
                    .any(|prior| prior.identity == parameter.identity),
            };
            if usize::try_from(parameter.native_ordinal).ok() != Some(ordinal) || duplicate_identity
            {
                return Err(
                    "native call projection repeats an identity or changes row order".into(),
                );
            }
            if let BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal } =
                parameter.origin
            {
                let formal =
                    usize::try_from(formal_ordinal).map_err(|_| "semantic formal exceeds usize")?;
                let was_seen = semantic_seen
                    .mark(formal)
                    .ok_or("native call projection has an out-of-range semantic formal")?;
                if was_seen {
                    return Err("native call projection repeats a semantic formal".into());
                }
                if Some(formal_ordinal) == dispatch_only_formal {
                    dispatch_only_native_ordinal = Some(ordinal);
                }
            }
        }
        if semantic_seen.has_unseen() {
            return Err("native call projection lost a public semantic formal".into());
        }
        Ok(Self {
            parameters,
            dispatch_only_formal,
            dispatch_only_native_ordinal,
        })
    }

    fn is_dispatch_only(&self, parameter: &BoundaryNativeParameterGeometry) -> bool {
        matches!(parameter.origin,
            BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal }
            if Some(formal_ordinal) == self.dispatch_only_formal)
    }

    pub fn parameters(
        &self,
    ) -> impl Iterator<Item = &'geometry BoundaryNativeParameterGeometry> + '_ {
        self.parameters
            .iter()
            .filter(|parameter| !self.is_dispatch_only(parameter))
    }

    /// The complete operand roster includes private callbacks and the table
    /// itself even when the native callee does not receive that table.
    pub fn operand_for_formal(&self, formal: u32) -> Result<u32, String> {
        self.parameters.iter().find_map(|parameter| {
            matches!(parameter.origin, BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal } if formal_ordinal == formal)
                .then_some(parameter.native_ordinal)
        }).ok_or_else(|| "table lookup names a formal outside the calling telescope".to_owned())
    }

    pub fn parameter_ordinal(&self, public_ordinal: u32) -> Result<Option<usize>, String> {
        let ordinal =
            usize::try_from(public_ordinal).map_err(|_| "native ordinal exceeds usize")?;
        if ordinal >= self.parameters.len() {
            return Err("native ordinal is outside the public telescope".into());
        }
        let Some(omitted) = self.dispatch_only_native_ordinal else {
            return Ok(Some(ordinal));
        };
        if ordinal == omitted {
            Ok(None)
        } else if ordinal > omitted {
            Ok(Some(ordinal - 1))
        } else {
            Ok(Some(ordinal))
        }
    }
}

#[cfg(test)]
mod projection_tests {
    use super::*;
    use crate::{CallbackRequirementId, NativeParameterId, StaticMachineBinderId};

    fn parameters() -> Vec<BoundaryNativeParameterGeometry> {
        [
            BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal: 0 },
            BoundaryNativeParameterOrigin::PrivateCallback {
                binder: StaticMachineBinderId::new(11).unwrap(),
                requirement: CallbackRequirementId::new(12).unwrap(),
            },
            BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal: 1 },
            BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal: 2 },
        ]
        .into_iter()
        .enumerate()
        .map(|(ordinal, origin)| BoundaryNativeParameterGeometry {
            identity: NativeParameterId::new(ordinal as u64 + 1).unwrap(),
            native_ordinal: ordinal as u32,
            origin,
            shape: BoundaryNativeParameterShape::Semantic(0),
        })
        .collect()
    }

    #[test]
    fn dispatch_omits_the_selected_formal_and_keeps_callback_order() {
        let parameters = parameters();
        let projection = NativeCallProjection::new(&parameters, 3, Some(1)).unwrap();
        assert_eq!(projection.operand_for_formal(1).unwrap(), 2);
        assert!(projection.operand_for_formal(3).is_err());
        assert_eq!(
            projection
                .parameters()
                .map(|row| row.native_ordinal)
                .collect::<Vec<_>>(),
            [0, 1, 3]
        );
        assert_eq!(projection.parameter_ordinal(0).unwrap(), Some(0));
        assert_eq!(projection.parameter_ordinal(1).unwrap(), Some(1));
        assert_eq!(projection.parameter_ordinal(2).unwrap(), None);
        assert_eq!(projection.parameter_ordinal(3).unwrap(), Some(2));
    }

    #[test]
    fn a_passed_table_preserves_every_native_parameter() {
        let parameters = parameters();
        let projection = NativeCallProjection::new(&parameters, 3, None).unwrap();
        assert_eq!(projection.parameters().count(), parameters.len());
        for ordinal in 0..parameters.len() {
            assert_eq!(
                projection.parameter_ordinal(ordinal as u32).unwrap(),
                Some(ordinal)
            );
        }
    }

    #[test]
    fn a_dispatch_selection_does_not_hide_a_missing_or_repeated_formal() {
        let mut parameters = parameters();
        assert!(NativeCallProjection::new(&parameters, 3, Some(3)).is_err());
        parameters[3].origin = BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal: 1 };
        assert!(NativeCallProjection::new(&parameters, 3, Some(1)).is_err());
        parameters.pop();
        assert!(NativeCallProjection::new(&parameters, 3, Some(1)).is_err());
    }

    #[test]
    fn candidate_validation_rejects_malformed_or_duplicate_opaque_applications() {
        use crate::{
            BoundaryCallingApplication, BoundaryCallingApplicationCandidate,
            BoundaryOpaqueApplication, BoundarySignatureGeometry, BoundaryValueClass,
            BoundaryValueShape, CallSignature, CallingPolicy, ValueShape,
            evaluate_ordinary_boundary_entry_plan,
        };
        let plan = evaluate_ordinary_boundary_entry_plan(
            CallingPolicy::MicrosoftX64,
            &CallSignature {
                parameters: Vec::new(),
                result: Some(ValueShape::integer(4, 4)),
            },
        )
        .unwrap();
        let valid_row = BoundaryOpaqueApplication {
            shape_root: 0,
            application_report_fingerprint: 42,
            selected_application_commitment: [0x11; 32],
            conformance_application_commitment: [0x22; 32],
            representation_schema_version: 1,
            checked_semantic_copy: false,
        };
        let build = |rows: Vec<BoundaryOpaqueApplication>| {
            let app = BoundaryCallingApplication {
                abi: semantic_vocabulary::CallingAbiIdentity {
                    requirement_identity: "pkg::Api::make".into(),
                    declaring_application: "pkg::Api".into(),
                    operands: Vec::new(),
                },
                calling_owner_application: None,
                requirement_identity: "pkg::Api::make".into(),
                target: target::NativeTarget::windows_x64(),
                report_fingerprint: 7,
                commitment: [0; 32],
                plan: plan.clone(),
                dispatch_only_formal: None,
                signature: BoundarySignatureGeometry {
                    shapes: vec![BoundaryValueShape {
                        class: BoundaryValueClass::Integer,
                        byte_size: 4,
                        alignment: 4,
                    }],
                    fields: Vec::new(),
                    parameters: Vec::new(),
                    result: Some(0),
                    native_parameters: Default::default(),
                    native_parameter_rows: Default::default(),
                    callback_layouts: Default::default(),
                    callback_layout_rows: Default::default(),
                    callback_bindings: Default::default(),
                    callback_binding_rows: Default::default(),
                },
                opaque_applications: rows,
                callback_context: Default::default(),
                callback_context_closed: false,
            };
            let commitment = app.recomputed_commitment().unwrap();
            BoundaryCallingApplicationCandidate {
                abi: app.abi,
                calling_owner_application: app.calling_owner_application,
                requirement_identity: app.requirement_identity,
                target: app.target,
                report_fingerprint: app.report_fingerprint,
                commitment,
                plan: app.plan.plan().clone(),
                dispatch_only_formal: app.dispatch_only_formal,
                signature: app.signature,
                opaque_applications: app.opaque_applications,
                callback_context: app.callback_context,
                callback_context_closed: app.callback_context_closed,
            }
        };

        // Positive: valid opaque row validates cleanly.
        build(vec![valid_row.clone()]).validate().unwrap();

        // Negative 1: out-of-range shape_root rejects.
        let mut out_of_range = valid_row.clone();
        out_of_range.shape_root = 1;
        assert!(build(vec![out_of_range]).validate().is_err());

        // Negative 2: zero selected_application_commitment rejects.
        let mut zero_selected = valid_row.clone();
        zero_selected.selected_application_commitment = [0; 32];
        assert!(build(vec![zero_selected]).validate().is_err());

        // Negative 3: zero conformance_application_commitment rejects.
        let mut zero_conformance = valid_row.clone();
        zero_conformance.conformance_application_commitment = [0; 32];
        assert!(build(vec![zero_conformance]).validate().is_err());

        // Negative 4: zero schema_version rejects.
        let mut zero_version = valid_row.clone();
        zero_version.representation_schema_version = 0;
        assert!(build(vec![zero_version]).validate().is_err());

        // Negative 5: duplicate row rejects.
        assert!(
            build(vec![valid_row.clone(), valid_row.clone()])
                .validate()
                .is_err()
        );

        // Positive & Negative 6: > 8 opaque rows exercise the sorted duplicate index.
        let mut distinct_rows: Vec<_> = (0..12u64)
            .map(|row_index| {
                let mut row = valid_row.clone();
                row.application_report_fingerprint = 100 + row_index;
                row
            })
            .collect();
        build(distinct_rows.clone()).validate().unwrap();
        distinct_rows[10] = distinct_rows[3].clone();
        let error = build(distinct_rows)
            .validate()
            .expect_err("duplicate opaque row above threshold must reject");
        assert!(error.contains("repeats an opaque representation row"));
    }

    #[test]
    fn large_native_call_projection_indexed_identity_check_detects_duplicates() {
        let mut large: Vec<_> = (0..16u32)
            .map(|ordinal| BoundaryNativeParameterGeometry {
                identity: NativeParameterId::new(u64::from(ordinal) + 1).unwrap(),
                native_ordinal: ordinal,
                origin: BoundaryNativeParameterOrigin::SemanticFormal {
                    formal_ordinal: ordinal,
                },
                shape: BoundaryNativeParameterShape::Semantic(0),
            })
            .collect();
        let projection = NativeCallProjection::new(&large, 16, Some(5)).unwrap();
        assert_eq!(projection.parameter_ordinal(5).unwrap(), None);
        assert_eq!(projection.parameter_ordinal(15).unwrap(), Some(14));

        large[12].identity = large[4].identity;
        let error = NativeCallProjection::new(&large, 16, Some(5))
            .err()
            .expect("duplicate identity above threshold must reject");
        assert!(error.contains("repeats an identity"));
    }

    #[test]
    fn commitment_hash_distinguishes_fixed_array_element_strides() {
        use crate::{
            BoundaryCallingApplication, BoundarySignatureGeometry, BoundaryValueClass,
            BoundaryValueShape, CallSignature, CallingPolicy, ValueShape,
            evaluate_ordinary_boundary_entry_plan,
        };
        let commitment_for = |element_stride: Option<u16>, byte_size: u16| {
            let plan = evaluate_ordinary_boundary_entry_plan(
                CallingPolicy::MicrosoftX64,
                &CallSignature {
                    parameters: Vec::new(),
                    result: Some(ValueShape::integer(u32::from(byte_size), 4)),
                },
            )
            .unwrap();
            let app = BoundaryCallingApplication {
                abi: semantic_vocabulary::CallingAbiIdentity {
                    requirement_identity: "pkg::Api::arr".into(),
                    declaring_application: "pkg::Api".into(),
                    operands: Vec::new(),
                },
                calling_owner_application: None,
                requirement_identity: "pkg::Api::arr".into(),
                target: target::NativeTarget::windows_x64(),
                report_fingerprint: 1,
                commitment: [0; 32],
                plan,
                dispatch_only_formal: None,
                signature: BoundarySignatureGeometry {
                    shapes: vec![
                        BoundaryValueShape {
                            class: BoundaryValueClass::Integer,
                            byte_size: 4,
                            alignment: 4,
                        },
                        BoundaryValueShape {
                            class: BoundaryValueClass::FixedArray {
                                element: 0,
                                length: 2,
                                element_stride,
                            },
                            byte_size,
                            alignment: 4,
                        },
                    ],
                    fields: Vec::new(),
                    parameters: Vec::new(),
                    result: Some(1),
                    native_parameters: Default::default(),
                    native_parameter_rows: Default::default(),
                    callback_layouts: Default::default(),
                    callback_layout_rows: Default::default(),
                    callback_bindings: Default::default(),
                    callback_binding_rows: Default::default(),
                },
                opaque_applications: Vec::new(),
                callback_context: Default::default(),
                callback_context_closed: false,
            };
            app.recomputed_commitment().unwrap()
        };
        let contiguous = commitment_for(None, 8);
        let explicit_4 = commitment_for(Some(4), 8);
        let strided_8 = commitment_for(Some(8), 16);
        assert_ne!(contiguous, explicit_4);
        assert_ne!(contiguous, strided_8);
        assert_ne!(explicit_4, strided_8);
    }
}

impl BoundaryCallingApplication {
    pub fn call_projection(&self) -> Result<NativeCallProjection<'_>, String> {
        NativeCallProjection::new(
            self.signature
                .native_parameters
                .span(self.signature.native_parameter_rows)
                .ok_or("calling application has stale native telescope storage")?,
            self.signature.parameters.len(),
            self.dispatch_only_formal,
        )
    }

    pub fn recomputed_commitment(&self) -> Result<[u8; 32], String> {
        self.abi.validate()?;
        if self.abi.requirement_identity != self.requirement_identity {
            return Err("calling application requirement differs from its exact ABI key".into());
        }
        let native_parameters = self
            .signature
            .native_parameters
            .span(self.signature.native_parameter_rows)
            .ok_or("native telescope has stale row storage")?;
        // @Volatile: field order and variant tags under this domain string are
        // pinned across producer and admission commitment checks; bump the
        // version suffix on any encoding change.
        let mut strong =
            crate::digest_encoder::DomainDigestEncoder::new(b"omega.boundary-plan-application.v12");
        self.call_projection()?;
        match self.dispatch_only_formal {
            Some(formal) => {
                strong.byte(1);
                strong.raw(&formal.to_le_bytes());
            }
            None => strong.byte(0),
        }
        match &self.calling_owner_application {
            Some(owner) if !owner.is_empty() => {
                strong.byte(1);
                strong.string(owner);
            }
            Some(_) => return Err("calling application has an empty selected owner".into()),
            None => strong.byte(0),
        }
        strong.string(&self.requirement_identity);
        strong.string(&self.abi.declaring_application);
        strong.u64(self.abi.id().get());
        strong.len(self.abi.operands.len());
        for operand in &self.abi.operands {
            strong.raw(&operand.ordinal.to_le_bytes());
            strong.byte(operand.kind as u8);
            strong.string(&operand.identity);
        }
        strong.byte(match self.target.architecture {
            target::Architecture::Aarch64 => 1,
            target::Architecture::X86_64 => 2,
            target::Architecture::Wasm32 => 3,
            target::Architecture::Wasm64 => 4,
            target::Architecture::Alpha => 5,
            target::Architecture::Riscv64 => 6,
        });
        strong.byte(match self.target.object_format {
            target::ObjectFormat::Elf => 1,
            target::ObjectFormat::MachO => 2,
            target::ObjectFormat::Coff => 3,
            target::ObjectFormat::WasmModule => 4,
            target::ObjectFormat::WasmComponent => 5,
            target::ObjectFormat::AlphaTape => 6,
        });
        strong.u64(self.target.pointer_size as u64);
        strong.u64(self.target.pointer_alignment as u64);
        strong.u64(self.opaque_applications.len() as u64);
        for representation in &self.opaque_applications {
            strong.raw(&representation.shape_root.to_le_bytes());
            strong.raw(&representation.application_report_fingerprint.to_le_bytes());
            strong.raw(&representation.conformance_application_commitment);
            strong.raw(&representation.representation_schema_version.to_le_bytes());
            strong.byte(1);
            strong.byte(1);
            strong.byte(match representation.checked_semantic_copy {
                false => 1,
                true => 2,
            });
            strong.raw(&representation.selected_application_commitment);
        }
        strong.u64(self.signature.shapes.len() as u64);
        for shape in &self.signature.shapes {
            match shape.class {
                BoundaryValueClass::Integer => strong.byte(1),
                BoundaryValueClass::Float => strong.byte(2),
                BoundaryValueClass::Reference => strong.byte(3),
                BoundaryValueClass::FixedArray {
                    element,
                    length,
                    element_stride,
                } => {
                    strong.byte(4);
                    strong.raw(&element.to_le_bytes());
                    strong.raw(&length.to_le_bytes());
                    match element_stride {
                        Some(stride) => {
                            strong.byte(1);
                            strong.raw(&stride.to_le_bytes());
                        }
                        None => strong.byte(0),
                    }
                }
                BoundaryValueClass::Record {
                    first_field,
                    field_count,
                } => {
                    strong.byte(5);
                    strong.raw(&first_field.to_le_bytes());
                    strong.raw(&field_count.to_le_bytes());
                }
            }
            strong.raw(&shape.byte_size.to_le_bytes());
            strong.raw(&shape.alignment.to_le_bytes());
        }
        strong.u64(self.signature.fields.len() as u64);
        for field in &self.signature.fields {
            strong.raw(&field.shape.to_le_bytes());
            strong.raw(&field.byte_offset.to_le_bytes());
        }
        strong.u64(self.signature.parameters.len() as u64);
        for parameter in &self.signature.parameters {
            strong.raw(&parameter.to_le_bytes());
        }
        match self.signature.result {
            Some(result) => {
                strong.byte(1);
                strong.raw(&result.to_le_bytes());
            }
            None => strong.byte(0),
        }
        strong.u64(native_parameters.len() as u64);
        for parameter in native_parameters {
            strong.raw(&parameter.identity.get().to_le_bytes());
            strong.raw(&parameter.native_ordinal.to_le_bytes());
            match parameter.origin {
                BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal } => {
                    strong.byte(1);
                    strong.raw(&formal_ordinal.to_le_bytes());
                }
                BoundaryNativeParameterOrigin::PrivateCallback {
                    binder,
                    requirement,
                } => {
                    strong.byte(2);
                    strong.raw(&binder.get().to_le_bytes());
                    strong.raw(&requirement.get().to_le_bytes());
                }
            }
            match parameter.shape {
                BoundaryNativeParameterShape::Semantic(root) => {
                    strong.byte(1);
                    strong.raw(&root.to_le_bytes());
                }
                BoundaryNativeParameterShape::TargetFunctionPointer {
                    byte_size,
                    alignment,
                } => {
                    strong.byte(2);
                    strong.raw(&byte_size.to_le_bytes());
                    strong.raw(&alignment.to_le_bytes());
                }
            }
        }
        let catalog = self
            .signature
            .callback_layouts
            .span(self.signature.callback_layout_rows)
            .ok_or("callback catalog has stale entry storage")?;
        strong.len(catalog.len());
        for entry in catalog {
            entry.field_placements(self.target)?;
            entry.encode(&mut strong)?;
        }
        let bindings = self
            .signature
            .callback_bindings
            .span(self.signature.callback_binding_rows)
            .ok_or("callback application has stale binder correspondence")?;
        let sorted_binders: Option<Vec<(crate::StaticMachineBinderId, usize)>> =
            (bindings.len() > 8).then(|| {
                let mut rows: Vec<_> = bindings
                    .iter()
                    .enumerate()
                    .map(|(index, binding)| (binding.binder, index))
                    .collect();
                if !rows.is_sorted() {
                    rows.sort_unstable();
                }
                rows
            });
        strong.len(bindings.len());
        for (position, binding) in bindings.iter().enumerate() {
            let non_increasing_ordinal = position > 0
                && bindings[position - 1].static_machine_ordinal >= binding.static_machine_ordinal;
            let duplicate_binder = match &sorted_binders {
                Some(indexed) => {
                    let binder_position = indexed.partition_point(|&(id, _)| id < binding.binder);
                    indexed
                        .get(binder_position)
                        .is_some_and(|&(id, first_index)| {
                            id == binding.binder && first_index < position
                        })
                }
                None => bindings[..position]
                    .iter()
                    .any(|prior| prior.binder == binding.binder),
            };
            if binding.requirement_identity.is_empty()
                || crate::callback_requirement_id(&binding.requirement_identity)
                    != binding.requirement
                || non_increasing_ordinal
                || duplicate_binder
            {
                return Err("callback application has invalid exact binder correspondence".into());
            }
            strong.raw(&binding.binder.get().to_le_bytes());
            strong.raw(&binding.requirement.get().to_le_bytes());
            strong.raw(&binding.static_machine_ordinal.to_le_bytes());
            strong.string(&binding.requirement_identity);
            strong.byte(u8::from(binding.invokes_synchronously));
        }
        let context_binders_mismatch = if bindings.len() != self.callback_context.binders.len() {
            true
        } else if bindings.len() > 8 {
            let mut context_keys: Vec<_> = self
                .callback_context
                .binders
                .iter()
                .map(|row| (row.binder, row.requirement))
                .collect();
            if !context_keys.is_sorted() {
                context_keys.sort_unstable();
            }
            bindings.iter().any(|binding| {
                let key = (binding.binder, binding.requirement);
                let key_position = context_keys.partition_point(|candidate| *candidate < key);
                !(context_keys.get(key_position) == Some(&key)
                    && context_keys
                        .get(key_position + 1)
                        .is_none_or(|next| *next != key))
            })
        } else {
            bindings.iter().any(|binding| {
                self.callback_context
                    .binders
                    .iter()
                    .filter(|row| {
                        row.binder == binding.binder && row.requirement == binding.requirement
                    })
                    .count()
                    != 1
            })
        };
        if context_binders_mismatch {
            return Err("callback application changed its complete binder correspondence".into());
        }
        strong.raw(&self.plan.contract_commitment_digest());
        let commitment: [u8; 32] = strong.finish();
        Ok(commitment)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryCallbackBinding {
    pub binder: crate::StaticMachineBinderId,
    pub requirement: crate::CallbackRequirementId,
    pub static_machine_ordinal: u32,
    pub requirement_identity: Arc<str>,
    pub invokes_synchronously: bool,
}

impl Default for BoundaryCallbackBinding {
    fn default() -> Self {
        Self {
            binder: crate::StaticMachineBinderId::new(1).expect("nonzero arena sentinel"),
            requirement: crate::CallbackRequirementId::new(1).expect("nonzero arena sentinel"),
            static_machine_ordinal: 0,
            requirement_identity: Arc::from(""),
            invokes_synchronously: false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoundaryNativeParameterShape {
    Semantic(u16),
    TargetFunctionPointer { byte_size: u16, alignment: u16 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryNativeParameterGeometry {
    pub identity: crate::NativeParameterId,
    pub native_ordinal: u32,
    pub shape: BoundaryNativeParameterShape,
    pub origin: BoundaryNativeParameterOrigin,
}

impl BoundaryNativeParameterGeometry {
    pub const fn identity(&self) -> crate::NativeParameterId {
        self.identity
    }

    pub const fn native_ordinal(&self) -> u32 {
        self.native_ordinal
    }

    pub const fn shape(&self) -> BoundaryNativeParameterShape {
        self.shape
    }

    pub const fn origin(&self) -> BoundaryNativeParameterOrigin {
        self.origin
    }
}

impl Default for BoundaryNativeParameterGeometry {
    fn default() -> Self {
        Self {
            identity: crate::NativeParameterId::new(1).expect("nonzero arena sentinel"),
            native_ordinal: 0,
            shape: BoundaryNativeParameterShape::Semantic(0),
            origin: BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal: 0 },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryOpaqueApplication {
    pub shape_root: u16, // Index into `BoundarySignatureGeometry::shapes`.
    pub application_report_fingerprint: u64,
    pub selected_application_commitment: [u8; 32], // Must be non-zero.
    pub conformance_application_commitment: [u8; 32], // Must be non-zero.
    pub representation_schema_version: u16,        // Must be non-zero.
    pub checked_semantic_copy: bool,
}

pub struct BoundaryCallingApplicationCandidate {
    pub abi: semantic_vocabulary::CallingAbiIdentity,
    pub calling_owner_application: Option<Arc<str>>,
    pub requirement_identity: Arc<str>,
    pub target: NativeTarget,
    pub report_fingerprint: u64,
    pub commitment: [u8; 32],
    pub plan: BoundaryEntryPlan,
    pub dispatch_only_formal: Option<u32>,
    pub signature: BoundarySignatureGeometry,
    pub opaque_applications: Vec<BoundaryOpaqueApplication>,
    pub callback_context: crate::CallbackMaterializationContext,
    pub callback_context_closed: bool,
}

impl BoundaryCallingApplicationCandidate {
    pub fn validate(self) -> Result<BoundaryCallingApplication, String> {
        let Self {
            abi,
            calling_owner_application,
            requirement_identity,
            target,
            report_fingerprint,
            commitment,
            plan,
            dispatch_only_formal,
            signature,
            opaque_applications,
            callback_context,
            callback_context_closed,
        } = self;
        if plan.call.policy.architecture() != plan.state.initial_regime.architecture() {
            return Err(format!(
                "recovered calling application `{requirement_identity}` for {target:?} has policy {:?} incompatible with initial machine regime {:?}",
                plan.call.policy, plan.state.initial_regime,
            ));
        }
        let graph = BoundaryValueGraph {
            shapes: &signature.shapes,
            fields: &signature.fields,
        };
        let native = signature
            .native_parameters
            .span(signature.native_parameter_rows)
            .ok_or("recovered native telescope has stale storage")?;
        let mut parameters = Vec::with_capacity(native.len());
        let projection =
            NativeCallProjection::new(native, signature.parameters.len(), dispatch_only_formal)?;
        for parameter in native {
            let shape = match parameter.shape {
                BoundaryNativeParameterShape::Semantic(root) => {
                    let BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal } =
                        parameter.origin
                    else {
                        return Err("recovered semantic parameter has a callback origin".to_owned());
                    };
                    if signature.parameters.get(formal_ordinal as usize) != Some(&root) {
                        return Err(
                            "recovered native parameter changed its semantic formal".to_owned()
                        );
                    }
                    graph.classify(root, plan.call.policy)?
                }
                BoundaryNativeParameterShape::TargetFunctionPointer {
                    byte_size,
                    alignment,
                } => {
                    if usize::from(byte_size) != target.pointer_size
                        || usize::from(alignment) != target.pointer_alignment
                        || !matches!(
                            parameter.origin,
                            BoundaryNativeParameterOrigin::PrivateCallback { .. }
                        )
                    {
                        return Err("recovered callback parameter changed target pointer geometry or origin".to_owned());
                    }
                    ValueShape {
                        class: ValueClass::Integer,
                        byte_size: u32::from(byte_size),
                        alignment,
                    }
                }
            };
            if projection
                .parameter_ordinal(parameter.native_ordinal)?
                .is_some()
            {
                parameters.push(shape);
            }
        }
        let expected = CallSignature {
            parameters,
            result: signature
                .result
                .map(|root| graph.classify(root, plan.call.policy))
                .transpose()?,
        };
        let validated = if callback_context_closed {
            crate::validate_boundary_entry_plan_with_callback_materializations(
                plan.clone(),
                &expected,
                &callback_context,
            )
        } else {
            crate::validate_boundary_entry_plan(plan.clone(), &expected)
        }
        .map_err(|error| format!("recovered boundary calling plan: {error}"))?;
        if validated.plan() != &plan {
            return Err("recovered boundary calling plan is not canonical".to_owned());
        }
        let opaque_key = |row: &BoundaryOpaqueApplication| {
            (
                row.shape_root,
                row.application_report_fingerprint,
                row.selected_application_commitment,
                row.conformance_application_commitment,
                row.representation_schema_version,
                row.checked_semantic_copy,
            )
        };
        let opaque_has_later_duplicate: Option<Vec<bool>> =
            (opaque_applications.len() > 8).then(|| {
                let mut rows: Vec<_> = opaque_applications
                    .iter()
                    .enumerate()
                    .map(|(index, row)| (opaque_key(row), index))
                    .collect();
                if !rows.is_sorted() {
                    rows.sort_unstable();
                }
                let mut flags = vec![false; opaque_applications.len()];
                for pair in rows.windows(2) {
                    if pair[0].0 == pair[1].0 {
                        flags[pair[0].1] = true;
                    }
                }
                flags
            });
        for (index, representation) in opaque_applications.iter().enumerate() {
            if usize::from(representation.shape_root) >= signature.shapes.len() {
                return Err(
                    "recovered calling application names an out-of-range opaque shape root"
                        .to_owned(),
                );
            }
            if representation.selected_application_commitment == [0; 32]
                || representation.conformance_application_commitment == [0; 32]
                || representation.representation_schema_version == 0
            {
                return Err(
                    "recovered calling application has an incomplete opaque representation commitment"
                        .to_owned(),
                );
            }
            let has_duplicate = match &opaque_has_later_duplicate {
                Some(flags) => flags[index],
                None => opaque_applications[index + 1..].contains(representation),
            };
            if has_duplicate {
                return Err(
                    "recovered calling application repeats an opaque representation row".to_owned(),
                );
            }
        }
        let application = BoundaryCallingApplication {
            abi,
            calling_owner_application,
            requirement_identity,
            target,
            report_fingerprint,
            commitment,
            plan: validated,
            dispatch_only_formal,
            signature,
            opaque_applications,
            callback_context,
            callback_context_closed,
        };
        if application.recomputed_commitment()? != application.commitment {
            return Err(
                "recovered calling application commitment does not match its complete payload"
                    .to_owned(),
            );
        }
        Ok(application)
    }
}
