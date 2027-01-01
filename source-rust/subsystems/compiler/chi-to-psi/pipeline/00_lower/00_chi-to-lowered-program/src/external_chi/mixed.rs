#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

//! Bidirectional mixed source + Chi composition at the Stage 05a -> Stage 05b
//! handoff (`ExtractedSideTableBodies`).
//!
//! 1. [`build_receiving_environment_from_extracted`] inspects authored `.omg`
//!    nominal types, helper machines, boundary requirement slots, and services
//!    already extracted into [`ExtractedSideTableBodies`], producing a sealed
//!    [`ReceivingEnvironment`] and exact [`HostEnvironmentBindings`].
//! 2. [`splice_admitted_chi_into_extracted`] verifies the environment
//!    fingerprint, lowers every `AdmittedChi` local nominal and machine directly
//!    into the same [`ExtractedSideTableBodies`] (reusing host `StructuralTypeId`
//!    and `ServiceId` identities), resolves Chi -> Source and Chi -> Boundary
//!    calls, validates & rewrites Source -> Chi boundary stubs to direct
//!    `CallTarget::Machine` calls, removes bound stubs from
//!    `context.boundaries`, and preserves cold [`ChiOriginTable`] diagnostic
//!    attribution for Stage 06.

use std::sync::Arc;

use arena::IdTable;
use chi::{
    AdmittedChi, ChiBorrowMode, ChiCrashCause, ChiMultiplicity, ChiRanking, ChiScalarType,
    ChiSecrecy, ResolvedHostMachineId, ResolvedHostNominalId,
};
use chi_admission::{
    HostMachineSpec, HostRecordSpec, HostSumSpec, HostTypeId, ReceivingEnvironment,
};
use language_core::ReferenceAccess;
use semantic_vocabulary::{
    BooleanWidth, BoundaryMachineId, BoundaryRequirementKind, CrashCause, IeeeFloatFormat,
    IntegerCarrier, IntegerSign, MachineId, ScalarSecrecy, ScalarType, ServiceId, StructuralTypeId,
};
use terminal_check_tables::names::MachineNames;
use terminal_psi::{ArrayExtent, ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity};

use super::ExternalChiLowerError;
use super::bodies::{
    CallableMeta, MachineBodyBuilder, ServiceTable, lower_crash_ceiling, lower_parameter_carrier,
};
use super::contracts::{ClauseScope, FormalContractInfo, lower_proposition, lower_ranking};
use super::origins::ChiOriginTable;
use super::types::ExternalTypeContext;
use crate::body::{
    ArmGuard, AssemblyGraphBlock, AtomicOperation, Body, BorrowWindow, CallTarget, CaseSelector,
    Ceiling, CrashCeiling, Expression, ExpressionKind, MatchOperand, OperationalCeilings, Policy,
    RecordIdentity, RecordType, Selector, Signature, Statement, StorageShape, Target, Termination,
    ValueIndexExpectation, ValueType,
};
use crate::handoff::{
    ExtractedSideTableBodies, LoweredRecordMetadata, PlannedDeclaration,
    PreExtractedMachineEnvelopeMeta,
};

/// Canonical package name under which authored host declarations from the
/// receiving compilation are exposed in [`ReceivingEnvironment`].
pub const HOST_PACKAGE_NAME: &str = "host";

/// Host callable resolved for one `ResolvedHostMachineId` in a mixed compilation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostCallee {
    /// Authored `.omg` machine in `ExtractedSideTableBodies`.
    Machine(MachineId),
    /// Build-admitted boundary machine or requirement slot in `context.boundaries`.
    Boundary(BoundaryMachineId),
}

/// Exact mapping between a [`ReceivingEnvironment`] extracted from authored
/// `.omg` source and the live identities in [`ExtractedSideTableBodies`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostEnvironmentBindings {
    environment_fingerprint: u64,
    nominals: Box<[(ResolvedHostNominalId, StructuralTypeId)]>,
    machines: Box<[(ResolvedHostMachineId, HostCallee)]>,
    services: Box<[(Box<str>, ServiceId)]>,
}

impl HostEnvironmentBindings {
    #[inline]
    pub fn environment_fingerprint(&self) -> u64 {
        self.environment_fingerprint
    }

    #[inline]
    pub fn nominals(&self) -> &[(ResolvedHostNominalId, StructuralTypeId)] {
        &self.nominals
    }

    #[inline]
    pub fn machines(&self) -> &[(ResolvedHostMachineId, HostCallee)] {
        &self.machines
    }

    #[inline]
    pub fn services(&self) -> &[(Box<str>, ServiceId)] {
        &self.services
    }

    pub fn machine_callee(&self, host_id: ResolvedHostMachineId) -> Option<HostCallee> {
        self.machines
            .iter()
            .find(|(id, _)| *id == host_id)
            .map(|(_, callee)| *callee)
    }

    pub fn nominal_record(&self, host_id: ResolvedHostNominalId) -> Option<StructuralTypeId> {
        self.nominals
            .iter()
            .find(|(id, _)| *id == host_id)
            .map(|(_, record_id)| *record_id)
    }
}

/// Binding linking an authored bodyless `boundary machine` (or requirement slot)
/// stub in `.omg` source to a generated machine in `AdmittedChi`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MixedChiStubBinding {
    pub stub_name: Box<str>,
    pub chi_machine_name: Box<str>,
}

impl MixedChiStubBinding {
    pub fn new(stub_name: impl Into<Box<str>>, chi_machine_name: impl Into<Box<str>>) -> Self {
        Self {
            stub_name: stub_name.into(),
            chi_machine_name: chi_machine_name.into(),
        }
    }
}

/// Result of splicing an [`AdmittedChi`] into [`ExtractedSideTableBodies`].
#[derive(Debug, Clone)]
pub struct SplicedChiMachines {
    pub origin_table: ChiOriginTable,
    pub entry_machine: MachineId,
    pub machines: Box<[(Box<str>, MachineId)]>,
    pub bound_stubs: Box<[(Box<str>, MachineId)]>,
}

impl SplicedChiMachines {
    pub fn machine_id(&self, name: &str) -> Option<MachineId> {
        self.machines
            .iter()
            .find(|(machine_name, _)| machine_name.as_ref() == name)
            .map(|(_, machine_id)| *machine_id)
    }
}

/// Extract a live [`ReceivingEnvironment`] and exact [`HostEnvironmentBindings`]
/// from authored `.omg` declarations in [`ExtractedSideTableBodies`].
pub fn build_receiving_environment_from_extracted(
    extracted: &ExtractedSideTableBodies,
) -> (ReceivingEnvironment, HostEnvironmentBindings) {
    let mut environment = ReceivingEnvironment::new();
    let mut service_bindings: Vec<(Box<str>, ServiceId)> = Vec::new();

    // 1. Register every admitted service declared in the authored compilation.
    for (index, service_decl_opt) in extracted.pre_extracted.service_decls.iter().enumerate() {
        let Some(service_decl) = service_decl_opt else {
            continue;
        };
        if service_decl.name.is_empty() {
            continue;
        }
        let Some(service_id) = ServiceId::new((index as u64) + 1) else {
            continue;
        };
        environment.admit_service(&service_decl.name);
        service_bindings.push((service_decl.name.clone(), service_id));
    }

    // 2. Register visible authored nominal records & sums in dependency order.
    let mut nominal_bindings: Vec<(ResolvedHostNominalId, StructuralTypeId)> = Vec::new();
    let mut emitter = HostTypeEmitter::new(extracted, &mut environment, &mut nominal_bindings);
    for (record_id, _) in extracted.context.records.iter() {
        let _ = emitter.try_register_nominal(record_id);
    }

    // 3. Register visible authored helper machines from `extracted.declarations`.
    let mut machine_bindings: Vec<(ResolvedHostMachineId, HostCallee)> = Vec::new();
    let mut seen_machines: Vec<MachineId> = Vec::new();
    for declaration in &extracted.declarations {
        if declaration.state.as_ref() != "entry" || declaration.name.is_empty() {
            continue;
        }
        let machine_id = declaration.machine;
        if seen_machines.contains(&machine_id) {
            continue;
        }
        seen_machines.push(machine_id);
        let Some(signature) = extracted.signatures.get(machine_id) else {
            continue;
        };
        let formal_names = extracted
            .names
            .get(machine_id)
            .map(|row| row.formals.as_slice())
            .unwrap_or(&[]);
        let Some((params, return_type, reaches, crashes)) =
            emitter.convert_signature(signature, formal_names, &service_bindings)
        else {
            continue;
        };
        let param_refs: Vec<(&str, HostTypeId, ChiBorrowMode)> = params
            .iter()
            .map(|(name, ty, mode)| (name.as_ref(), *ty, *mode))
            .collect();
        let reach_refs: Vec<&str> = reaches.iter().map(Box::as_ref).collect();
        let host_machine_id = emitter.environment.register_machine(HostMachineSpec {
            package_name: HOST_PACKAGE_NAME,
            module_path: "",
            declaration_name: declaration.name.as_ref(),
            is_requirement_slot: false,
            is_visible: true,
            is_build_admitted: true,
            grants_declassification: false,
            parameters: &param_refs,
            return_type,
            reaches: &reach_refs,
            crashes: &crashes,
        });
        machine_bindings.push((host_machine_id, HostCallee::Machine(machine_id)));
    }

    // 4. Register Build-admitted boundary machines and requirement slots.
    for (boundary_id, boundary_source) in extracted.context.boundaries.rows.iter() {
        if boundary_source.accessor.is_some() {
            continue;
        }
        let boundary_name = boundary_source.declaration.machine_identity();
        if boundary_name.is_empty() {
            continue;
        }
        let Some((params, return_type, reaches, crashes)) =
            emitter.convert_signature(&boundary_source.signature, &[], &service_bindings)
        else {
            continue;
        };
        let param_refs: Vec<(&str, HostTypeId, ChiBorrowMode)> = params
            .iter()
            .map(|(name, ty, mode)| (name.as_ref(), *ty, *mode))
            .collect();
        let reach_refs: Vec<&str> = reaches.iter().map(Box::as_ref).collect();
        let is_requirement_slot = matches!(boundary_source.kind, BoundaryRequirementKind::Trait);
        let host_machine_id = emitter.environment.register_machine(HostMachineSpec {
            package_name: HOST_PACKAGE_NAME,
            module_path: "",
            declaration_name: boundary_name,
            is_requirement_slot,
            is_visible: true,
            is_build_admitted: true,
            grants_declassification: false,
            parameters: &param_refs,
            return_type,
            reaches: &reach_refs,
            crashes: &crashes,
        });
        machine_bindings.push((host_machine_id, HostCallee::Boundary(boundary_id)));
    }

    let environment_fingerprint = environment.fingerprint();
    let bindings = HostEnvironmentBindings {
        environment_fingerprint,
        nominals: nominal_bindings.into_boxed_slice(),
        machines: machine_bindings.into_boxed_slice(),
        services: service_bindings.into_boxed_slice(),
    };
    (environment, bindings)
}

/// Splice a sealed external [`AdmittedChi`] into an authored
/// [`ExtractedSideTableBodies`], producing ONE unified Stage 05b input judged
/// by Stage 06 (`01_lowered-program-to-checked-program`) in a single pass.
pub fn splice_admitted_chi_into_extracted(
    extracted: &mut ExtractedSideTableBodies,
    admitted: &AdmittedChi,
    environment: &ReceivingEnvironment,
    bindings: &HostEnvironmentBindings,
    bound_stubs: &[MixedChiStubBinding],
) -> Result<SplicedChiMachines, ExternalChiLowerError> {
    if admitted.environment_fingerprint() != bindings.environment_fingerprint() {
        return Err(ExternalChiLowerError::new(
            "AdmittedChi environment fingerprint does not match HostEnvironmentBindings",
            None,
        ));
    }
    if admitted.environment_fingerprint() != environment.fingerprint() {
        return Err(ExternalChiLowerError::new(
            "AdmittedChi environment fingerprint does not match ReceivingEnvironment",
            None,
        ));
    }
    let view = admitted.view();
    if view.machines.is_empty() {
        return Err(ExternalChiLowerError::new(
            "AdmittedChi contains no machines to splice",
            None,
        ));
    }
    let entry_index = view.entry_machine.unwrap_or(0) as usize;
    if entry_index >= view.machines.len() {
        return Err(ExternalChiLowerError::new(
            format!("AdmittedChi entry machine index {entry_index} is out of range"),
            None,
        ));
    }

    let mut origins = ChiOriginTable::new();
    let existing_records = std::mem::take(&mut extracted.context.records);
    let initial_record_count = existing_records.len();
    let mut types =
        ExternalTypeContext::from_extracted(view, existing_records, bindings.nominals()).map_err(
            |message| {
                // Restore host records on failure before returning.
                ExternalChiLowerError::new(message, None)
            },
        )?;
    let mut services = ServiceTable::from_bindings(bindings.services());
    let resolved_nominals = &admitted.resolved_imports().resolved_nominals;
    let resolved_machines = &admitted.resolved_imports().resolved_machines;

    // 1. Resolve imported host machines to direct `CallTarget::Machine` or
    //    `CallTarget::Boundary` targets using `HostEnvironmentBindings`.
    let mut imported_targets: Vec<CallTarget> = Vec::with_capacity(view.imported_machines.len());
    let mut imported_meta: Vec<CallableMeta> = Vec::with_capacity(view.imported_machines.len());
    for (import_index, imported) in view.imported_machines.iter().enumerate() {
        let import_origin = origins.intern(imported.origin, view);
        let host_id = *resolved_machines.get(import_index).ok_or_else(|| {
            ExternalChiLowerError::with_span(
                format!("missing resolved host machine for import {import_index}"),
                import_origin.span(),
                &origins,
            )
        })?;
        let host_callee = bindings.machine_callee(host_id).ok_or_else(|| {
            ExternalChiLowerError::with_span(
                format!(
                    "resolved host machine {} is missing from HostEnvironmentBindings",
                    host_id.0
                ),
                import_origin.span(),
                &origins,
            )
        })?;
        let host = *environment.machine(host_id).ok_or_else(|| {
            ExternalChiLowerError::with_span(
                format!(
                    "host machine {} not found in ReceivingEnvironment",
                    host_id.0
                ),
                import_origin.span(),
                &origins,
            )
        })?;
        let host_params = environment.machine_parameters(&host).ok_or_else(|| {
            ExternalChiLowerError::with_span(
                "malformed host machine parameter slice in ReceivingEnvironment",
                import_origin.span(),
                &origins,
            )
        })?;
        let mut meta_param_types = Vec::with_capacity(host_params.len());
        let mut meta_param_borrows = Vec::with_capacity(host_params.len());
        for (position, host_param) in host_params.iter().enumerate() {
            let ext_ty = types
                .lower_host_type(host_param.param_type, environment)
                .map_err(|msg| {
                    ExternalChiLowerError::with_span(msg, import_origin.span(), &origins)
                })?;
            let (_, borrow_opt) =
                lower_parameter_carrier(position, ext_ty, host_param.borrow_mode, &mut types)
                    .map_err(|msg| {
                        ExternalChiLowerError::with_span(msg, import_origin.span(), &origins)
                    })?;
            meta_param_types.push(ext_ty);
            meta_param_borrows.push(borrow_opt.map(|borrowed| borrowed.access));
        }
        let ret_ext = types
            .lower_host_type(host.return_type, environment)
            .map_err(|msg| ExternalChiLowerError::with_span(msg, import_origin.span(), &origins))?;
        let host_reaches = environment.machine_reaches(&host).ok_or_else(|| {
            ExternalChiLowerError::with_span(
                "malformed host machine reaches slice in ReceivingEnvironment",
                import_origin.span(),
                &origins,
            )
        })?;
        let mut reach_ids = Vec::with_capacity(host_reaches.len());
        for &reach_str_id in host_reaches {
            let reach_name = environment.str_text(reach_str_id).unwrap_or("");
            if !reach_name.is_empty() {
                let svc_id = services.intern(reach_name).map_err(|msg| {
                    ExternalChiLowerError::with_span(msg, import_origin.span(), &origins)
                })?;
                if !reach_ids.contains(&svc_id) {
                    reach_ids.push(svc_id);
                }
            }
        }
        reach_ids.sort_unstable();
        let target = match host_callee {
            HostCallee::Machine(machine_id) => CallTarget::Machine(machine_id),
            HostCallee::Boundary(boundary_id) => CallTarget::Boundary {
                boundary: boundary_id,
                installed_interrupt: None,
            },
        };
        imported_targets.push(target);
        imported_meta.push(CallableMeta {
            param_types: meta_param_types.into_boxed_slice(),
            param_borrows: meta_param_borrows.into_boxed_slice(),
            result_type: ret_ext,
            reaches: reach_ids.into_boxed_slice(),
        });
    }

    // 2. Pass 1: Lower all Chi machine signatures and push directly into
    //    `extracted.signatures` so recursive/cross-origin edges see final `MachineId`s.
    let mut local_machine_ids: Vec<MachineId> = Vec::with_capacity(view.machines.len());
    let mut local_meta: Vec<CallableMeta> = Vec::with_capacity(view.machines.len());
    let mut machine_names_list: Vec<(Box<str>, MachineId)> =
        Vec::with_capacity(view.machines.len());

    for (machine_index, machine) in view.machines.iter().enumerate() {
        let machine_origin = origins.intern(machine.origin, view);
        let params = machine
            .parameters
            .checked_slice(view.parameters)
            .ok_or_else(|| {
                ExternalChiLowerError::with_span(
                    format!("machine {machine_index} has invalid parameter range"),
                    machine_origin.span(),
                    &origins,
                )
            })?;
        let mut sig_params = Vec::with_capacity(params.len());
        let mut sig_borrowed = Vec::new();
        let mut meta_param_types = Vec::with_capacity(params.len());
        let mut meta_param_borrows = Vec::with_capacity(params.len());
        for (position, param) in params.iter().enumerate() {
            let ext_ty = types
                .lower_chi_type(param.param_type, view, resolved_nominals, environment)
                .map_err(|msg| {
                    ExternalChiLowerError::with_span(msg, machine_origin.span(), &origins)
                })?;
            let (carrier_vt, borrow_opt) =
                lower_parameter_carrier(position, ext_ty, param.borrow_mode, &mut types).map_err(
                    |msg| ExternalChiLowerError::with_span(msg, machine_origin.span(), &origins),
                )?;
            sig_params.push(carrier_vt);
            meta_param_types.push(ext_ty);
            if let Some(borrowed) = borrow_opt {
                meta_param_borrows.push(Some(borrowed.access));
                sig_borrowed.push(borrowed);
            } else {
                meta_param_borrows.push(None);
            }
        }
        let ret_ext = types
            .lower_chi_type(machine.return_type, view, resolved_nominals, environment)
            .map_err(|msg| {
                ExternalChiLowerError::with_span(msg, machine_origin.span(), &origins)
            })?;

        let raw_reaches = machine
            .reaches
            .checked_slice(view.reach_names)
            .ok_or_else(|| {
                ExternalChiLowerError::with_span(
                    format!("machine {machine_index} has invalid reaches range"),
                    machine_origin.span(),
                    &origins,
                )
            })?;
        let mut reach_ids = Vec::with_capacity(raw_reaches.len());
        for &reach_str_id in raw_reaches {
            let reach_name = view.str_text(reach_str_id).unwrap_or("");
            if !reach_name.is_empty() {
                let svc_id = services.intern(reach_name).map_err(|msg| {
                    ExternalChiLowerError::with_span(msg, machine_origin.span(), &origins)
                })?;
                if !reach_ids.contains(&svc_id) {
                    reach_ids.push(svc_id);
                }
            }
        }
        reach_ids.sort_unstable();

        let raw_crashes = machine
            .crashes
            .checked_slice(view.crash_causes)
            .ok_or_else(|| {
                ExternalChiLowerError::with_span(
                    format!("machine {machine_index} has invalid crashes range"),
                    machine_origin.span(),
                    &origins,
                )
            })?;
        let crashes = lower_crash_ceiling(raw_crashes);
        let termination = match machine.ranking {
            ChiRanking::None => Termination::Silent,
            ChiRanking::Term(_) | ChiRanking::Lexicographic(_) => Termination::Promised,
        };

        let mut signature = Signature {
            operational: OperationalCeilings {
                suspension: Some(false),
                blocking: Some(false),
                must_suspend: false,
                must_block: false,
                must_crash: false,
            },
            parameters: Arc::from(sig_params),
            erased: Arc::from([]),
            borrowed: Arc::from(sig_borrowed),
            result: types.value_type(ret_ext),
            membership_requires: Arc::from([]),
            membership_ensures: Arc::from([]),
            termination_premises: Arc::from([]),
            content_ensures: Arc::from([]),
            requires: Arc::from([]),
            ensures: Arc::from([]),
            crashes,
            reaches: Ceiling::Authored(reach_ids.clone()),
            invokes: Ceiling::Authored(Vec::new()),
            termination,
            ranking: None,
        };

        let formal_info =
            FormalContractInfo::from_signature(&signature, meta_param_types.clone(), ret_ext);

        let raw_requires = machine
            .requires
            .checked_slice(view.prop_lists)
            .ok_or_else(|| {
                ExternalChiLowerError::with_span(
                    format!("machine {machine_index} has invalid requires range"),
                    machine_origin.span(),
                    &origins,
                )
            })?;
        let mut lowered_requires = Vec::with_capacity(raw_requires.len());
        for &prop_id in raw_requires {
            let prop_origin = origins.intern(view.get_prop_origin(prop_id), view);
            let prop =
                lower_proposition(prop_id, ClauseScope::Requires, view, &types, &formal_info)
                    .map_err(|msg| {
                        ExternalChiLowerError::with_span(msg, prop_origin.span(), &origins)
                    })?;
            lowered_requires.push(prop);
        }
        signature.requires = Arc::from(lowered_requires);

        let raw_ensures = machine
            .ensures
            .checked_slice(view.prop_lists)
            .ok_or_else(|| {
                ExternalChiLowerError::with_span(
                    format!("machine {machine_index} has invalid ensures range"),
                    machine_origin.span(),
                    &origins,
                )
            })?;
        let mut lowered_ensures = Vec::with_capacity(raw_ensures.len());
        for &prop_id in raw_ensures {
            let prop_origin = origins.intern(view.get_prop_origin(prop_id), view);
            let prop = lower_proposition(prop_id, ClauseScope::Ensures, view, &types, &formal_info)
                .map_err(|msg| {
                    ExternalChiLowerError::with_span(msg, prop_origin.span(), &origins)
                })?;
            lowered_ensures.push(prop);
        }
        signature.ensures = Arc::from(lowered_ensures);

        signature.ranking =
            lower_ranking(machine.ranking, view, &types, &formal_info, &mut origins).map_err(
                |msg| ExternalChiLowerError::with_span(msg, machine_origin.span(), &origins),
            )?;

        let machine_id = extracted.signatures.push(signature);
        let machine_name = view.str_text(machine.name).unwrap_or("chi_machine");
        local_machine_ids.push(machine_id);
        local_meta.push(CallableMeta {
            param_types: meta_param_types.into_boxed_slice(),
            param_borrows: meta_param_borrows.into_boxed_slice(),
            result_type: ret_ext,
            reaches: reach_ids.into_boxed_slice(),
        });
        machine_names_list.push((Box::from(machine_name), machine_id));
    }

    // 3. Pass 2: Lower each Chi machine body and append into `extracted.bodies`
    //    and all parallel `MachineId`-indexed metadata tables.
    let mut names_table: IdTable<MachineId, MachineNames> = {
        let mut rebuilt = IdTable::default();
        for (_, row) in extracted.names.iter() {
            rebuilt.push(row.clone());
        }
        rebuilt
    };

    for (machine_index, machine) in view.machines.iter().enumerate() {
        let machine_id = local_machine_ids[machine_index];
        let machine_origin = origins.intern(machine.origin, view);
        let machine_name = view.str_text(machine.name).unwrap_or("chi_machine");
        let params = machine
            .parameters
            .checked_slice(view.parameters)
            .expect("validated parameters");
        let formal_names: Vec<Box<str>> = params
            .iter()
            .map(|param| Box::from(view.str_text(param.name).unwrap_or("param")))
            .collect();
        let view_params: Vec<(Box<str>, bool, bool)> = params
            .iter()
            .map(|param| {
                let name = Box::from(view.str_text(param.name).unwrap_or("param"));
                let is_mut = matches!(param.borrow_mode, ChiBorrowMode::MutableBorrow);
                (name, false, is_mut)
            })
            .collect();
        let signature = extracted
            .signatures
            .get(machine_id)
            .expect("registered Chi signature");
        let body = {
            let mut body_builder = MachineBodyBuilder::new_for_machine(
                view,
                environment,
                resolved_nominals,
                &mut types,
                &mut origins,
                &local_machine_ids,
                &local_meta,
                &imported_targets,
                &imported_meta,
                machine,
                machine_index,
                signature,
            );
            body_builder.lower_machine_body()?
        };

        let pushed_body_id = extracted.bodies.push(body);
        debug_assert_eq!(pushed_body_id, machine_id);

        let pushed_relax_id = extracted.binder_crash_relaxations.push([false, false]);
        debug_assert_eq!(pushed_relax_id, machine_id);

        let pushed_meta_id =
            extracted
                .pre_extracted
                .machine_envelopes_meta
                .push(PreExtractedMachineEnvelopeMeta {
                    // Acyclic Chi machines derive `Terminates` iff every callee
                    // terminates; cyclic Chi machines still require a Stage 06
                    // `terminates by` ranking and never derive `Terminates`.
                    eligible_private_decl: true,
                    open_conformance_error: false,
                    infer_entries: false,
                    infer_parameters: false,
                    authored_invocations: None,
                });
        debug_assert_eq!(pushed_meta_id, machine_id);

        let pushed_source_id = extracted
            .pre_extracted
            .provider_roots
            .machine_sources
            .push(None);
        debug_assert_eq!(pushed_source_id, machine_id);

        let pushed_view_params_id = extracted
            .pre_extracted
            .views
            .machine_parameters
            .push(view_params);
        debug_assert_eq!(pushed_view_params_id, machine_id);

        extracted.declarations.push(PlannedDeclaration {
            member_path: Some(Arc::from(format!("chi::{machine_name}"))),
            machine: machine_id,
            origin: Some(machine_origin),
            name: Arc::from(machine_name),
            state: Arc::from("entry"),
            nominal: None,
            scalar: None,
        });

        let pushed_names_id = names_table.push(MachineNames {
            machine: Box::from(machine_name),
            declared: machine_origin.span(),
            state: Box::from("entry"),
            formals: formal_names,
            ..MachineNames::default()
        });
        debug_assert_eq!(pushed_names_id, machine_id);
    }

    extracted.names = names_table.into();

    // 4. Restore the unified `records` table back into `extracted.context.records`
    //    and keep `record_metadata` and `record_declarations` synchronized.
    let final_record_count = types.records.len();
    extracted.context.records = types.records;
    extracted
        .record_declarations
        .extend(types.record_declarations);
    for _ in initial_record_count..final_record_count {
        extracted
            .context
            .record_metadata
            .push(LoweredRecordMetadata::default());
    }

    // Ensure any newly interned service names (if any) have matching slots in
    // `pre_extracted.service_decls`.
    for (svc_name, svc_id) in &services.entries {
        let slot = (svc_id.get() as usize).saturating_sub(1);
        if extracted.pre_extracted.service_decls.len() <= slot {
            extracted
                .pre_extracted
                .service_decls
                .resize_with(slot + 1, || None);
        }
        if extracted.pre_extracted.service_decls[slot].is_none() {
            extracted.pre_extracted.service_decls[slot] =
                Some(crate::handoff::PreExtractedServiceDecl {
                    name: svc_name.clone(),
                    revision_opt: None,
                    parents: Vec::new(),
                    parent_names: Vec::new(),
                    package_owner: None,
                    core_revision: None,
                    build_companion: false,
                });
        }
    }

    // 5. Validate and bind authored Source -> Chi boundary stubs, rewrite all
    //    calls across `extracted.bodies`, and remove bound stubs from
    //    `extracted.context.boundaries`.
    let bound_stub_records =
        bind_and_rewrite_stubs(extracted, &machine_names_list, bound_stubs, &origins)?;

    // Splicing external Chi invalidates any frozen prelude tail shortcut.
    extracted.frozen_tail_hit = None;
    extracted.pending_tail_range = None;

    Ok(SplicedChiMachines {
        origin_table: origins,
        entry_machine: local_machine_ids[entry_index],
        machines: machine_names_list.into_boxed_slice(),
        bound_stubs: bound_stub_records.into_boxed_slice(),
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BoundaryRemap {
    BoundToMachine(MachineId),
    Kept(BoundaryMachineId),
}

fn bind_and_rewrite_stubs(
    extracted: &mut ExtractedSideTableBodies,
    chi_machines: &[(Box<str>, MachineId)],
    bound_stubs: &[MixedChiStubBinding],
    origins: &ChiOriginTable,
) -> Result<Vec<(Box<str>, MachineId)>, ExternalChiLowerError> {
    if bound_stubs.is_empty() {
        return Ok(Vec::new());
    }

    let mut resolved_pairs: Vec<(BoundaryMachineId, MachineId, Box<str>)> =
        Vec::with_capacity(bound_stubs.len());

    for binding in bound_stubs {
        let stub_name = binding.stub_name.as_ref();
        let chi_name = binding.chi_machine_name.as_ref();

        // Locate the unique authored boundary stub by name (fail closed on 0 or >1).
        let mut matched_boundaries = Vec::new();
        for (boundary_id, boundary_source) in extracted.context.boundaries.rows.iter() {
            let display_match = extracted
                .context
                .boundary_display_names
                .iter()
                .any(|(id, name)| *id == boundary_id && name.as_ref() == stub_name);
            if boundary_source.declaration.machine_identity() == stub_name
                || boundary_source.declaration.callable.as_ref() == stub_name
                || display_match
            {
                matched_boundaries.push(boundary_id);
            }
        }
        let stub_boundary_id = match matched_boundaries.as_slice() {
            [] => {
                return Err(ExternalChiLowerError::new(
                    format!(
                        "bound stub `{stub_name}` does not match any authored boundary machine"
                    ),
                    None,
                ));
            }
            [single] => *single,
            _ => {
                return Err(ExternalChiLowerError::new(
                    format!("bound stub `{stub_name}` is ambiguous across authored boundaries"),
                    None,
                ));
            }
        };
        if resolved_pairs
            .iter()
            .any(|(existing_id, _, _)| *existing_id == stub_boundary_id)
        {
            return Err(ExternalChiLowerError::new(
                format!("authored boundary stub `{stub_name}` was bound more than once"),
                None,
            ));
        }

        // Locate the unique target Chi machine by name (fail closed on 0 or >1).
        let mut matched_chi = Vec::new();
        for (name, machine_id) in chi_machines {
            if name.as_ref() == chi_name {
                matched_chi.push(*machine_id);
            }
        }
        let chi_machine_id = match matched_chi.as_slice() {
            [] => {
                return Err(ExternalChiLowerError::new(
                    format!("bound stub `{stub_name}` targets unknown Chi machine `{chi_name}`"),
                    None,
                ));
            }
            [single] => *single,
            _ => {
                return Err(ExternalChiLowerError::new(
                    format!("bound stub `{stub_name}` targets ambiguous Chi machine `{chi_name}`"),
                    None,
                ));
            }
        };

        // Fail-closed signature & effect-ceiling compatibility verification.
        let stub_signature = extracted
            .context
            .boundaries
            .signature(stub_boundary_id)
            .ok_or_else(|| {
                ExternalChiLowerError::new(
                    format!("authored boundary stub `{stub_name}` is missing a signature"),
                    None,
                )
            })?;
        let chi_signature = extracted.signatures.get(chi_machine_id).ok_or_else(|| {
            ExternalChiLowerError::new(
                format!("Chi machine `{chi_name}` is missing a lowered signature"),
                None,
            )
        })?;
        verify_stub_signature_match(
            stub_name,
            chi_name,
            stub_signature,
            chi_signature,
            &extracted.context.records,
        )
        .map_err(|message| ExternalChiLowerError::with_span(message, None, origins))?;

        resolved_pairs.push((stub_boundary_id, chi_machine_id, binding.stub_name.clone()));
    }

    // Rebuild `extracted.context.boundaries.rows` removing every bound stub,
    // recording the dense remap table for all old `BoundaryMachineId`s.
    let old_boundaries = std::mem::take(&mut extracted.context.boundaries.rows);
    let mut remap: Vec<BoundaryRemap> = Vec::with_capacity(old_boundaries.len());
    let mut new_boundaries = IdTable::default();
    for (old_id, boundary_source) in old_boundaries.into_rows() {
        if let Some(&(_, chi_machine_id, _)) = resolved_pairs
            .iter()
            .find(|(bound_id, _, _)| *bound_id == old_id)
        {
            remap.push(BoundaryRemap::BoundToMachine(chi_machine_id));
        } else {
            let new_id = new_boundaries.push(boundary_source);
            remap.push(BoundaryRemap::Kept(new_id));
        }
    }
    extracted.context.boundaries.rows = new_boundaries;

    // Rewrite every `CallTarget::Boundary` across all bodies in `extracted.bodies`.
    for (_, body) in extracted.bodies.iter_mut() {
        rewrite_body_boundaries(body, &remap)?;
    }

    // Remap (or prune bound stubs from) every secondary table holding `BoundaryMachineId`.
    remap_secondary_boundary_tables(extracted, &remap);

    Ok(resolved_pairs
        .into_iter()
        .map(|(_, chi_id, stub_name)| (stub_name, chi_id))
        .collect())
}

fn verify_stub_signature_match(
    stub_name: &str,
    chi_name: &str,
    stub: &Signature,
    chi: &Signature,
    records: &IdTable<StructuralTypeId, RecordType>,
) -> Result<(), String> {
    if !stub.erased.is_empty() || !chi.erased.is_empty() {
        return Err(format!(
            "bound stub `{stub_name}` -> `{chi_name}` cannot bind erased parameters"
        ));
    }
    if stub.parameters.len() != chi.parameters.len() {
        return Err(format!(
            "bound stub `{stub_name}` expects {} parameters, but Chi machine `{chi_name}` has {}",
            stub.parameters.len(),
            chi.parameters.len()
        ));
    }
    for position in 0..stub.parameters.len() {
        let stub_borrow = stub
            .borrowed(position)
            .map(|row| (row.access, row.referent));
        let chi_borrow = chi.borrowed(position).map(|row| (row.access, row.referent));
        if stub_borrow != chi_borrow {
            return Err(format!(
                "bound stub `{stub_name}` parameter #{position} borrow mode {stub_borrow:?} does not match Chi machine `{chi_name}` ({chi_borrow:?})"
            ));
        }
        let is_slice_param = matches!(stub_borrow, Some((_, crate::body::BorrowedReferent::Slice)));
        if !value_types_match(
            stub.parameters[position],
            chi.parameters[position],
            records,
            is_slice_param,
        ) {
            return Err(format!(
                "bound stub `{stub_name}` parameter #{position} type does not match Chi machine `{chi_name}`"
            ));
        }
    }
    match (stub.result, chi.result) {
        (None, None) => {}
        (Some(stub_res), Some(chi_res)) if value_types_match(stub_res, chi_res, records, false) => {
        }
        _ => {
            return Err(format!(
                "bound stub `{stub_name}` return type does not match Chi machine `{chi_name}`"
            ));
        }
    }

    // Fail-closed `reaches` ceiling equality check. Bodyless authored stubs with
    // omitted `reaches` clauses default to empty reach (`reaches none`).
    let stub_reaches = extract_stub_reaches(&stub.reaches);
    let chi_reaches = extract_authored_reaches(&chi.reaches).ok_or_else(|| {
        format!("Chi machine `{chi_name}` must have an explicit authored `reaches` ceiling")
    })?;
    if stub_reaches != chi_reaches {
        return Err(format!(
            "bound stub `{stub_name}` `reaches` ceiling {stub_reaches:?} does not match Chi machine `{chi_name}` ({chi_reaches:?})"
        ));
    }

    // Fail-closed `crashes` ceiling equality check. Bodyless authored stubs with
    // omitted `crashes` clauses default to empty crash routes.
    let stub_crashes = extract_stub_crashes(&stub.crashes);
    let chi_crashes = extract_authored_crashes(&chi.crashes).ok_or_else(|| {
        format!("Chi machine `{chi_name}` must have an explicit authored `crashes` ceiling")
    })?;
    if stub_crashes != chi_crashes {
        return Err(format!(
            "bound stub `{stub_name}` `crashes` ceiling {stub_crashes:?} does not match Chi machine `{chi_name}` ({chi_crashes:?})"
        ));
    }

    Ok(())
}

fn value_types_match(
    left: ValueType,
    right: ValueType,
    records: &IdTable<StructuralTypeId, RecordType>,
    is_slice_param: bool,
) -> bool {
    match (left, right) {
        (ValueType::Scalar(left_sc, left_q), ValueType::Scalar(right_sc, right_q)) => {
            left_sc == right_sc && left_q == right_q
        }
        (ValueType::Record(left_id, left_q, _), ValueType::Record(right_id, right_q, _)) => {
            if left_q != right_q {
                return false;
            }
            if left_id == right_id {
                return true;
            }
            // Allow matching structural views/arrays/references only when they share
            // the exact same structural shape (never merge distinct nominal types!).
            let (Some(left_rec), Some(right_rec)) = (records.get(left_id), records.get(right_id))
            else {
                return false;
            };
            if !matches!(
                (
                    &left_rec.declaration_identity,
                    &right_rec.declaration_identity
                ),
                (RecordIdentity::Structural, RecordIdentity::Structural)
            ) {
                return false;
            }
            if left_rec.multiplicity == right_rec.multiplicity && left_rec.shape == right_rec.shape
            {
                return true;
            }
            // For borrowed slice formal parameters (`@mutable [T]` / `@[T]`),
            // `source-to-chi` stores the bare inner `[T]` descriptor (`access: None`)
            // on `Signature::parameters` while `Signature::borrowed` carries the exact
            // `ReferenceAccess`, whereas external Chi stores `access: Some(...)`.
            if is_slice_param {
                match (&left_rec.shape, &right_rec.shape) {
                    (
                        StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. }),
                        StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. }),
                    ) => return true,
                    (
                        StorageShape::ElementView {
                            element: left_elem,
                            qualification: left_qual,
                            ..
                        },
                        StorageShape::ElementView {
                            element: right_elem,
                            qualification: right_qual,
                            ..
                        },
                    ) => return left_elem == right_elem && left_qual == right_qual,
                    _ => {}
                }
            }
            false
        }
        (ValueType::Scalar(..), ValueType::Record(..))
        | (ValueType::Record(..), ValueType::Scalar(..)) => false,
    }
}

fn extract_stub_reaches(ceiling: &Ceiling) -> Vec<ServiceId> {
    match ceiling {
        Ceiling::Authored(list) => {
            let mut sorted = list.clone();
            sorted.sort_unstable();
            sorted.dedup();
            sorted
        }
        Ceiling::Inferred => Vec::new(),
    }
}

fn extract_stub_crashes(ceiling: &CrashCeiling) -> Vec<CrashCause> {
    match ceiling {
        CrashCeiling::DeclaredNone | CrashCeiling::Inferred => Vec::new(),
        CrashCeiling::Authored(routes) => {
            let mut causes: Vec<CrashCause> = routes.iter().map(|row| row.cause).collect();
            causes.sort_unstable();
            causes.dedup();
            causes
        }
    }
}

fn extract_authored_reaches(ceiling: &Ceiling) -> Option<Vec<ServiceId>> {
    match ceiling {
        Ceiling::Authored(list) => {
            let mut sorted = list.clone();
            sorted.sort_unstable();
            sorted.dedup();
            Some(sorted)
        }
        Ceiling::Inferred => None,
    }
}

fn extract_authored_crashes(ceiling: &CrashCeiling) -> Option<Vec<CrashCause>> {
    match ceiling {
        CrashCeiling::DeclaredNone => Some(Vec::new()),
        CrashCeiling::Authored(routes) => {
            let mut causes: Vec<CrashCause> = routes.iter().map(|row| row.cause).collect();
            causes.sort_unstable();
            causes.dedup();
            Some(causes)
        }
        CrashCeiling::Inferred => None,
    }
}

fn lookup_remap(
    remap: &[BoundaryRemap],
    boundary: BoundaryMachineId,
) -> Result<BoundaryRemap, ExternalChiLowerError> {
    let slot = (boundary.get() as usize).saturating_sub(1);
    remap.get(slot).copied().ok_or_else(|| {
        ExternalChiLowerError::new(
            format!(
                "BoundaryMachineId({}) out of range during stub rewrite",
                boundary.get()
            ),
            None,
        )
    })
}

fn kept_boundary(
    remap: &[BoundaryRemap],
    boundary: BoundaryMachineId,
) -> Option<BoundaryMachineId> {
    let slot = (boundary.get() as usize).saturating_sub(1);
    match remap.get(slot).copied() {
        Some(BoundaryRemap::Kept(new_id)) => Some(new_id),
        Some(BoundaryRemap::BoundToMachine(_)) | None => None,
    }
}

fn remap_secondary_boundary_tables(
    extracted: &mut ExtractedSideTableBodies,
    remap: &[BoundaryRemap],
) {
    extracted
        .context
        .boundary_display_names
        .retain_mut(|(id, _)| {
            let Some(new_id) = kept_boundary(remap, *id) else {
                return false;
            };
            *id = new_id;
            true
        });
    extracted.context.lowered_requirements.retain_mut(|row| {
        let Some(new_id) = kept_boundary(remap, row.boundary) else {
            return false;
        };
        row.boundary = new_id;
        true
    });
    extracted.context.build_requests.retain_mut(|(id, _, _)| {
        let Some(new_id) = kept_boundary(remap, *id) else {
            return false;
        };
        *id = new_id;
        true
    });
    extracted.context.build_protocols.retain_mut(|(id, _)| {
        let Some(new_id) = kept_boundary(remap, *id) else {
            return false;
        };
        *id = new_id;
        true
    });
    extracted.context.numeric_boundaries.retain_mut(|(id, _)| {
        let Some(new_id) = kept_boundary(remap, *id) else {
            return false;
        };
        *id = new_id;
        true
    });
    extracted
        .context
        .activation_applications
        .retain_mut(|(id, _)| {
            let Some(new_id) = kept_boundary(remap, *id) else {
                return false;
            };
            *id = new_id;
            true
        });
    extracted.context.delegated_boundaries.retain_mut(|row| {
        let Some(new_id) = kept_boundary(remap, row.boundary_id) else {
            return false;
        };
        row.boundary_id = new_id;
        true
    });
    extracted
        .context
        .disambiguated_boundaries
        .retain_mut(|(id, _)| {
            let Some(new_id) = kept_boundary(remap, *id) else {
                return false;
            };
            *id = new_id;
            true
        });
    extracted
        .context
        .specialized_boundary_methods
        .retain_mut(|row| {
            let Some(new_id) = kept_boundary(remap, row.boundary_id) else {
                return false;
            };
            row.boundary_id = new_id;
            true
        });
    let old_sym_map = std::mem::take(&mut extracted.context.symbol_to_boundary);
    let mut new_sym_map = arena::FlatFnvMap::with_capacity(old_sym_map.len());
    for (symbol_id, old_boundary_id) in old_sym_map.iter() {
        if let Some(new_id) = kept_boundary(remap, *old_boundary_id) {
            new_sym_map.insert(*symbol_id, new_id);
        }
    }
    extracted.context.symbol_to_boundary = new_sym_map;

    extracted
        .pre_extracted
        .provider_roots
        .boundary_sources
        .retain_mut(|(id, _)| {
            let Some(new_id) = kept_boundary(remap, *id) else {
                return false;
            };
            *id = new_id;
            true
        });
    for member in &mut extracted.pre_extracted.provider_roots.conformance_members {
        if let Some(old_id) = member.boundary_id {
            member.boundary_id = kept_boundary(remap, old_id);
        }
    }
    extracted
        .pre_extracted
        .provider_roots
        .specialized_boundary_operands
        .retain_mut(|(id, _)| {
            let Some(new_id) = kept_boundary(remap, *id) else {
                return false;
            };
            *id = new_id;
            true
        });
    extracted
        .pre_extracted
        .provider_roots
        .native_callbacks
        .retain_mut(|cb| {
            let (Some(reg), Some(inb)) = (
                kept_boundary(remap, cb.registrar_boundary),
                kept_boundary(remap, cb.inbound_boundary),
            ) else {
                return false;
            };
            cb.registrar_boundary = reg;
            cb.inbound_boundary = inb;
            true
        });
    extracted
        .pre_extracted
        .task_runtime_workers
        .retain_mut(|(id, _)| {
            let Some(new_id) = kept_boundary(remap, *id) else {
                return false;
            };
            *id = new_id;
            true
        });
    extracted
        .pre_extracted
        .post_storage_sources
        .native_callbacks
        .retain_mut(|row| {
            let (Some(reg), Some(inb)) = (
                kept_boundary(remap, row.callback.registrar_boundary),
                kept_boundary(remap, row.callback.inbound_boundary),
            ) else {
                return false;
            };
            row.callback.registrar_boundary = reg;
            row.callback.inbound_boundary = inb;
            true
        });
    extracted.wasm_members.retain_mut(|member| {
        let (Some(req), Some(imp)) = (
            kept_boundary(remap, member.requirement),
            kept_boundary(remap, member.implementation),
        ) else {
            return false;
        };
        member.requirement = req;
        member.implementation = imp;
        true
    });
}

fn rewrite_body_boundaries(
    body: &mut Body,
    remap: &[BoundaryRemap],
) -> Result<(), ExternalChiLowerError> {
    for statement in Arc::make_mut(&mut body.statements) {
        rewrite_statement_boundaries(statement, remap)?;
    }
    Ok(())
}

fn rewrite_statement_boundaries(
    statement: &mut Statement,
    remap: &[BoundaryRemap],
) -> Result<(), ExternalChiLowerError> {
    match statement {
        Statement::AssemblyRegister { .. }
        | Statement::CaptureReference { .. }
        | Statement::Declare { .. } => Ok(()),
        Statement::RegisterAccess { inputs, .. } => {
            for input in Arc::make_mut(inputs) {
                rewrite_expression_boundaries(input, remap)?;
            }
            Ok(())
        }
        Statement::GlobalDescriptorTable { operand, .. } | Statement::FxState { operand, .. } => {
            rewrite_expression_boundaries(operand, remap)
        }
        Statement::PrivilegeExit {
            operands,
            frame,
            restored_registers,
            ..
        } => {
            for operand in Arc::make_mut(operands) {
                rewrite_expression_boundaries(operand, remap)?;
            }
            if let Some((expr, _)) = frame {
                rewrite_expression_boundaries(expr, remap)?;
            }
            if let Some((expr, _)) = restored_registers {
                rewrite_expression_boundaries(expr, remap)?;
            }
            Ok(())
        }
        Statement::AssemblyGraph { blocks, .. } => {
            for block in Arc::make_mut(blocks) {
                rewrite_assembly_block_boundaries(block, remap)?;
            }
            Ok(())
        }
        Statement::Bind { value, .. } | Statement::Observe { value, .. } => {
            rewrite_expression_boundaries(value, remap)
        }
        Statement::Witness { term, .. } => rewrite_expression_boundaries(term, remap),
        Statement::Decompose { subject } | Statement::ProveCase { subject, .. } => {
            rewrite_expression_boundaries(subject, remap)
        }
        Statement::Store {
            destination, value, ..
        } => {
            rewrite_expression_boundaries(destination, remap)?;
            rewrite_expression_boundaries(value, remap)
        }
        Statement::Evaluate { expression, .. } => rewrite_expression_boundaries(expression, remap),
        Statement::Dispatch {
            subject,
            arms,
            default,
            ..
        } => {
            rewrite_expression_boundaries(subject, remap)?;
            for (selector, target, _) in Arc::make_mut(arms) {
                rewrite_case_selector_boundaries(selector, remap)?;
                rewrite_target_boundaries(target, remap)?;
            }
            if let Some((target, _)) = default {
                rewrite_target_boundaries(target, remap)?;
            }
            Ok(())
        }
        Statement::Arm { guard, target, .. } => {
            match guard {
                ArmGuard::Always => {}
                ArmGuard::When(cond) | ArmGuard::Final(cond) => {
                    rewrite_expression_boundaries(cond, remap)?;
                }
            }
            rewrite_target_boundaries(target, remap)
        }
    }
}

fn rewrite_assembly_block_boundaries(
    block: &mut AssemblyGraphBlock,
    remap: &[BoundaryRemap],
) -> Result<(), ExternalChiLowerError> {
    for statement in Arc::make_mut(&mut block.statements) {
        rewrite_statement_boundaries(statement, remap)?;
    }
    Ok(())
}

fn rewrite_target_boundaries(
    target: &mut Target,
    remap: &[BoundaryRemap],
) -> Result<(), ExternalChiLowerError> {
    match target {
        Target::AssemblyReturn(_, expr) | Target::Value(expr) => {
            rewrite_expression_boundaries(expr, remap)
        }
        Target::Unit | Target::Crash(_) => Ok(()),
    }
}

fn rewrite_case_selector_boundaries(
    selector: &mut CaseSelector,
    remap: &[BoundaryRemap],
) -> Result<(), ExternalChiLowerError> {
    if let Some(cond) = &mut selector.condition {
        rewrite_expression_boundaries(Arc::make_mut(cond), remap)?;
    }
    Ok(())
}

fn rewrite_expression_boundaries(
    expr: &mut Expression,
    remap: &[BoundaryRemap],
) -> Result<(), ExternalChiLowerError> {
    match &mut expr.kind {
        ExpressionKind::CpuSupports(_)
        | ExpressionKind::SavedSubject(_)
        | ExpressionKind::Integer(_)
        | ExpressionKind::WideInteger(_)
        | ExpressionKind::Float(_)
        | ExpressionKind::Boolean(_)
        | ExpressionKind::Zero
        | ExpressionKind::MachineValue { .. }
        | ExpressionKind::ByteLiteral(_)
        | ExpressionKind::ScalarApplication { .. }
        | ExpressionKind::Slot(_)
        | ExpressionKind::NativeCodeLayout { .. }
        | ExpressionKind::MachineAddress { .. } => Ok(()),

        ExpressionKind::DescriptorControl(operation) => {
            use crate::body::DescriptorControlOperation::*;
            match operation {
                ReadTaskRegister { .. } | ReadSegmentSelector { .. } => Ok(()),
                ReloadSegmentDescriptors {
                    gdt,
                    selector,
                    scratch,
                    ..
                } => {
                    rewrite_expression_boundaries(Arc::make_mut(gdt), remap)?;
                    rewrite_expression_boundaries(Arc::make_mut(selector), remap)?;
                    rewrite_expression_boundaries(Arc::make_mut(scratch), remap)
                }
                ActivateTaskRegister {
                    gdt,
                    task_state,
                    selector,
                    scratch,
                    ..
                } => {
                    rewrite_expression_boundaries(Arc::make_mut(gdt), remap)?;
                    rewrite_expression_boundaries(Arc::make_mut(task_state), remap)?;
                    rewrite_expression_boundaries(Arc::make_mut(selector), remap)?;
                    rewrite_expression_boundaries(Arc::make_mut(scratch), remap)
                }
            }
        }
        ExpressionKind::ScalarSelect {
            condition,
            when_true,
            when_false,
        } => {
            rewrite_expression_boundaries(Arc::make_mut(condition), remap)?;
            rewrite_expression_boundaries(Arc::make_mut(when_true), remap)?;
            rewrite_expression_boundaries(Arc::make_mut(when_false), remap)
        }
        ExpressionKind::ScalarClassify(inner)
        | ExpressionKind::ScalarDeclassify { value: inner, .. }
        | ExpressionKind::ReclassifyStorage(inner)
        | ExpressionKind::StorageLocation { place: inner, .. }
        | ExpressionKind::CollectionMeasure { base: inner, .. }
        | ExpressionKind::ByteSequencePredicate { base: inner, .. }
        | ExpressionKind::CollectionFixedArray { base: inner, .. }
        | ExpressionKind::CollectionView { base: inner, .. }
        | ExpressionKind::OwnedTemporary { value: inner, .. }
        | ExpressionKind::Field { base: inner, .. }
        | ExpressionKind::Payload { base: inner, .. }
        | ExpressionKind::IsCase { subject: inner, .. }
        | ExpressionKind::Not(inner)
        | ExpressionKind::BitwiseNot(inner)
        | ExpressionKind::IntegerBitOp { operand: inner, .. }
        | ExpressionKind::Cast(inner)
        | ExpressionKind::Requalify(inner)
        | ExpressionKind::Establish { operand: inner, .. }
        | ExpressionKind::EstablishAccessReference { place: inner, .. }
        | ExpressionKind::Referent(inner)
        | ExpressionKind::EstablishActivationClaim {
            committed: inner, ..
        }
        | ExpressionKind::ReleaseActivationClaim { claim: inner } => {
            rewrite_expression_boundaries(Arc::make_mut(inner), remap)
        }
        ExpressionKind::Atomic(atomic_op) => match atomic_op {
            AtomicOperation::Fence(_) => Ok(()),
            AtomicOperation::Access(access) => {
                rewrite_expression_boundaries(Arc::make_mut(&mut access.place), remap)?;
                for operand in Arc::make_mut(&mut access.operands) {
                    rewrite_expression_boundaries(operand, remap)?;
                }
                Ok(())
            }
        },
        ExpressionKind::RegisterAccess { inputs, .. } => {
            for input in Arc::make_mut(inputs) {
                rewrite_expression_boundaries(input, remap)?;
            }
            Ok(())
        }
        ExpressionKind::TheoremApplication {
            arguments, sums, ..
        } => {
            for arg in Arc::make_mut(arguments) {
                rewrite_expression_boundaries(arg, remap)?;
            }
            for sum in Arc::make_mut(sums) {
                rewrite_expression_boundaries(sum, remap)?;
            }
            Ok(())
        }
        ExpressionKind::TestMembership {
            subject, predicate, ..
        } => {
            rewrite_expression_boundaries(Arc::make_mut(subject), remap)?;
            rewrite_expression_boundaries(Arc::make_mut(predicate), remap)
        }
        ExpressionKind::PackedInteger { operands, .. }
        | ExpressionKind::CpuHint { operands, .. } => {
            for operand in Arc::make_mut(operands) {
                rewrite_expression_boundaries(operand, remap)?;
            }
            Ok(())
        }
        ExpressionKind::ByteElement { base, index, .. }
        | ExpressionKind::ByteWordLoad { base, index, .. }
        | ExpressionKind::Index { base, index, .. } => {
            rewrite_expression_boundaries(Arc::make_mut(base), remap)?;
            rewrite_expression_boundaries(Arc::make_mut(index), remap)
        }
        ExpressionKind::ByteWordStore {
            base, index, value, ..
        } => {
            rewrite_expression_boundaries(Arc::make_mut(base), remap)?;
            rewrite_expression_boundaries(Arc::make_mut(index), remap)?;
            rewrite_expression_boundaries(Arc::make_mut(value), remap)
        }
        ExpressionKind::CollectionSubslice {
            base, start, end, ..
        } => {
            rewrite_expression_boundaries(Arc::make_mut(base), remap)?;
            if let Some(start_expr) = start {
                rewrite_expression_boundaries(Arc::make_mut(start_expr), remap)?;
            }
            if let Some(end_expr) = end {
                rewrite_expression_boundaries(Arc::make_mut(end_expr), remap)?;
            }
            Ok(())
        }
        ExpressionKind::Array { elements } => {
            for element in Arc::make_mut(elements) {
                rewrite_expression_boundaries(element, remap)?;
            }
            Ok(())
        }
        ExpressionKind::Record { fields, erased, .. }
        | ExpressionKind::Case { fields, erased, .. } => {
            for (_, field_expr) in Arc::make_mut(fields) {
                rewrite_expression_boundaries(field_expr, remap)?;
            }
            for (_, erased_expr) in Arc::make_mut(erased) {
                rewrite_expression_boundaries(erased_expr, remap)?;
            }
            Ok(())
        }
        ExpressionKind::Match {
            subjects,
            arms,
            default,
        } => {
            for MatchOperand { value, .. } in Arc::make_mut(subjects) {
                rewrite_expression_boundaries(value, remap)?;
            }
            for (selector, arm_expr) in Arc::make_mut(arms) {
                match selector {
                    Selector::Case(case_sel) => {
                        rewrite_case_selector_boundaries(case_sel, remap)?;
                    }
                    Selector::Value(val) | Selector::Guard(val) => {
                        rewrite_expression_boundaries(val, remap)?;
                    }
                }
                rewrite_expression_boundaries(arm_expr, remap)?;
            }
            if let Some(default_expr) = default {
                rewrite_expression_boundaries(Arc::make_mut(default_expr), remap)?;
            }
            Ok(())
        }
        ExpressionKind::Block { statements, value } => {
            for statement in Arc::make_mut(statements) {
                rewrite_statement_boundaries(statement, remap)?;
            }
            if let Some(val_expr) = value {
                rewrite_expression_boundaries(Arc::make_mut(val_expr), remap)?;
            }
            Ok(())
        }
        ExpressionKind::Strict { left, right, .. }
        | ExpressionKind::ShortCircuit { left, right, .. } => {
            rewrite_expression_boundaries(Arc::make_mut(left), remap)?;
            rewrite_expression_boundaries(Arc::make_mut(right), remap)
        }
        ExpressionKind::RequireValueIndices { operand, indices } => {
            rewrite_expression_boundaries(Arc::make_mut(operand), remap)?;
            for (_, expectation) in Arc::make_mut(indices) {
                match expectation {
                    ValueIndexExpectation::Expression(idx_expr) => {
                        rewrite_expression_boundaries(idx_expr, remap)?;
                    }
                    ValueIndexExpectation::SameAsSlot(_) => {}
                }
            }
            Ok(())
        }
        ExpressionKind::Borrow { place, window, .. } => {
            rewrite_expression_boundaries(Arc::make_mut(place), remap)?;
            if let Some(window_val) = window {
                match window_val {
                    BorrowWindow::Fixed { .. } => {}
                    BorrowWindow::Runtime { start, end } => {
                        rewrite_expression_boundaries(Arc::make_mut(start), remap)?;
                        rewrite_expression_boundaries(Arc::make_mut(end), remap)?;
                    }
                }
            }
            Ok(())
        }
        ExpressionKind::NativeBorrow {
            operand,
            element_count,
            ..
        } => {
            rewrite_expression_boundaries(Arc::make_mut(operand), remap)?;
            if let Some(count_expr) = element_count {
                rewrite_expression_boundaries(Arc::make_mut(count_expr), remap)?;
            }
            Ok(())
        }
        ExpressionKind::Call {
            callee,
            arguments,
            designated,
            ..
        } => {
            match callee {
                CallTarget::Machine(_) => {}
                CallTarget::Selected { callable, .. } => {
                    rewrite_expression_boundaries(Arc::make_mut(callable), remap)?;
                }
                CallTarget::Boundary {
                    boundary,
                    installed_interrupt,
                } => match lookup_remap(remap, *boundary)? {
                    BoundaryRemap::BoundToMachine(machine_id) => {
                        if installed_interrupt.is_some() {
                            return Err(ExternalChiLowerError::new(
                                "cannot bind an interrupt-installed boundary stub to a Chi machine",
                                None,
                            ));
                        }
                        *callee = CallTarget::Machine(machine_id);
                        *designated = None;
                    }
                    BoundaryRemap::Kept(new_boundary_id) => {
                        *boundary = new_boundary_id;
                    }
                },
            }
            for argument in Arc::make_mut(arguments) {
                rewrite_expression_boundaries(argument, remap)?;
            }
            Ok(())
        }
    }
}

/// Helper converting authored `chi_internal` nominal records, sums, and value
/// types into `chi_admission::ReceivingEnvironment` declarations.
struct HostTypeEmitter<'a> {
    extracted: &'a ExtractedSideTableBodies,
    environment: &'a mut ReceivingEnvironment,
    record_to_nominal: Box<[Option<ResolvedHostNominalId>]>,
    visiting_records: Box<[bool]>,
    nominal_bindings: &'a mut Vec<(ResolvedHostNominalId, StructuralTypeId)>,
}

impl<'a> HostTypeEmitter<'a> {
    fn new(
        extracted: &'a ExtractedSideTableBodies,
        environment: &'a mut ReceivingEnvironment,
        nominal_bindings: &'a mut Vec<(ResolvedHostNominalId, StructuralTypeId)>,
    ) -> Self {
        let count = extracted.context.records.len();
        Self {
            extracted,
            environment,
            record_to_nominal: vec![None; count].into_boxed_slice(),
            visiting_records: vec![false; count].into_boxed_slice(),
            nominal_bindings,
        }
    }

    fn try_register_nominal(
        &mut self,
        record_id: StructuralTypeId,
    ) -> Option<ResolvedHostNominalId> {
        let slot = (record_id.get() as usize).saturating_sub(1);
        if let Some(existing) = self.record_to_nominal.get(slot).copied().flatten() {
            return Some(existing);
        }
        if self.visiting_records.get(slot).copied()? {
            return None;
        }
        let record = self.extracted.context.records.get(record_id)?;
        if matches!(record.declaration_identity, RecordIdentity::Structural) {
            return None;
        }
        if !record.erased.is_empty() {
            return None;
        }
        let decl_name = self.extract_clean_nominal_name(record_id, record)?;
        let multiplicity = match record.multiplicity {
            StructuralMultiplicity::Unrestricted => ChiMultiplicity::Copy,
            StructuralMultiplicity::Affine | StructuralMultiplicity::Linear => {
                ChiMultiplicity::Linear
            }
        };

        self.visiting_records[slot] = true;
        let registered = match &record.shape {
            StorageShape::Record(fields) => {
                let meta_field_names = self
                    .extracted
                    .context
                    .record_metadata
                    .get(record_id)
                    .map(|meta| meta.field_names.as_slice())
                    .unwrap_or(&[]);
                let mut lowered_fields: Vec<(Box<str>, HostTypeId, bool)> =
                    Vec::with_capacity(fields.len());
                let mut all_ok = true;
                for (index, field) in fields.iter().enumerate() {
                    let Some(host_ty) = self.emit_value_type(field.value_type) else {
                        all_ok = false;
                        break;
                    };
                    let field_name = meta_field_names
                        .get(index)
                        .filter(|name| !name.is_empty())
                        .map(|name| name.as_ref())
                        .unwrap_or(field.identity.as_ref());
                    lowered_fields.push((Box::from(field_name), host_ty, true));
                }
                if all_ok {
                    let field_refs: Vec<(&str, HostTypeId, bool)> = lowered_fields
                        .iter()
                        .map(|(name, ty, is_pub)| (name.as_ref(), *ty, *is_pub))
                        .collect();
                    Some(self.environment.register_record(HostRecordSpec {
                        package_name: HOST_PACKAGE_NAME,
                        module_path: "",
                        declaration_name: &decl_name,
                        type_args: &[],
                        multiplicity,
                        is_visible: true,
                        is_stale: false,
                        fields: &field_refs,
                    }))
                } else {
                    None
                }
            }
            StorageShape::Sum(cases) => {
                let meta_case_names = self
                    .extracted
                    .context
                    .record_metadata
                    .get(record_id)
                    .map(|meta| meta.case_names.as_slice())
                    .unwrap_or(&[]);
                let mut lowered_cases: Vec<(Box<str>, Option<HostTypeId>)> =
                    Vec::with_capacity(cases.len());
                let mut all_ok = true;
                for (index, sum_case) in cases.iter().enumerate() {
                    let payload_host_ty = match sum_case.fields.as_ref() {
                        [] => None,
                        [single_field] => match self.emit_value_type(single_field.value_type) {
                            Some(host_ty) => Some(host_ty),
                            None => {
                                all_ok = false;
                                break;
                            }
                        },
                        _ => {
                            all_ok = false;
                            break;
                        }
                    };
                    let case_name = meta_case_names
                        .get(index)
                        .filter(|name| !name.is_empty())
                        .map(|name| name.as_ref())
                        .unwrap_or(sum_case.identity.as_ref());
                    lowered_cases.push((Box::from(case_name), payload_host_ty));
                }
                if all_ok {
                    let case_refs: Vec<(&str, Option<HostTypeId>)> = lowered_cases
                        .iter()
                        .map(|(name, payload)| (name.as_ref(), *payload))
                        .collect();
                    Some(self.environment.register_sum(HostSumSpec {
                        package_name: HOST_PACKAGE_NAME,
                        module_path: "",
                        declaration_name: &decl_name,
                        type_args: &[],
                        multiplicity,
                        is_visible: true,
                        is_stale: false,
                        cases: &case_refs,
                    }))
                } else {
                    None
                }
            }
            StorageShape::Opaque
            | StorageShape::BorrowingOpaque { .. }
            | StorageShape::ByteSequence(_)
            | StorageShape::Reference { .. }
            | StorageShape::ElementView { .. }
            | StorageShape::FixedArray { .. }
            | StorageShape::AtomicCell(..)
            | StorageShape::PrimitiveScalar { .. } => None,
        };
        self.visiting_records[slot] = false;

        if let Some(nominal_id) = registered {
            self.record_to_nominal[slot] = Some(nominal_id);
            self.nominal_bindings.push((nominal_id, record_id));
        }
        registered
    }

    fn extract_clean_nominal_name(
        &self,
        record_id: StructuralTypeId,
        record: &RecordType,
    ) -> Option<Box<str>> {
        if let Some((_, name)) = self
            .extracted
            .pre_extracted
            .build_record_names
            .iter()
            .find(|(id, _)| *id == record_id)
            && !name.is_empty()
        {
            return Some(name.clone());
        }
        let raw = record.identity.as_ref();
        if raw.is_empty()
            || raw.starts_with("side_table::")
            || raw.starts_with("slice#")
            || raw.starts_with("array#")
            || raw.contains('#')
        {
            return None;
        }
        // Unwrap `nominal(<owner>,path(<file>::<DeclName>))` emitted by `NominalSource::identity`.
        let extracted_name = if let Some(path_pos) = raw.find("path(") {
            let after_path = &raw[path_pos + 5..];
            let trimmed = after_path.trim_end_matches(')');
            trimmed.rsplit("::").next().unwrap_or(trimmed)
        } else {
            raw.rsplit("::").next().unwrap_or(raw)
        };
        if extracted_name.is_empty()
            || extracted_name.contains('(')
            || extracted_name.contains(')')
            || extracted_name.contains('<')
        {
            return None;
        }
        Some(Box::from(extracted_name))
    }

    fn emit_value_type(&mut self, value_type: ValueType) -> Option<HostTypeId> {
        match value_type {
            ValueType::Scalar(scalar_type, qualification) => {
                if !qualification.domains.is_empty() {
                    return None;
                }
                let chi_scalar = scalar_type_to_chi(scalar_type)?;
                let secrecy = match qualification.secrecy {
                    ScalarSecrecy::Public => ChiSecrecy::Public,
                    ScalarSecrecy::Secret => ChiSecrecy::Secret,
                };
                let policy = match qualification.policy {
                    None => chi::ChiOverflowPolicy::Exact,
                    Some(Policy::Wrapping) => chi::ChiOverflowPolicy::Wrapping,
                    Some(Policy::Saturating) => chi::ChiOverflowPolicy::Saturating,
                    Some(Policy::Trapping) => return None,
                };
                Some(self.environment.ty_scalar(chi_scalar, secrecy, policy))
            }
            ValueType::Record(record_id, qualification, _) => {
                if !qualification.is_none() {
                    return None;
                }
                self.emit_structural_type(record_id)
            }
        }
    }

    fn emit_borrowed_slice_type(
        &mut self,
        param_vt: ValueType,
        access: ReferenceAccess,
    ) -> Option<HostTypeId> {
        let ValueType::Record(record_id, qualification, _) = param_vt else {
            return None;
        };
        if !qualification.is_none() {
            return None;
        }
        let shape = self.extracted.context.records.get(record_id)?.shape.clone();
        match shape {
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. }) => {
                let u8_ty = self.environment.ty_public_scalar(ChiScalarType::U8);
                match access {
                    ReferenceAccess::Mutable => Some(self.environment.ty_mutable_slice(u8_ty)),
                    ReferenceAccess::Shared => Some(self.environment.ty_shared_slice(u8_ty)),
                    ReferenceAccess::WriteOnly => None,
                }
            }
            StorageShape::ElementView {
                element,
                qualification,
                ..
            } => {
                if !qualification.is_none() {
                    return None;
                }
                let elem_ty = self.emit_structural_type(element)?;
                match access {
                    ReferenceAccess::Mutable => Some(self.environment.ty_mutable_slice(elem_ty)),
                    ReferenceAccess::Shared => Some(self.environment.ty_shared_slice(elem_ty)),
                    ReferenceAccess::WriteOnly => None,
                }
            }
            StorageShape::Opaque
            | StorageShape::BorrowingOpaque { .. }
            | StorageShape::Record(_)
            | StorageShape::Sum(_)
            | StorageShape::ByteSequence(_)
            | StorageShape::Reference { .. }
            | StorageShape::FixedArray { .. }
            | StorageShape::AtomicCell(..)
            | StorageShape::PrimitiveScalar { .. } => None,
        }
    }

    fn emit_structural_type(&mut self, record_id: StructuralTypeId) -> Option<HostTypeId> {
        let shape = self.extracted.context.records.get(record_id)?.shape.clone();
        match shape {
            StorageShape::Record(_) | StorageShape::Sum(_) => {
                let nominal_id = self.try_register_nominal(record_id)?;
                Some(self.environment.ty_host_nominal(nominal_id))
            }
            StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            } => self.emit_value_type(ValueType::Scalar(scalar_type, qualification)),
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
                let u8_ty = self.environment.ty_public_scalar(ChiScalarType::U8);
                match access {
                    Some(StructuralAccess::MutableBorrow) => {
                        Some(self.environment.ty_mutable_slice(u8_ty))
                    }
                    Some(StructuralAccess::SharedBorrow) | None => {
                        Some(self.environment.ty_shared_slice(u8_ty))
                    }
                    Some(StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow) => None,
                }
            }
            StorageShape::ByteSequence(_) => None,
            StorageShape::ElementView {
                element,
                qualification,
                access,
            } => {
                if !qualification.is_none() {
                    return None;
                }
                let elem_ty = self.emit_structural_type(element)?;
                match access {
                    Some(StructuralAccess::MutableBorrow) => {
                        Some(self.environment.ty_mutable_slice(elem_ty))
                    }
                    Some(StructuralAccess::SharedBorrow) | None => {
                        Some(self.environment.ty_shared_slice(elem_ty))
                    }
                    Some(StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow) => None,
                }
            }
            StorageShape::FixedArray {
                element,
                qualification,
                length: ArrayExtent::Literal(length),
            } => {
                if !qualification.is_none() {
                    return None;
                }
                let elem_ty = self.emit_structural_type(element)?;
                Some(self.environment.ty_fixed_array(elem_ty, length))
            }
            StorageShape::Reference { referent, access } => {
                let target_ty = self.emit_structural_type(referent)?;
                match access {
                    StructuralAccess::MutableBorrow => {
                        Some(self.environment.ty_mutable_ref(target_ty))
                    }
                    StructuralAccess::SharedBorrow => {
                        Some(self.environment.ty_shared_ref(target_ty))
                    }
                    StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => None,
                }
            }
            StorageShape::Opaque
            | StorageShape::BorrowingOpaque { .. }
            | StorageShape::FixedArray {
                length: ArrayExtent::Application(_) | ArrayExtent::Parameter { .. },
                ..
            }
            | StorageShape::AtomicCell(..) => None,
        }
    }

    fn convert_signature(
        &mut self,
        signature: &Signature,
        formal_names: &[Box<str>],
        service_bindings: &[(Box<str>, ServiceId)],
    ) -> Option<(
        Vec<(Box<str>, HostTypeId, ChiBorrowMode)>,
        HostTypeId,
        Vec<Box<str>>,
        Vec<ChiCrashCause>,
    )> {
        if !signature.erased.is_empty() {
            return None;
        }
        let mut params = Vec::with_capacity(signature.parameters.len());
        for (position, &param_vt) in signature.parameters.iter().enumerate() {
            let name = formal_names
                .get(position)
                .filter(|n| !n.is_empty())
                .cloned()
                .unwrap_or_else(|| Box::from(format!("param_{position}")));
            let (host_ty, borrow_mode) = match signature.borrowed(position) {
                None => (self.emit_value_type(param_vt)?, ChiBorrowMode::Owned),
                Some(borrowed) => {
                    let mode = match borrowed.access {
                        ReferenceAccess::Shared => ChiBorrowMode::SharedBorrow,
                        ReferenceAccess::Mutable => ChiBorrowMode::MutableBorrow,
                        ReferenceAccess::WriteOnly => return None,
                    };
                    match borrowed.referent {
                        crate::body::BorrowedReferent::Slice => {
                            let slice_ty =
                                self.emit_borrowed_slice_type(param_vt, borrowed.access)?;
                            (slice_ty, mode)
                        }
                        crate::body::BorrowedReferent::Value => {
                            let referent_ty = self.emit_value_type(param_vt)?;
                            let ref_ty = match borrowed.access {
                                ReferenceAccess::Shared => {
                                    self.environment.ty_shared_ref(referent_ty)
                                }
                                ReferenceAccess::Mutable => {
                                    self.environment.ty_mutable_ref(referent_ty)
                                }
                                ReferenceAccess::WriteOnly => return None,
                            };
                            (ref_ty, mode)
                        }
                    }
                }
            };
            params.push((name, host_ty, borrow_mode));
        }

        let return_type = match signature.result {
            None => self.environment.ty_unit(),
            Some(result_vt) => self.emit_value_type(result_vt)?,
        };

        let mut reaches = Vec::new();
        match &signature.reaches {
            Ceiling::Authored(service_ids) => {
                for &svc_id in service_ids {
                    let svc_name = service_bindings
                        .iter()
                        .find(|(_, id)| *id == svc_id)
                        .map(|(name, _)| name.clone())?;
                    if !reaches.contains(&svc_name) {
                        reaches.push(svc_name);
                    }
                }
            }
            Ceiling::Inferred => {}
        }

        let mut crashes = Vec::new();
        match &signature.crashes {
            CrashCeiling::DeclaredNone | CrashCeiling::Inferred => {}
            CrashCeiling::Authored(routes) => {
                for route in routes {
                    let cause = match route.cause {
                        CrashCause::Trap => ChiCrashCause::Trap,
                        CrashCause::Abort => ChiCrashCause::Abort,
                    };
                    if !crashes.contains(&cause) {
                        crashes.push(cause);
                    }
                }
            }
        }

        Some((params, return_type, reaches, crashes))
    }
}

fn scalar_type_to_chi(scalar_type: ScalarType) -> Option<ChiScalarType> {
    match scalar_type {
        ScalarType::BooleanBits(width) if width == BooleanWidth::BYTE => Some(ChiScalarType::Bool8),
        ScalarType::BooleanBits(_) | ScalarType::UnsizedBoolean | ScalarType::Callable(_) => None,
        ScalarType::Integer(int_type) => {
            match (int_type.carrier(), int_type.sign(), int_type.bits()) {
                (IntegerCarrier::Fixed, IntegerSign::Unsigned, Some(8)) => Some(ChiScalarType::U8),
                (IntegerCarrier::Fixed, IntegerSign::Unsigned, Some(16)) => {
                    Some(ChiScalarType::U16)
                }
                (IntegerCarrier::Fixed, IntegerSign::Unsigned, Some(32)) => {
                    Some(ChiScalarType::U32)
                }
                (IntegerCarrier::Fixed, IntegerSign::Unsigned, Some(64)) => {
                    Some(ChiScalarType::U64)
                }
                (IntegerCarrier::Fixed, IntegerSign::Unsigned, Some(128)) => {
                    Some(ChiScalarType::U128)
                }
                (IntegerCarrier::Fixed, IntegerSign::Signed, Some(8)) => Some(ChiScalarType::I8),
                (IntegerCarrier::Fixed, IntegerSign::Signed, Some(16)) => Some(ChiScalarType::I16),
                (IntegerCarrier::Fixed, IntegerSign::Signed, Some(32)) => Some(ChiScalarType::I32),
                (IntegerCarrier::Fixed, IntegerSign::Signed, Some(64)) => Some(ChiScalarType::I64),
                (IntegerCarrier::Fixed, IntegerSign::Signed, Some(128)) => {
                    Some(ChiScalarType::I128)
                }
                (IntegerCarrier::Address, IntegerSign::Unsigned, _) => Some(ChiScalarType::Usize),
                (IntegerCarrier::Address, IntegerSign::Signed, _) => Some(ChiScalarType::Isize),
                (IntegerCarrier::Fixed, _, _) | (IntegerCarrier::Unbounded, _, _) => None,
            }
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => Some(ChiScalarType::F32),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => Some(ChiScalarType::F64),
    }
}
