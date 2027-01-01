// Live `{omega}/language/core/types/provider.omg` `ProviderLoader<R>::load_provider`
// host implementation wired to `component_description::verify_component`,
// cryptographic image binding (`native_provider_realization_identity`), real OS
// W^X `InstalledNativeImage` (`MAP_JIT` / `mprotect` / `VirtualProtect` +
// I-cache invalidation, zero `dlopen`), Portable `PSITERM\0`, and verified
// WebAssembly `\0asm` provider modules (zero ambient imports).
//
// Security boundary:
// - Constructed ONLY when the user explicitly grants `--run-allow ProviderLoader`
//   or embeds `ToolchainProviderLoaderHost` in a trusted `TerminalRuntimeRequest`.
// - Every `OMGCMPD\0` description is verified independently against its embedded
//   `PSITERM\0` artifact (schema v4, zero unmet imports, zero custody/outgoing
//   demands, and only `StackProvision` obligations permitted on native realizations).
// - Every native image is cryptographically bound to `realization_identity` and
//   target profile, and decoded by `InstalledNativeImage::install_from_container`
//   (refusing ambient `LC_LOAD_DYLIB` / `DT_NEEDED`, constructors, TLS, W+X
//   segments, and undefined symbols).
// - Dropping `ToolchainProviderLoaderHost` retires and reclaims every remaining
//   non-quarantined OS placement so zero executable pages leak.

#![deny(clippy::wildcard_enum_match_arm)]

use std::cell::RefCell;

use component_description::records::ObligationKind;
use component_description::{
    AcceptedComponentAssumptions, COMPONENT_DESCRIPTION_SCHEMA, ComponentVerificationRequest,
    VerifiedComponent, decode_component_description_with_artifact, verify_component,
};
use psi_authorization::{
    AuthorizedTerminalArtifact, HostProducerTrust, authorize_terminal_artifact,
};
use semantic_vocabulary::MachineId;
use terminal_psi::{
    BoundaryParameterKind, StructuralAccess, TerminalMachineResult, TerminalModule,
    TerminalProviderExport,
};
use terminal_runtime::embedding::{
    InstalledNativeImage, NativeExportArg, StagedPlacementAccounting, StagedPlacementLedger,
};
use terminal_runtime::{
    LoadedHostProvider, ProviderInvokeError, ProviderLoadHostError, ProviderLoadHostRequest,
    ProviderLoaderHost, ProviderOperationContract, ProviderRetirementReport,
    ProviderStructuralParameter, RuntimeCallableByteSliceArgument, invoke_verified_psi_export,
    native_provider_realization_identity,
};

const PSI_MAGIC: &[u8; 8] = b"PSITERM\0";
const PSI_ARTIFACT_MAGIC: &[u8; 8] = b"PSIART\0\0";
const WASM_MAGIC: &[u8; 4] = b"\0asm";

enum InstalledHostEraKind {
    Native {
        image: InstalledNativeImage,
        export_symbols: Box<[Box<str>]>,
        export_parameter_orders: Box<[Box<[BoundaryParameterKind]>]>,
    },
    PortablePsi {
        artifact: AuthorizedTerminalArtifact,
        member_machines: Box<[MachineId]>,
    },
    WasmVerified {
        artifact: AuthorizedTerminalArtifact,
        member_machines: Box<[MachineId]>,
    },
    Retired,
    Quarantined(InstalledNativeImage),
}

struct InstalledHostEra {
    era_pin: u64,
    kind: InstalledHostEraKind,
}

struct ProviderHostState {
    eras: Vec<InstalledHostEra>,
    next_era_pin: u64,
    ledger: StagedPlacementLedger,
}

impl Default for ProviderHostState {
    fn default() -> Self {
        Self {
            eras: Vec::new(),
            next_era_pin: 1,
            ledger: StagedPlacementLedger::new(),
        }
    }
}

/// Live toolchain implementation of `terminal_runtime::ProviderLoaderHost`.
pub struct ToolchainProviderLoaderHost {
    state: RefCell<ProviderHostState>,
}

impl Default for ToolchainProviderLoaderHost {
    fn default() -> Self {
        Self::new()
    }
}

impl ToolchainProviderLoaderHost {
    pub fn new() -> Self {
        Self::with_ledger(StagedPlacementLedger::new())
    }

    pub fn with_ledger(ledger: StagedPlacementLedger) -> Self {
        Self {
            state: RefCell::new(ProviderHostState {
                eras: Vec::new(),
                next_era_pin: 1,
                ledger,
            }),
        }
    }

    pub fn ledger(&self) -> StagedPlacementLedger {
        self.state.borrow().ledger.clone()
    }
}

impl Drop for ToolchainProviderLoaderHost {
    fn drop(&mut self) {
        let state = self.state.get_mut();
        for era in &mut state.eras {
            let previous = std::mem::replace(&mut era.kind, InstalledHostEraKind::Retired);
            match previous {
                InstalledHostEraKind::Native { image, .. } => {
                    match image.retire(true, true, true, true) {
                        Ok(writable) => writable.reclaim(),
                        Err((quarantined, _)) => {
                            era.kind = InstalledHostEraKind::Quarantined(quarantined);
                        }
                    }
                }
                InstalledHostEraKind::Quarantined(quarantined) => {
                    era.kind = InstalledHostEraKind::Quarantined(quarantined);
                }
                InstalledHostEraKind::PortablePsi { .. }
                | InstalledHostEraKind::WasmVerified { .. }
                | InstalledHostEraKind::Retired => {}
            }
        }
    }
}

enum MatchedExportOrigin {
    ProviderExport {
        schema_declaration: Box<str>,
        schema_application: Box<str>,
        display_application: Box<str>,
    },
    VerifiedModuleExport,
}

struct MatchedProviderExport {
    origin: MatchedExportOrigin,
    member_names: Box<[Box<str>]>,
    member_machines: Box<[MachineId]>,
}

fn verify_component_envelope(
    description_bytes: &[u8],
) -> Result<VerifiedComponent, ProviderLoadHostError> {
    let (_, embedded_artifact) = decode_component_description_with_artifact(description_bytes)
        .map_err(|error| ProviderLoadHostError::UnverifiedComponent(error.to_string().into()))?;
    let verified = verify_component(
        description_bytes,
        &ComponentVerificationRequest {
            expected_subject: embedded_artifact.view().identity(),
            accepted_schemas: vec![COMPONENT_DESCRIPTION_SCHEMA],
            accepted_assumptions: AcceptedComponentAssumptions::Exact(Vec::new()),
        },
    )
    .map_err(|error| ProviderLoadHostError::UnverifiedComponent(error.to_string().into()))?;

    if !verified.imports().is_empty() {
        return Err(ProviderLoadHostError::UnverifiedComponent(
            "provider component has unmet import slots".into(),
        ));
    }
    if !verified.custody().is_empty() {
        return Err(ProviderLoadHostError::UnverifiedComponent(
            "provider component carries unmet custody constraints".into(),
        ));
    }
    if !verified.outgoing().is_empty() {
        return Err(ProviderLoadHostError::UnverifiedComponent(
            "provider component declares unmet outgoing authority".into(),
        ));
    }
    for obligation in verified.obligations() {
        match obligation.kind {
            ObligationKind::StackProvision => {}
            ObligationKind::ProviderOccurrence
            | ObligationKind::ImportBinding
            | ObligationKind::ResourceAdmission
            | ObligationKind::Mapping
            | ObligationKind::Lease => {
                return Err(ProviderLoadHostError::UnverifiedComponent(
                    format!(
                        "provider component carries unmet installation obligation `{}`",
                        obligation.identity
                    )
                    .into(),
                ));
            }
        }
    }
    Ok(verified)
}

fn machine_matches_operation_contract(
    module: &TerminalModule,
    machine_id: MachineId,
    expected: &ProviderOperationContract,
) -> bool {
    let Some(machine) = module.machine(machine_id) else {
        return false;
    };
    if machine.parameters.len() != expected.parameter_types.len() {
        return false;
    }
    if machine.structural_parameters.len() != expected.structural_parameters.len() {
        return false;
    }
    for (actual_param, &expected_scalar) in machine
        .parameters
        .iter()
        .zip(expected.parameter_types.iter())
    {
        if actual_param.scalar_type != expected_scalar {
            return false;
        }
    }
    for (actual_structural, &expected_structural) in machine
        .structural_parameters
        .iter()
        .zip(expected.structural_parameters.iter())
    {
        let Ok(decl_index) = module
            .types
            .structural_types
            .binary_search_by_key(&actual_structural.structural_type, |row| row.id)
        else {
            return false;
        };
        if !module.types.structural_types[decl_index]
            .shape
            .is_borrowed_byte_carrier()
        {
            return false;
        }
        match (actual_structural.access, expected_structural) {
            (
                StructuralAccess::SharedBorrow,
                ProviderStructuralParameter::ByteSlice { mutable: false },
            )
            | (
                StructuralAccess::MutableBorrow,
                ProviderStructuralParameter::ByteSlice { mutable: true },
            ) => {}
            (
                StructuralAccess::Owned
                | StructuralAccess::SharedBorrow
                | StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow,
                ProviderStructuralParameter::ByteSlice { .. },
            ) => return false,
        }
    }
    match (&machine.result, expected.result_type) {
        (TerminalMachineResult::Unit, None) => true,
        (TerminalMachineResult::Scalar(actual_result), Some(expected_result)) => {
            actual_result.scalar_type == expected_result
        }
        (
            TerminalMachineResult::Unit
            | TerminalMachineResult::Scalar(_)
            | TerminalMachineResult::Structural(_),
            _,
        ) => false,
    }
}

fn match_provider_export_entry(
    module: &TerminalModule,
    export: &TerminalProviderExport,
    expected_operations: &[ProviderOperationContract],
) -> Result<Option<MatchedProviderExport>, ProviderLoadHostError> {
    let schema = module
        .service_schema(export.schema_declaration, export.schema_application)
        .map_err(|reason| ProviderLoadHostError::RequirementMismatch(reason.into()))?;
    let schema_declaration = module
        .identities
        .text(export.schema_declaration)
        .filter(|text| !text.is_empty())
        .ok_or_else(|| {
            ProviderLoadHostError::RequirementMismatch(
                "exported provider lacks schema declaration".into(),
            )
        })?;
    let schema_application = module
        .identities
        .text(export.schema_application)
        .filter(|text| !text.is_empty())
        .ok_or_else(|| {
            ProviderLoadHostError::RequirementMismatch(
                "exported provider lacks schema application".into(),
            )
        })?;
    let display_application = if schema_application.starts_with("side_table::service#") {
        let trait_name = schema.surface.identity_text(schema.surface.trait_name);
        if trait_name.is_empty() {
            schema_application.to_owned()
        } else {
            let args: Vec<&str> = schema
                .surface
                .receiver_applications
                .first()
                .map(|root| {
                    root.argument_identities
                        .iter()
                        .map(|&arg| schema.surface.identity_text(arg))
                        .filter(|arg| !arg.is_empty())
                        .collect()
                })
                .unwrap_or_default();
            if args.is_empty() {
                trait_name.to_owned()
            } else {
                format!("{trait_name}<{}>", args.join(", "))
            }
        }
    } else {
        schema_application.to_owned()
    };

    let mut machine_by_requirement = Vec::with_capacity(export.members.len());
    export
        .check_member_contracts(module, |boundary, method| {
            let member = export
                .members
                .iter()
                .find(|entry| entry.boundary == boundary)
                .ok_or("exported provider member lost its boundary binding")?;
            if machine_by_requirement
                .iter()
                .any(|&(existing_req, _)| existing_req == method.requirement_identity)
            {
                return Err("duplicate exported provider requirement");
            }
            machine_by_requirement.push((method.requirement_identity, member.machine));
            Ok(())
        })
        .map_err(|reason| ProviderLoadHostError::RequirementMismatch(reason.into()))?;

    if expected_operations.is_empty() {
        // Legacy BA1-04 mode: accept any valid non-empty export.
        let mut names = Vec::with_capacity(schema.surface.methods.len());
        let mut machines = Vec::with_capacity(schema.surface.methods.len());
        for method in &schema.surface.methods {
            let Some(&(_, machine_id)) = machine_by_requirement
                .iter()
                .find(|&&(req, _)| req == method.requirement_identity)
            else {
                return Ok(None);
            };
            names.push(Box::from(method.name.as_ref()));
            machines.push(machine_id);
        }
        if machines.is_empty() {
            return Ok(None);
        }
        return Ok(Some(MatchedProviderExport {
            origin: MatchedExportOrigin::ProviderExport {
                schema_declaration: Box::from(schema_declaration),
                schema_application: Box::from(schema_application),
                display_application: display_application.into_boxed_str(),
            },
            member_names: names.into_boxed_slice(),
            member_machines: machines.into_boxed_slice(),
        }));
    }

    if schema.surface.methods.len() != expected_operations.len() {
        return Ok(None);
    }

    let mut ordered_names = Vec::with_capacity(expected_operations.len());
    let mut ordered_machines = Vec::with_capacity(expected_operations.len());
    for expected in expected_operations {
        let mut matching_methods = schema
            .surface
            .methods
            .iter()
            .filter(|method| method.name.as_ref() == expected.field_name.as_ref());
        let (Some(method), None) = (matching_methods.next(), matching_methods.next()) else {
            return Ok(None);
        };
        let Some(&(_, machine_id)) = machine_by_requirement
            .iter()
            .find(|&&(req, _)| req == method.requirement_identity)
        else {
            return Ok(None);
        };
        if !machine_matches_operation_contract(module, machine_id, expected) {
            return Ok(None);
        }
        ordered_names.push(Box::from(method.name.as_ref()));
        ordered_machines.push(machine_id);
    }

    Ok(Some(MatchedProviderExport {
        origin: MatchedExportOrigin::ProviderExport {
            schema_declaration: Box::from(schema_declaration),
            schema_application: Box::from(schema_application),
            display_application: display_application.into_boxed_str(),
        },
        member_names: ordered_names.into_boxed_slice(),
        member_machines: ordered_machines.into_boxed_slice(),
    }))
}

fn canonical_machine_name(module: &TerminalModule, machine_id: MachineId) -> Option<&str> {
    let machine = module.machine(machine_id)?;
    let declaration = machine.declaration.as_ref()?;
    module
        .identities
        .text(declaration.machine.identity())
        .filter(|text| !text.is_empty())
}

fn declared_exported_machine_ids(verified: &VerifiedComponent) -> Vec<MachineId> {
    let mut exported_machine_ids = Vec::new();
    for export in verified.exports() {
        if let Some(raw_machine_id) = export.identity.strip_prefix("export:canonical:machine:")
            && let Ok(parsed_id) = raw_machine_id.parse::<u64>()
            && let Some(machine_id) = MachineId::new(parsed_id)
            && !exported_machine_ids.contains(&machine_id)
        {
            exported_machine_ids.push(machine_id);
        }
    }
    exported_machine_ids
}

fn find_unique_matching_verified_module_export(
    verified: &VerifiedComponent,
    expected_operations: &[ProviderOperationContract],
) -> Result<MatchedProviderExport, ProviderLoadHostError> {
    let module = verified.module();
    let exported_machine_ids = declared_exported_machine_ids(verified);
    if exported_machine_ids.is_empty() {
        return Err(ProviderLoadHostError::RequirementMismatch(
            "component declares no verified exported machines matching the requested contract"
                .into(),
        ));
    }

    if expected_operations.is_empty() {
        let mut member_names = Vec::with_capacity(exported_machine_ids.len());
        let mut member_machines = Vec::with_capacity(exported_machine_ids.len());
        for &machine_id in &exported_machine_ids {
            let Some(name) = canonical_machine_name(module, machine_id) else {
                continue;
            };
            let Some(machine) = module.machine(machine_id) else {
                continue;
            };
            if !machine.structural_parameters.is_empty() {
                continue;
            }
            member_names.push(Box::from(name));
            member_machines.push(machine_id);
        }
        if member_machines.is_empty() {
            return Err(ProviderLoadHostError::RequirementMismatch(
                "component declares no scalar verified exported machines".into(),
            ));
        }
        return Ok(MatchedProviderExport {
            origin: MatchedExportOrigin::VerifiedModuleExport,
            member_names: member_names.into_boxed_slice(),
            member_machines: member_machines.into_boxed_slice(),
        });
    }

    let mut ordered_names = Vec::with_capacity(expected_operations.len());
    let mut ordered_machines = Vec::with_capacity(expected_operations.len());
    for expected in expected_operations {
        let mut matched_machine: Option<MachineId> = None;
        for machine in &module.machines {
            if !exported_machine_ids.contains(&machine.id) {
                continue;
            }
            if canonical_machine_name(module, machine.id) != Some(expected.field_name.as_ref()) {
                continue;
            }
            if !machine_matches_operation_contract(module, machine.id, expected) {
                continue;
            }
            if matched_machine.is_some() {
                return Err(ProviderLoadHostError::RequirementMismatch(
                    format!(
                        "multiple verified exported machines ambiguously match operation `{}`",
                        expected.field_name
                    )
                    .into(),
                ));
            }
            matched_machine = Some(machine.id);
        }
        let Some(machine_id) = matched_machine else {
            return Err(ProviderLoadHostError::RequirementMismatch(
                format!(
                    "component does not export a verified machine matching operation `{}`",
                    expected.field_name
                )
                .into(),
            ));
        };
        ordered_names.push(expected.field_name.clone());
        ordered_machines.push(machine_id);
    }

    Ok(MatchedProviderExport {
        origin: MatchedExportOrigin::VerifiedModuleExport,
        member_names: ordered_names.into_boxed_slice(),
        member_machines: ordered_machines.into_boxed_slice(),
    })
}

fn find_unique_matching_export(
    verified: &VerifiedComponent,
    expected_operations: &[ProviderOperationContract],
) -> Result<MatchedProviderExport, ProviderLoadHostError> {
    let module = verified.module();
    if module.interfaces.provider_exports.is_empty() {
        return find_unique_matching_verified_module_export(verified, expected_operations);
    }

    let mut matched: Option<MatchedProviderExport> = None;
    for export in &module.interfaces.provider_exports {
        if let Some(candidate) = match_provider_export_entry(module, export, expected_operations)? {
            if matched.is_some() {
                return Err(ProviderLoadHostError::RequirementMismatch(
                    "multiple provider exports ambiguously match requested requirement".into(),
                ));
            }
            matched = Some(candidate);
        }
    }
    matched.ok_or_else(|| {
        ProviderLoadHostError::RequirementMismatch(
            "component does not export a closed provider matching the requested requirement contract"
                .into(),
        )
    })
}

fn read_wasm_uleb128(bytes: &[u8], cursor: &mut usize) -> Result<u32, ProviderLoadHostError> {
    let mut result = 0u32;
    let mut shift = 0u32;
    for _ in 0..5 {
        let byte = *bytes.get(*cursor).ok_or_else(|| {
            ProviderLoadHostError::UnauthorizedNativeImage("truncated Wasm LEB128".into())
        })?;
        *cursor += 1;
        result |= u32::from(byte & 0x7f) << shift;
        if (byte & 0x80) == 0 {
            return Ok(result);
        }
        shift += 7;
    }
    Err(ProviderLoadHostError::UnauthorizedNativeImage(
        "malformed Wasm LEB128".into(),
    ))
}

/// Validates a WebAssembly `\0asm` provider binary: checks header/version,
/// forbids ALL ambient imports (section 2), and confirms every expected
/// provider member is exported as a function (`0x00`) under its canonical
/// `<requirement_application>::<member>` or `<package>::<requirement_application>::<member>`
/// export name.
fn verify_wasm_provider_module(
    wasm_bytes: &[u8],
    matched: &MatchedProviderExport,
) -> Result<(), ProviderLoadHostError> {
    if wasm_bytes.len() < 8 || &wasm_bytes[0..4] != WASM_MAGIC || wasm_bytes[4..8] != [1, 0, 0, 0] {
        return Err(ProviderLoadHostError::UnauthorizedNativeImage(
            "invalid WebAssembly module header or version".into(),
        ));
    }
    let mut cursor = 8usize;
    let mut exported_functions: Vec<Box<str>> = Vec::new();
    while cursor < wasm_bytes.len() {
        let section_id = wasm_bytes[cursor];
        cursor += 1;
        let section_len = read_wasm_uleb128(wasm_bytes, &mut cursor)? as usize;
        let section_end = cursor.checked_add(section_len).ok_or_else(|| {
            ProviderLoadHostError::UnauthorizedNativeImage("Wasm section length overflow".into())
        })?;
        let section = wasm_bytes.get(cursor..section_end).ok_or_else(|| {
            ProviderLoadHostError::UnauthorizedNativeImage("truncated Wasm section".into())
        })?;
        match section_id {
            // Import section: zero ambient imports allowed.
            2 => {
                let mut inner = 0usize;
                let import_count = read_wasm_uleb128(section, &mut inner)?;
                if import_count != 0 {
                    return Err(ProviderLoadHostError::UnauthorizedNativeImage(
                        "WebAssembly provider declares forbidden ambient imports".into(),
                    ));
                }
            }
            // Export section: collect function exports (kind == 0x00).
            7 => {
                let mut inner = 0usize;
                let export_count = read_wasm_uleb128(section, &mut inner)? as usize;
                for _ in 0..export_count {
                    let name_len = read_wasm_uleb128(section, &mut inner)? as usize;
                    let name_end = inner.checked_add(name_len).ok_or_else(|| {
                        ProviderLoadHostError::UnauthorizedNativeImage(
                            "Wasm export name overflow".into(),
                        )
                    })?;
                    let name_bytes = section.get(inner..name_end).ok_or_else(|| {
                        ProviderLoadHostError::UnauthorizedNativeImage(
                            "truncated Wasm export name".into(),
                        )
                    })?;
                    let name = std::str::from_utf8(name_bytes).map_err(|_| {
                        ProviderLoadHostError::UnauthorizedNativeImage(
                            "non-UTF-8 Wasm export name".into(),
                        )
                    })?;
                    inner = name_end;
                    let export_kind = *section.get(inner).ok_or_else(|| {
                        ProviderLoadHostError::UnauthorizedNativeImage(
                            "truncated Wasm export kind".into(),
                        )
                    })?;
                    inner += 1;
                    let _index = read_wasm_uleb128(section, &mut inner)?;
                    if export_kind == 0x00 {
                        exported_functions.push(Box::from(name));
                    }
                }
            }
            _ => {}
        }
        cursor = section_end;
    }

    for member_name in matched.member_names.iter() {
        match &matched.origin {
            MatchedExportOrigin::ProviderExport {
                display_application,
                ..
            } => {
                let bare_suffix = format!("{display_application}::{member_name}");
                let found = exported_functions.iter().any(|export_name| {
                    export_name.as_ref() == bare_suffix.as_str()
                        || export_name
                            .as_ref()
                            .strip_suffix(bare_suffix.as_str())
                            .is_some_and(|prefix| prefix.ends_with("::"))
                });
                if !found {
                    return Err(ProviderLoadHostError::RequirementMismatch(
                        format!(
                            "WebAssembly provider is missing exported function `{bare_suffix}`"
                        )
                        .into(),
                    ));
                }
            }
            MatchedExportOrigin::VerifiedModuleExport => {
                let found = exported_functions
                    .iter()
                    .any(|export_name| export_name.as_ref() == member_name.as_ref());
                if !found {
                    return Err(ProviderLoadHostError::RequirementMismatch(
                        format!(
                            "WebAssembly provider is missing exported function `{member_name}`"
                        )
                        .into(),
                    ));
                }
            }
        }
    }
    Ok(())
}

impl ProviderLoaderHost for ToolchainProviderLoaderHost {
    fn load_native_or_psi_provider(
        &self,
        request: ProviderLoadHostRequest<'_>,
    ) -> Result<LoadedHostProvider, ProviderLoadHostError> {
        if request.image_bytes.is_empty() || request.description_bytes.is_empty() {
            return Err(ProviderLoadHostError::EmptyInput);
        }

        let verified = verify_component_envelope(request.description_bytes)?;
        let matched = find_unique_matching_export(&verified, request.expected_operations)?;

        let installed_kind = if request.image_bytes.starts_with(PSI_MAGIC)
            || request.image_bytes.starts_with(PSI_ARTIFACT_MAGIC)
        {
            if verified.realization_identity().is_some() {
                return Err(ProviderLoadHostError::DigestMismatch(
                    "portable Psi image cannot satisfy a native-realized component description"
                        .into(),
                ));
            }
            if request.image_bytes != verified.artifact().to_bytes().as_slice()
                && request.image_bytes != verified.artifact().semantic_bytes()
            {
                return Err(ProviderLoadHostError::DigestMismatch(
                    "portable Psi image bytes differ from verified component description".into(),
                ));
            }
            let trust = HostProducerTrust::accept("verified runtime portable Psi provider");
            let authorized = authorize_terminal_artifact(
                std::sync::Arc::clone(verified.shared_artifact()),
                Some(&trust),
            )
            .map_err(|error| {
                ProviderLoadHostError::UnverifiedComponent(error.to_string().into())
            })?;
            InstalledHostEraKind::PortablePsi {
                artifact: authorized,
                member_machines: matched.member_machines.clone(),
            }
        } else if request.image_bytes.starts_with(WASM_MAGIC) {
            if !request.target_profile.is_wasm() {
                return Err(ProviderLoadHostError::TargetMismatch(
                    format!(
                        "WebAssembly provider image is incompatible with native target `{}`",
                        request.target_profile.target_name()
                    )
                    .into(),
                ));
            }
            let Some(&expected_realization) = verified.realization_identity() else {
                return Err(ProviderLoadHostError::DigestMismatch(
                    "WebAssembly provider description lacks realization_identity commitment".into(),
                ));
            };
            let actual_realization =
                native_provider_realization_identity(request.target_profile, request.image_bytes);
            if actual_realization != expected_realization {
                return Err(ProviderLoadHostError::DigestMismatch(
                    "WebAssembly provider image digest does not match realization_identity".into(),
                ));
            }
            verify_wasm_provider_module(request.image_bytes, &matched)?;
            let trust = HostProducerTrust::accept("verified runtime WebAssembly provider");
            let authorized = authorize_terminal_artifact(
                std::sync::Arc::clone(verified.shared_artifact()),
                Some(&trust),
            )
            .map_err(|error| {
                ProviderLoadHostError::UnverifiedComponent(error.to_string().into())
            })?;
            InstalledHostEraKind::WasmVerified {
                artifact: authorized,
                member_machines: matched.member_machines.clone(),
            }
        } else {
            if request.target_profile.is_wasm() {
                return Err(ProviderLoadHostError::TargetMismatch(
                    "native container image cannot load on a WebAssembly target".into(),
                ));
            }
            let Some(&expected_realization) = verified.realization_identity() else {
                return Err(ProviderLoadHostError::DigestMismatch(
                    "native provider description lacks realization_identity commitment".into(),
                ));
            };
            let actual_realization =
                native_provider_realization_identity(request.target_profile, request.image_bytes);
            if actual_realization != expected_realization {
                return Err(ProviderLoadHostError::DigestMismatch(
                    "native provider image digest does not match realization_identity".into(),
                ));
            }
            let ledger = self.state.borrow().ledger.clone();
            let image = InstalledNativeImage::install_from_container(
                request.target_profile,
                request.image_bytes,
                ledger,
            )
            .map_err(|error| match error {
                terminal_runtime::embedding::NativeImageInstallError::Decode(decode_error) => {
                    match decode_error {
                        terminal_runtime::embedding::NativeImageDecodeError::TargetMismatch
                        | terminal_runtime::embedding::NativeImageDecodeError::UnsupportedTargetProfile(_) => {
                            ProviderLoadHostError::TargetMismatch(decode_error.to_string().into())
                        }
                        terminal_runtime::embedding::NativeImageDecodeError::ForbiddenAmbientImport(_)
                        | terminal_runtime::embedding::NativeImageDecodeError::ForbiddenConstructorOrTls(_)
                        | terminal_runtime::embedding::NativeImageDecodeError::ForbiddenWritableExecutableSegment
                        | terminal_runtime::embedding::NativeImageDecodeError::ForbiddenRelocation(_)
                        | terminal_runtime::embedding::NativeImageDecodeError::ForbiddenUndefinedSymbol => {
                            ProviderLoadHostError::UnauthorizedNativeImage(
                                decode_error.to_string().into(),
                            )
                        }
                        terminal_runtime::embedding::NativeImageDecodeError::EmptyImage
                        | terminal_runtime::embedding::NativeImageDecodeError::InvalidHeader(_)
                        | terminal_runtime::embedding::NativeImageDecodeError::TruncatedTable(_)
                        | terminal_runtime::embedding::NativeImageDecodeError::ArithmeticOverflow(_)
                        | terminal_runtime::embedding::NativeImageDecodeError::OverlappingRegions(_)
                        | terminal_runtime::embedding::NativeImageDecodeError::MissingCodeSegment
                        | terminal_runtime::embedding::NativeImageDecodeError::NoExports
                        | terminal_runtime::embedding::NativeImageDecodeError::DuplicateExport
                        | terminal_runtime::embedding::NativeImageDecodeError::ExportOutOfCodeRange
                        | terminal_runtime::embedding::NativeImageDecodeError::ExportMisaligned
                        | terminal_runtime::embedding::NativeImageDecodeError::InvalidExportName => {
                            ProviderLoadHostError::UnsupportedFormat(
                                decode_error.to_string().into(),
                            )
                        }
                    }
                }
                terminal_runtime::embedding::NativeImageInstallError::Placement(err) => {
                    ProviderLoadHostError::PlacementFailed(err.to_string().into())
                }
                terminal_runtime::embedding::NativeImageInstallError::UnknownExport => {
                    ProviderLoadHostError::RequirementMismatch(
                        "native image lacks expected export".into(),
                    )
                }
            })?;

            let mut export_symbols = Vec::with_capacity(matched.member_names.len());
            for member_name in matched.member_names.iter() {
                let resolved_symbol: Result<String, ProviderLoadHostError> = match &matched.origin {
                    MatchedExportOrigin::ProviderExport {
                        schema_declaration,
                        schema_application,
                        ..
                    } => {
                        let symbol_bytes = target::native_provider_export_symbol(
                            request.target_profile,
                            schema_declaration,
                            schema_application,
                            member_name,
                        )
                        .map_err(|reason| {
                            ProviderLoadHostError::RequirementMismatch(reason.into())
                        });
                        match symbol_bytes.and_then(|bytes| {
                            String::from_utf8(bytes).map_err(|_| {
                                ProviderLoadHostError::RequirementMismatch(
                                    "native export symbol is not UTF-8".into(),
                                )
                            })
                        }) {
                            Ok(symbol_str) if image.export_offset(&symbol_str).is_ok() => {
                                Ok(symbol_str)
                            }
                            Ok(symbol_str) => Err(ProviderLoadHostError::RequirementMismatch(
                                format!(
                                    "native provider image is missing exported symbol `{symbol_str}` for `{member_name}`"
                                )
                                .into(),
                            )),
                            Err(error) => Err(error),
                        }
                    }
                    MatchedExportOrigin::VerifiedModuleExport => {
                        match request.target_profile.native_target().object_format {
                            target::ObjectFormat::MachO => {
                                let prefixed = format!("_{member_name}");
                                if image.export_offset(&prefixed).is_ok() {
                                    Ok(prefixed)
                                } else if image.export_offset(member_name).is_ok() {
                                    Ok(member_name.to_string())
                                } else {
                                    Err(ProviderLoadHostError::RequirementMismatch(
                                        format!(
                                            "native Chi provider image is missing exported symbol `{prefixed}` or `{member_name}`"
                                        )
                                        .into(),
                                    ))
                                }
                            }
                            target::ObjectFormat::Elf | target::ObjectFormat::Coff => {
                                if image.export_offset(member_name).is_ok() {
                                    Ok(member_name.to_string())
                                } else {
                                    Err(ProviderLoadHostError::RequirementMismatch(
                                        format!(
                                            "native Chi provider image is missing exported symbol `{member_name}`"
                                        )
                                        .into(),
                                    ))
                                }
                            }
                            target::ObjectFormat::WasmModule
                            | target::ObjectFormat::WasmComponent
                            | target::ObjectFormat::AlphaTape => {
                                Err(ProviderLoadHostError::TargetMismatch(
                                    "native Chi provider image requires an ELF, Mach-O, or PE target"
                                        .into(),
                                ))
                            }
                        }
                    }
                };
                match resolved_symbol {
                    Ok(symbol_str) => export_symbols.push(symbol_str.into_boxed_str()),
                    Err(error) => {
                        if let Ok(writable) = image.retire(true, true, true, true) {
                            writable.reclaim();
                        }
                        return Err(error);
                    }
                }
            }

            let mut export_parameter_orders = Vec::with_capacity(matched.member_machines.len());
            for &machine_id in matched.member_machines.iter() {
                let Some(machine) = verified.module().machine(machine_id) else {
                    if let Ok(writable) = image.retire(true, true, true, true) {
                        writable.reclaim();
                    }
                    return Err(ProviderLoadHostError::RequirementMismatch(
                        format!(
                            "verified module is missing exported machine {}",
                            machine_id.get()
                        )
                        .into(),
                    ));
                };
                let order = if !machine.parameter_order.is_empty() {
                    machine.parameter_order.clone().into_boxed_slice()
                } else {
                    let mut fallback = Vec::with_capacity(
                        machine.parameters.len() + machine.structural_parameters.len(),
                    );
                    fallback.resize(machine.parameters.len(), BoundaryParameterKind::Scalar);
                    fallback.resize(
                        machine.parameters.len() + machine.structural_parameters.len(),
                        BoundaryParameterKind::Structural,
                    );
                    fallback.into_boxed_slice()
                };
                export_parameter_orders.push(order);
            }

            InstalledHostEraKind::Native {
                image,
                export_symbols: export_symbols.into_boxed_slice(),
                export_parameter_orders: export_parameter_orders.into_boxed_slice(),
            }
        };

        let mut state = self.state.borrow_mut();
        let era_pin = state.next_era_pin;
        state.next_era_pin = era_pin.checked_add(1).ok_or_else(|| {
            ProviderLoadHostError::PlacementFailed("provider era counter overflowed".into())
        })?;
        let operation_count = matched.member_machines.len();
        let legacy_exported_machine_id = matched
            .member_machines
            .first()
            .map_or(0, |machine| machine.get());
        state.eras.push(InstalledHostEra {
            era_pin,
            kind: installed_kind,
        });
        Ok(LoadedHostProvider {
            era_pin,
            operation_count,
            legacy_exported_machine_id,
        })
    }

    fn invoke_provider_operation(
        &self,
        era_pin: u64,
        operation_index: usize,
        arguments: &[u64],
        byte_slices: &mut [RuntimeCallableByteSliceArgument],
    ) -> Result<u64, ProviderInvokeError> {
        let mut state = self.state.borrow_mut();
        let Some(era) = state.eras.iter_mut().find(|era| era.era_pin == era_pin) else {
            return Err(ProviderInvokeError::UnknownEra(era_pin));
        };
        match &mut era.kind {
            InstalledHostEraKind::Native {
                image,
                export_symbols,
                export_parameter_orders,
            } => {
                let Some(symbol) = export_symbols.get(operation_index) else {
                    return Err(ProviderInvokeError::UnknownOperation {
                        era_pin,
                        operation_index,
                    });
                };
                if byte_slices.is_empty() {
                    image
                        .invoke_export_ptr_args(symbol, arguments)
                        .map_err(|error| {
                            ProviderInvokeError::ExecutionFailed(error.to_string().into())
                        })
                } else {
                    let Some(parameter_order) = export_parameter_orders.get(operation_index) else {
                        return Err(ProviderInvokeError::UnknownOperation {
                            era_pin,
                            operation_index,
                        });
                    };
                    let mut scalar_iter = arguments.iter();
                    let mut slice_iter = byte_slices.iter_mut();
                    let mut export_args = Vec::with_capacity(parameter_order.len());
                    for &parameter_kind in parameter_order.iter() {
                        match parameter_kind {
                            BoundaryParameterKind::Scalar => {
                                let Some(&raw_value) = scalar_iter.next() else {
                                    return Err(ProviderInvokeError::ArgumentCountMismatch {
                                        expected: parameter_order
                                            .iter()
                                            .filter(|kind| {
                                                matches!(kind, BoundaryParameterKind::Scalar)
                                            })
                                            .count(),
                                        actual: arguments.len(),
                                    });
                                };
                                export_args.push(NativeExportArg::Scalar(raw_value));
                            }
                            BoundaryParameterKind::Structural => {
                                let Some(slice_arg) = slice_iter.next() else {
                                    return Err(ProviderInvokeError::ArgumentCountMismatch {
                                        expected: parameter_order
                                            .iter()
                                            .filter(|kind| {
                                                matches!(kind, BoundaryParameterKind::Structural)
                                            })
                                            .count(),
                                        actual: byte_slices.len(),
                                    });
                                };
                                if slice_arg.mutable {
                                    export_args.push(NativeExportArg::MutableBytes(
                                        slice_arg.bytes.as_mut_slice(),
                                    ));
                                } else {
                                    export_args.push(NativeExportArg::SharedBytes(
                                        slice_arg.bytes.as_slice(),
                                    ));
                                }
                            }
                        }
                    }
                    if scalar_iter.next().is_some() {
                        return Err(ProviderInvokeError::ArgumentCountMismatch {
                            expected: parameter_order
                                .iter()
                                .filter(|kind| matches!(kind, BoundaryParameterKind::Scalar))
                                .count(),
                            actual: arguments.len(),
                        });
                    }
                    if slice_iter.next().is_some() {
                        return Err(ProviderInvokeError::ArgumentCountMismatch {
                            expected: parameter_order
                                .iter()
                                .filter(|kind| matches!(kind, BoundaryParameterKind::Structural))
                                .count(),
                            actual: byte_slices.len(),
                        });
                    }
                    image
                        .invoke_export_args(symbol, &mut export_args)
                        .map_err(|error| {
                            ProviderInvokeError::ExecutionFailed(error.to_string().into())
                        })
                }
            }
            InstalledHostEraKind::PortablePsi {
                artifact,
                member_machines,
            }
            | InstalledHostEraKind::WasmVerified {
                artifact,
                member_machines,
            } => {
                let Some(&machine_id) = member_machines.get(operation_index) else {
                    return Err(ProviderInvokeError::UnknownOperation {
                        era_pin,
                        operation_index,
                    });
                };
                invoke_verified_psi_export(artifact, machine_id, arguments, byte_slices)
            }
            InstalledHostEraKind::Retired | InstalledHostEraKind::Quarantined(_) => {
                Err(ProviderInvokeError::RetiredEra(era_pin))
            }
        }
    }

    fn retire_provider(
        &self,
        era_pin: u64,
    ) -> Result<ProviderRetirementReport, ProviderInvokeError> {
        let mut state = self.state.borrow_mut();
        let Some(era) = state.eras.iter_mut().find(|era| era.era_pin == era_pin) else {
            return Err(ProviderInvokeError::UnknownEra(era_pin));
        };
        let previous = std::mem::replace(&mut era.kind, InstalledHostEraKind::Retired);
        match previous {
            InstalledHostEraKind::Native { image, .. } => {
                match image.retire(true, true, true, true) {
                    Ok(writable) => {
                        writable.reclaim();
                        Ok(ProviderRetirementReport {
                            era_pin,
                            quarantined: false,
                        })
                    }
                    Err((quarantined, _)) => {
                        era.kind = InstalledHostEraKind::Quarantined(quarantined);
                        Ok(ProviderRetirementReport {
                            era_pin,
                            quarantined: true,
                        })
                    }
                }
            }
            InstalledHostEraKind::PortablePsi { .. }
            | InstalledHostEraKind::WasmVerified { .. } => Ok(ProviderRetirementReport {
                era_pin,
                quarantined: false,
            }),
            InstalledHostEraKind::Retired => Err(ProviderInvokeError::RetiredEra(era_pin)),
            InstalledHostEraKind::Quarantined(quarantined) => {
                era.kind = InstalledHostEraKind::Quarantined(quarantined);
                Ok(ProviderRetirementReport {
                    era_pin,
                    quarantined: true,
                })
            }
        }
    }

    fn accounting(&self) -> StagedPlacementAccounting {
        self.state.borrow().ledger.snapshot()
    }
}
