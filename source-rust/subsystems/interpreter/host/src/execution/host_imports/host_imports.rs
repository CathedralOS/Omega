// We bind admitted host operation slots (`bind`, `HostContext`) to typed
// interpreter adapters and return `InstalledAdapters` recording which slots
// won descriptor, numeric, timer, or synchronous contracts.
//
// Each slot's `BoundarySettlementRealization` selects its family while its
// complete declaration selects the typed adapter. Builtin realizations bind
// directly (`BufferedOutput`, `NumericImport`, `WasmIntrinsicImport`);
// `NormalizedForeignCall` realizations are matched in priority order across
// specialized in-host adapters (process/command-line, topology, confined
// filesystems, stdio, numerics, allocation/VM, clock, descriptor I/O, network
// address, GUI, Wasm) before falling back to an explicit isolated
// `native_provider::NativeImport`. Every modeled foreign call passes
// `admit_exact_foreign_call` (valid entry mechanism, no callback
// materializations, no unsupported proof/output residue, normal completion, and
// a validated `CallSignature`).

// Scope boundary: `HostContext::new` refuses combining `Mapped` directories
// with an unrestricted native provider or native services because a native
// worker cannot be confined to directory mappings. Output stays in
// `BufferedStreams`, stdin reads only the caller's finite replay stream, and
// only the winning adapter contributes serial synchronization facts to
// `InstalledAdapters`.

macro_rules! import_signature_via_clone {
    ($name:ty) => {
        impl TerminalImportAdapter for $name {
            fn implemented_signature(&self) -> TerminalImportSignature {
                self.signature.clone()
            }
        }
    };
    // An adapter that may serve a guest admitted without producer trust, when
    // `$serves` holds for this installation.
    ($name:ty, contained: |$adapter:ident| $serves:expr) => {
        impl TerminalImportAdapter for $name {
            fn implemented_signature(&self) -> TerminalImportSignature {
                self.signature.clone()
            }
            fn serves_contained_execution(&self) -> bool {
                let $adapter = self;
                $serves
            }
        }
    };
}

#[path = "clock/clock.rs"]
pub(super) mod clock;
pub(super) mod compiler_invocation;
mod embedding;
#[path = "filesystem/filesystem.rs"]
mod filesystem;
mod host_services;
#[path = "io/io.rs"]
mod io;
mod linux_arguments;
mod macos_gui;
#[path = "native_provider/native_provider.rs"]
mod native_provider;
#[path = "numerics/numerics.rs"]
mod numerics;
mod process;
pub(super) mod program_launch;
pub(super) mod provider_loader;
#[path = "storage/storage.rs"]
mod storage;
mod topology;
mod wasm;
mod windows_gui;
mod windows_network;

/// O(log T) `StructuralDeclarations` view over a canonically sorted slice of
/// `StructuralTypeDeclaration` rows (such as `program.module().types.structural_types`).
#[derive(Clone, Copy)]
pub(in crate::execution::host_imports) struct SortedStructuralTypes<'a>(
    pub(in crate::execution::host_imports) &'a [terminal_psi::StructuralTypeDeclaration],
);

impl<'a> terminal_semantics::StructuralDeclarations<'a> for SortedStructuralTypes<'a> {
    fn unique(
        &self,
        id: semantic_vocabulary::StructuralTypeId,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        let first = self.0.first()?;
        if id < first.id {
            return None;
        }
        if id == first.id {
            return Some(first);
        }
        let last_index = self.0.len() - 1;
        if last_index == 0 {
            return None;
        }
        let last = &self.0[last_index];
        if id > last.id {
            return None;
        }
        if id == last.id {
            return Some(last);
        }
        if last_index <= 1 {
            return None;
        }
        if let Some(slot) = usize::try_from(id.get())
            .ok()
            .and_then(|raw| raw.checked_sub(1))
            && let Some(row) = self.0.get(slot)
            && row.id == id
        {
            return Some(row);
        }
        let offset = self.0[1..last_index]
            .binary_search_by_key(&id, |row| row.id)
            .ok()?;
        Some(&self.0[offset + 1])
    }

    fn representation_view(
        &self,
        view: semantic_vocabulary::StructuralTypeId,
        stored: Option<semantic_vocabulary::ScalarType>,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        terminal_semantics::representation_view_declaration(
            std::iter::once(self.unique(view)?),
            view,
            stored,
        )
    }

    fn inline_carrier(
        &self,
        field: &terminal_psi::StructuralFieldDeclaration,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        if field.relevance.is_erased() {
            return None;
        }
        terminal_semantics::inline_carrier_declaration(
            std::iter::once(self.unique(field.inline_carrier?)?),
            field,
        )
    }

    fn leaf_declaration(
        &self,
        field_type: &terminal_psi::StructuralFieldType,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        if let terminal_psi::StructuralFieldType::Structural(id) = field_type {
            return self.unique(*id);
        }
        field_type.leaf_declaration(self.0.iter())
    }
}

use io::{buffered_output, descriptor_io, descriptor_mode, network_address};
use numerics::{
    affine_transform, c_integer_word, c_string_length, integer_division, integer_parsing,
    native_word, scalar_codec, scalar_record,
};
use storage::{allocation, borrowed_storage, virtual_memory};

use published_runtime_input::RuntimeHostProvisions as TerminalRuntimeHostProvisions;
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, ScalarType};
use target::TargetProfile;
use target_vocabulary::{BoundaryRealization, BoundarySettlementRealization};
use terminal_interpreter::{
    TerminalEffect, TerminalEffectRejection, TerminalImportSignature, TerminalInstance,
    TerminalProgram, TerminalScalarValue, TerminalStructuralValue,
};
use terminal_psi::{BoundaryCompletion, BoundaryMachineResult};

use super::TerminalRuntimeError;

/// Ordinary host calls and nonreturning external outcomes have different binding APIs in Psi.
#[derive(Default)]
pub(super) struct HostBoundarySelections {
    pub imports: Vec<semantic_vocabulary::BoundaryMachineId>,
    pub external_completions: Vec<semantic_vocabulary::BoundaryMachineId>,
}

impl HostBoundarySelections {
    pub(super) fn from_provisions(
        program: &TerminalProgram,
        provisions: &TerminalRuntimeHostProvisions,
    ) -> Self {
        let mut selections = Self::default();
        for provision in provisions.host() {
            if matches!(&provision.realization,
                BoundarySettlementRealization::NormalizedForeignCall(binding)
                    if matches!(binding.mechanism, target_vocabulary::NormalizedForeignCallMechanism::Component { .. }))
                || executes_internally(program, provision)
            {
                continue;
            }
            if program
                .external_completion_requirement(provision.boundary)
                .is_some()
            {
                selections.external_completions.push(provision.boundary);
            } else {
                selections.imports.push(provision.boundary);
            }
        }
        for declaration in &program.module().interfaces.boundary_machines {
            if (terminal_semantics::hosted_program_launcher(program.module(), declaration)
                .is_some()
                || terminal_semantics::hosted_compiler_invocation(program.module(), declaration)
                    .is_some()
                || terminal_semantics::hosted_provider_loader(program.module(), declaration)
                    .is_some())
                && !selections.imports.contains(&declaration.id)
            {
                selections.imports.push(declaration.id);
            }
        }
        selections
    }
}

fn executes_internally(
    program: &TerminalProgram,
    provision: &published_runtime_input::TerminalRuntimeHostProvision,
) -> bool {
    program.executes_boundary_internally(provision.boundary)
        || matches!(
            provision.realization,
            BoundarySettlementRealization::Builtin(BoundaryRealization::AccessorScalarAccess(_))
        )
}

#[derive(Clone, Copy)]
enum OutputKind {
    Line,
    Byte,
}

pub(super) fn admit_exact_foreign_call(
    signature: &TerminalImportSignature,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    binding: &target_vocabulary::NormalizedForeignCallBinding,
    native_signature: &calling_conventions::CallSignature,
) -> Result<(), TerminalRuntimeError> {
    admit_exact_foreign_call_with_crash_policy(
        signature,
        declaration,
        binding,
        native_signature,
        false,
    )
}

pub(super) fn admit_exact_foreign_call_allowing_crash_routes(
    signature: &TerminalImportSignature,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    binding: &target_vocabulary::NormalizedForeignCallBinding,
    native_signature: &calling_conventions::CallSignature,
) -> Result<(), TerminalRuntimeError> {
    admit_exact_foreign_call_with_crash_policy(
        signature,
        declaration,
        binding,
        native_signature,
        true,
    )
}

fn admit_exact_foreign_call_with_crash_policy(
    signature: &TerminalImportSignature,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    binding: &target_vocabulary::NormalizedForeignCallBinding,
    native_signature: &calling_conventions::CallSignature,
    allow_crash_routes: bool,
) -> Result<(), TerminalRuntimeError> {
    if !binding.has_valid_entry_mechanism() {
        return Err(TerminalRuntimeError::InvalidProvision(
            "foreign call binding has no valid entry mechanism",
        ));
    }
    if !binding
        .boundary_entry_plan
        .call
        .callback_materializations
        .is_empty()
    {
        return Err(TerminalRuntimeError::InvalidProvision(
            "foreign call binding retains callback materializations",
        ));
    }
    // Scalar promises are checked against the actual normal result by the
    // interpreter's shared boundary completion. Materialized obligations below
    // still need a provider that can supply them.
    if !declaration.normal_qualifications.is_empty()
        || !declaration.content_guarantees.is_empty()
        || !declaration.program_local_root_introductions.is_empty()
        || (!allow_crash_routes && !declaration.crash_routes.is_empty())
    {
        return Err(TerminalRuntimeError::InvalidProvision(
            "foreign declaration retains residue obligations this runtime does not supply",
        ));
    }
    if signature.completion != terminal_psi::BoundaryCompletion::NormalReturn {
        return Err(TerminalRuntimeError::InvalidProvision(
            "foreign call declaration does not complete with a normal return",
        ));
    }
    calling_conventions::validate_boundary_entry_plan(
        binding.boundary_entry_plan.clone(),
        native_signature,
    )
    .map_err(|diagnostic| {
        TerminalRuntimeError::missing(
            "runtime-host-foreign-call-abi",
            format!("foreign boundary-entry plan rejected: {diagnostic}"),
        )
    })?;
    Ok(())
}

pub(super) struct CallOperands<'effect> {
    pub(super) boundary: &'effect BoundaryMachineId,
    pub(super) arguments: &'effect [TerminalScalarValue],
    pub(super) structural_arguments: &'effect [TerminalStructuralValue],
    pub(super) byte_sequence_arguments: &'effect [Option<Vec<u8>>],
    pub(super) result: &'effect BoundaryMachineResult,
}

pub(super) fn call_operands<'effect, E>(
    effect: &'effect TerminalEffect,
    refuse: impl FnOnce() -> E,
) -> Result<CallOperands<'effect>, E> {
    let TerminalEffect::BoundaryCall {
        site: terminal_interpreter::TerminalEffectWait { boundary, .. },
        arguments,
        structural_arguments,
        byte_sequence_arguments,
        result,
        ..
    } = effect
    else {
        return Err(refuse());
    };
    Ok(CallOperands {
        boundary,
        arguments,
        structural_arguments,
        byte_sequence_arguments,
        result,
    })
}

pub(super) fn refusal(message: &'static str) -> impl Fn() -> TerminalEffectRejection + Copy {
    move || TerminalEffectRejection::new(message)
}

pub(super) fn unprovisioned(message: &'static str) -> impl Fn() -> TerminalRuntimeError + Copy {
    move || TerminalRuntimeError::InvalidProvision(message)
}

pub(super) fn host_supplies_target(target: TargetProfile) -> bool {
    match target {
        TargetProfile::LinuxX64 => cfg!(all(target_os = "linux", target_arch = "x86_64")),
        TargetProfile::LinuxArm64 => cfg!(all(target_os = "linux", target_arch = "aarch64")),
        TargetProfile::MacosArm64 => cfg!(all(target_os = "macos", target_arch = "aarch64")),
        TargetProfile::MacosX64 => cfg!(all(target_os = "macos", target_arch = "x86_64")),
        TargetProfile::WindowsX64 => cfg!(all(target_os = "windows", target_arch = "x86_64")),
        TargetProfile::WindowsArm64 => cfg!(all(target_os = "windows", target_arch = "aarch64")),
        TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64
        | TargetProfile::IosArm64
        | TargetProfile::IosArm64Simulator => false,
    }
}

/// Whether the binding names the C library `symbol` of its target on a host
/// that supplies that target. Use this for an import whose result depends on
/// the host's own C library.
pub(super) fn matches_platform_c_symbol(
    binding: &target_vocabulary::NormalizedForeignCallBinding,
    symbol: &[u8],
    darwin_install_names: &[&[u8]],
    windows_library: Option<&[u8]>,
) -> Result<bool, TerminalRuntimeError> {
    if !binding
        .foreign_import_locator()
        .is_some_and(|locator| host_supplies_target(locator.target()))
    {
        return Ok(false);
    }
    matches_c_library_symbol(binding, symbol, darwin_install_names, windows_library)
}

fn validate_hosted_c_coordinate(bytes: &[u8]) -> Result<(), TerminalRuntimeError> {
    if bytes.is_empty() || bytes.contains(&0) {
        return Err(TerminalRuntimeError::InvalidProvision(
            "a hosted C symbol spelling is not a valid locator for its target",
        ));
    }
    Ok(())
}

/// Whether the binding names the C library `symbol` of its target: glibc's
/// versioned `libc.so.6` on Linux, one of `darwin_install_names` on macOS, or
/// `windows_library` on Windows. An import that computes the same value on
/// every host, such as `abs` or `strlen`, can serve any target.
pub(super) fn matches_c_library_symbol(
    binding: &target_vocabulary::NormalizedForeignCallBinding,
    symbol: &[u8],
    darwin_install_names: &[&[u8]],
    windows_library: Option<&[u8]>,
) -> Result<bool, TerminalRuntimeError> {
    let Some(locator) = binding.foreign_import_locator() else {
        return Ok(false);
    };
    let target = locator.target();
    match target {
        TargetProfile::LinuxX64 | TargetProfile::LinuxArm64 => {
            validate_hosted_c_coordinate(symbol)?;
            let expected_version: &[u8] = if target == TargetProfile::LinuxX64 {
                b"GLIBC_2.2.5"
            } else {
                b"GLIBC_2.17"
            };
            Ok(matches!(
                locator.locator(),
                target::ForeignLocatorCandidate::ElfVersioned {
                    object,
                    symbol: candidate_symbol,
                    version,
                } if object.as_slice() == b"libc.so.6"
                    && candidate_symbol.as_slice() == symbol
                    && version.as_slice() == expected_version
            ))
        }
        TargetProfile::MacosArm64
        | TargetProfile::MacosX64
        | TargetProfile::IosArm64
        | TargetProfile::IosArm64Simulator => {
            validate_hosted_c_coordinate(symbol)?;
            for expected_install_name in darwin_install_names {
                validate_hosted_c_coordinate(expected_install_name)?;
                if matches!(
                    locator.locator(),
                    target::ForeignLocatorCandidate::MachODylibSymbol {
                        install_name,
                        symbol: candidate_symbol,
                    } if install_name.as_slice() == *expected_install_name
                        && candidate_symbol.strip_prefix(b"_") == Some(symbol)
                ) {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        TargetProfile::WindowsX64 | TargetProfile::WindowsArm64 => {
            let Some(expected_library) = windows_library else {
                return Ok(false);
            };
            validate_hosted_c_coordinate(expected_library)?;
            validate_hosted_c_coordinate(symbol)?;
            Ok(matches!(
                locator.locator(),
                target::ForeignLocatorCandidate::PeByName { library, export }
                    if library.as_slice() == expected_library && export.as_slice() == symbol
            ))
        }
        TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64 => Ok(false),
    }
}

pub struct HostContext<'host> {
    output: buffered_output::BufferedStreams, // Shared across root and child components.
    input: Option<std::sync::Arc<std::sync::Mutex<super::TerminalStandardInput<'host>>>>, // Finite replay stdin cursor; `None` denies stdin.
    clock: Option<std::sync::Arc<std::sync::Mutex<clock::TerminalClockEnvironment>>>, // Shared snapshot or live clock environment.
    addresses: std::sync::Arc<std::sync::Mutex<network_address::AddressValues>>, // Append-only opaque `in_addr` store.
    native: native_provider::NativeContext,
    filesystem: filesystem::FilesystemContext,
    host_directory: Option<std::sync::Arc<std::path::Path>>, // Set only for `HostDirectory`; also sets the native sponsor's cwd.
    mapped_directories: Option<platform_custody::directory_mappings::DirectoryMappings>, // Set only for `Mapped`; mutually exclusive with native sponsor.
    program_launch: program_launch::TerminalProgramLaunchDelegation,
    compiler_invocation: compiler_invocation::TerminalCompilerInvocationDelegation<'host>,
    provider_loader: provider_loader::TerminalProviderLoaderDelegation,
    target_profile: Option<TargetProfile>,
    guest_arguments: Option<Vec<std::sync::Arc<str>>>,
    allocations: std::sync::Arc<std::sync::Mutex<allocation::AllocationValues>>, // Shared emulated heap/VM allocation table; charged to containment account when present.
}
impl<'host> HostContext<'host> {
    pub(crate) fn with_output_limits(
        mut self,
        limits: Option<super::TerminalOutputLimits>,
    ) -> Self {
        self.output.limits = limits;
        self
    }

    pub(crate) fn with_program_launch(
        mut self,
        program_launch: program_launch::TerminalProgramLaunchDelegation,
    ) -> Self {
        self.program_launch = program_launch;
        self
    }

    pub(crate) fn with_compiler_invocation(
        mut self,
        compiler_invocation: compiler_invocation::TerminalCompilerInvocationDelegation<'host>,
    ) -> Self {
        self.compiler_invocation = compiler_invocation;
        self
    }

    pub(crate) fn with_provider_loader(
        mut self,
        provider_loader: provider_loader::TerminalProviderLoaderDelegation,
    ) -> Self {
        self.provider_loader = provider_loader;
        self
    }

    pub(crate) fn with_target_profile(mut self, target_profile: Option<TargetProfile>) -> Self {
        self.target_profile = target_profile;
        self
    }

    pub(crate) fn with_guest_arguments(
        mut self,
        guest_arguments: Vec<std::sync::Arc<str>>,
    ) -> Self {
        self.guest_arguments = Some(guest_arguments);
        self
    }

    pub(crate) fn with_stream_to_host_stdio(mut self, enabled: bool) -> Self {
        self.output.set_stream_to_host_stdio(enabled);
        self
    }

    /// Charges emulated allocations to the invocation account of a contained
    /// guest.
    pub(crate) fn with_allocation_account(
        self,
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
    ) -> Self {
        if let (Some(account), Ok(mut values)) = (account, self.allocations.lock()) {
            values.charge_to(account.clone());
        }
        self
    }

    pub fn finish_native_provider(&self) -> Result<(), TerminalRuntimeError> {
        self.native.finish().map_err(|error| {
            TerminalRuntimeError::missing(super::NATIVE_PROVIDER_RETIREMENT, error.reason)
        })
    }
    pub fn new(
        input: Option<super::TerminalStandardInput<'host>>,
        clock: Option<clock::TerminalClockEnvironment>,
        native_provider: Option<native_provider_runtime::NativeProviderCommand>,
        native_services: super::TerminalNativeServiceDelegation,
        filesystem: super::TerminalFilesystemDelegation,
    ) -> Result<Self, TerminalRuntimeError> {
        if matches!(filesystem, super::TerminalFilesystemDelegation::Mapped(_))
            && (native_provider.is_some()
                || native_services != super::TerminalNativeServiceDelegation::Unprovided)
        {
            return Err(TerminalRuntimeError::InvalidProvision(
                "live directory mappings cannot confine an unrestricted native sponsor",
            ));
        }
        // The sponsor resolves its own relative paths (libc, Windows), so a
        // rooted namespace starts it in that root as well.
        let native_provider = native_provider.map(|mut command| {
            if let super::TerminalFilesystemDelegation::HostDirectory(root) = &filesystem {
                command.current_dir(root);
            }
            command
        });
        let host_directory = match &filesystem {
            super::TerminalFilesystemDelegation::HostDirectory(root) => {
                Some(std::sync::Arc::clone(root))
            }
            super::TerminalFilesystemDelegation::Unprovided
            | super::TerminalFilesystemDelegation::StandardStreamsOnly
            | super::TerminalFilesystemDelegation::HostNamespace
            | super::TerminalFilesystemDelegation::Mapped(_)
            | super::TerminalFilesystemDelegation::Private { .. } => None,
        };
        let mapped_directories = match &filesystem {
            super::TerminalFilesystemDelegation::Mapped(mappings) => Some(mappings.clone()),
            super::TerminalFilesystemDelegation::Unprovided
            | super::TerminalFilesystemDelegation::StandardStreamsOnly
            | super::TerminalFilesystemDelegation::HostNamespace
            | super::TerminalFilesystemDelegation::HostDirectory(_)
            | super::TerminalFilesystemDelegation::Private { .. } => None,
        };
        let allocations = std::sync::Arc::new(std::sync::Mutex::new(
            allocation::AllocationValues::default(),
        ));
        Ok(Self {
            native: native_provider::NativeContext::new(
                native_provider,
                native_services,
                std::sync::Arc::clone(&allocations),
            ),
            filesystem: filesystem::FilesystemContext::new(filesystem)?,
            host_directory,
            mapped_directories,
            program_launch: program_launch::TerminalProgramLaunchDelegation::Unprovided,
            compiler_invocation:
                compiler_invocation::TerminalCompilerInvocationDelegation::Unprovided,
            provider_loader: provider_loader::TerminalProviderLoaderDelegation::Unprovided,
            target_profile: None,
            guest_arguments: None,
            output: buffered_output::BufferedStreams::new(None),
            input: input.map(|reader| std::sync::Arc::new(std::sync::Mutex::new(reader))),
            clock: clock.map(|snapshot| std::sync::Arc::new(std::sync::Mutex::new(snapshot))),
            addresses: std::sync::Arc::new(std::sync::Mutex::new(
                network_address::AddressValues::default(),
            )),
            allocations,
        })
    }

    pub(super) fn declared_files(&self) -> Result<crate::ObservedFiles, TerminalRuntimeError> {
        self.filesystem.declared_files()
    }
}

pub(super) trait HostBindingTarget<'host> {
    fn execution_root(&self) -> Option<semantic_vocabulary::MachineId> {
        None
    }
    fn bind_storage_resolver(
        &mut self,
        resolver: std::rc::Rc<allocation::AllocationStorage>,
    ) -> Result<(), TerminalRuntimeError>;
    fn bind_runtime_callable_dispatcher(
        &mut self,
        dispatcher: std::rc::Rc<provider_loader::LiveProviderCallableDispatcher>,
    ) -> Result<(), TerminalRuntimeError>;
    fn import(&self, slot: BoundaryMachineId) -> Option<&terminal_psi::BoundaryMachineDeclaration>;
    fn bind_import(
        &mut self,
        slot: BoundaryMachineId,
        adapter: impl terminal_interpreter::TerminalImportAdapter + 'host,
    ) -> Result<(), TerminalRuntimeError>;
}
impl<'host> HostBindingTarget<'host> for TerminalInstance<'host, '_> {
    fn execution_root(&self) -> Option<semantic_vocabulary::MachineId> {
        Some(self.selected_entry_machine())
    }
    fn bind_storage_resolver(
        &mut self,
        resolver: std::rc::Rc<allocation::AllocationStorage>,
    ) -> Result<(), TerminalRuntimeError> {
        self.bind_storage_resolver(resolver)
            .map_err(|error| TerminalRuntimeError::missing("runtime-provider-storage", error))
    }
    fn bind_runtime_callable_dispatcher(
        &mut self,
        dispatcher: std::rc::Rc<provider_loader::LiveProviderCallableDispatcher>,
    ) -> Result<(), TerminalRuntimeError> {
        self.bind_runtime_callable_dispatcher(dispatcher)
            .map_err(|error| TerminalRuntimeError::missing("runtime-provider-loader", error))
    }
    fn import(&self, slot: BoundaryMachineId) -> Option<&terminal_psi::BoundaryMachineDeclaration> {
        self.import(slot)
    }
    fn bind_import(
        &mut self,
        slot: BoundaryMachineId,
        adapter: impl terminal_interpreter::TerminalImportAdapter + 'host,
    ) -> Result<(), TerminalRuntimeError> {
        self.bind_import(slot, adapter)
            .map_err(TerminalRuntimeError::Binding)
    }
}
impl<'host> HostBindingTarget<'host> for terminal_interpreter::TerminalComponentBinding<'host, '_> {
    fn bind_storage_resolver(
        &mut self,
        resolver: std::rc::Rc<allocation::AllocationStorage>,
    ) -> Result<(), TerminalRuntimeError> {
        self.bind_storage_resolver(resolver)
            .map_err(|error| TerminalRuntimeError::missing("runtime-provider-storage", error))
    }
    fn bind_runtime_callable_dispatcher(
        &mut self,
        dispatcher: std::rc::Rc<provider_loader::LiveProviderCallableDispatcher>,
    ) -> Result<(), TerminalRuntimeError> {
        self.bind_runtime_callable_dispatcher(dispatcher)
            .map_err(|error| TerminalRuntimeError::missing("runtime-provider-loader", error))
    }
    fn import(&self, slot: BoundaryMachineId) -> Option<&terminal_psi::BoundaryMachineDeclaration> {
        self.import(slot)
    }
    fn bind_import(
        &mut self,
        slot: BoundaryMachineId,
        adapter: impl terminal_interpreter::TerminalImportAdapter + 'host,
    ) -> Result<(), TerminalRuntimeError> {
        self.bind_import(slot, adapter)
            .map_err(|reason| TerminalRuntimeError::ComponentBinding(reason.into()))
    }
}

fn bind_numeric_import<'host>(
    program: &TerminalProgram,
    instance: &mut impl HostBindingTarget<'host>,
    slot: BoundaryMachineId,
    realization: target_vocabulary::NearestIeeeFloatArithmeticRealization,
) -> Result<(), TerminalRuntimeError> {
    let adapter = interpreter_numeric_imports::NumericImport::for_import(
        program,
        instance.import(slot),
        realization,
    )
    .map_err(TerminalRuntimeError::InvalidProvision)?;
    instance.bind_import(slot, adapter)
}

// Only the adapter that won installation can contribute a serial fact.
// No caller or received file supplies these lists.
pub(super) struct InstalledAdapters {
    storage: std::rc::Rc<allocation::AllocationStorage>,
    pub(super) descriptors: Vec<BoundaryMachineId>,
    pub(super) numeric: Vec<BoundaryMachineId>,
    pub(super) timers: Vec<BoundaryMachineId>,
    pub(super) synchronous: Vec<BoundaryMachineId>,
}

impl InstalledAdapters {
    pub(super) fn storage(&self) -> &allocation::AllocationStorage {
        self.storage.as_ref()
    }
}

// A synchronous host call may block the calling thread. It cannot suspend
// the guest or enter another guest service. Never infer either guarantee
// from an OS locator, target, or WASI operation. A missing checked callable
// contributes no fact to the serial verifier.
fn synchronous_foreign_call(declaration: &terminal_psi::BoundaryMachineDeclaration) -> bool {
    declaration.completion == BoundaryCompletion::NormalReturn
        && declaration.published_synchronous_entries.is_empty()
        && declaration.declaration.as_ref().is_some_and(|checked| {
            checked.execution == terminal_psi::CheckedBoundaryExecution::Provider
                && !checked.source.published_may_suspend
        })
}

pub(super) fn bind<'host>(
    program: &TerminalProgram,
    instance: &mut impl HostBindingTarget<'host>,
    provisions: Option<&TerminalRuntimeHostProvisions>,
    imports: &[BoundaryMachineId],
    context: &HostContext<'host>,
) -> Result<InstalledAdapters, TerminalRuntimeError> {
    let output = context.output.clone();
    let input = &context.input;
    let clock = &context.clock;
    let addresses = &context.addresses;
    let allocations = &context.allocations;
    let wasm_state = std::rc::Rc::new(std::cell::RefCell::new(wasm::WasmHostState::new(
        output.clone(),
        input.clone(),
        clock.clone(),
        &context.filesystem,
        context.host_directory.clone(),
        context.mapped_directories.clone(),
        context.guest_arguments.clone().unwrap_or_default(),
        std::sync::Arc::clone(allocations),
    )));
    let storage = std::rc::Rc::new(allocation::AllocationStorage {
        values: std::sync::Arc::clone(allocations),
    });
    instance.bind_storage_resolver(storage.clone())?;
    let provider_callable_table = match &context.provider_loader {
        provider_loader::TerminalProviderLoaderDelegation::Granted(host) => {
            let table = provider_loader::LiveProviderCallableTable::new(std::rc::Rc::clone(host));
            instance.bind_runtime_callable_dispatcher(std::rc::Rc::new(
                provider_loader::LiveProviderCallableDispatcher::new(table.clone()),
            ))?;
            Some(table)
        }
        provider_loader::TerminalProviderLoaderDelegation::Unprovided => None,
    };
    let mut installed = InstalledAdapters {
        storage,
        descriptors: Vec::new(),
        numeric: Vec::new(),
        timers: Vec::new(),
        synchronous: Vec::new(),
    };
    let mut emulates_allocation = false;
    for provision in provisions.map_or(&[][..], TerminalRuntimeHostProvisions::host) {
        if imports.contains(&provision.boundary)
            && let BoundarySettlementRealization::NormalizedForeignCall(binding) =
                &provision.realization
        {
            emulates_allocation |= allocation::emulates_allocation(binding)?;
        }
    }
    let linux_argument_files = std::sync::Arc::new(linux_arguments::LinuxArgumentFiles::default());
    let linux_topology_files = std::sync::Arc::new(std::sync::Mutex::new(
        topology::LinuxTopologyFiles::default(),
    ));
    let windows_stdio_last_error = std::sync::Arc::new(std::sync::atomic::AtomicU32::new(0));
    for slot in imports {
        if let Some(declaration) = instance.import(*slot)
            && let Some(adapter) = program_launch::ProgramLauncherImport::admit(
                program,
                declaration,
                &context.program_launch,
                context.mapped_directories.as_ref(),
            )?
        {
            instance.bind_import(*slot, adapter)?;
            installed.synchronous.push(*slot);
            continue;
        }
        if let Some(declaration) = instance.import(*slot)
            && let Some(adapter) = compiler_invocation::CompilerInvocationImport::admit(
                program,
                declaration,
                context.compiler_invocation,
            )?
        {
            instance.bind_import(*slot, adapter)?;
            installed.synchronous.push(*slot);
            continue;
        }
        if let Some(declaration) = instance.import(*slot)
            && let Some(adapter) = provider_loader::LiveProviderLoaderImport::admit(
                program,
                declaration,
                context.target_profile,
                &context.provider_loader,
                provider_callable_table.as_ref(),
            )?
        {
            instance.bind_import(*slot, adapter)?;
            installed.synchronous.push(*slot);
            continue;
        }
        let provision = provisions
            .and_then(|provisions| {
                provisions
                    .host()
                    .iter()
                    .find(|provision| provision.boundary == *slot)
            })
            .ok_or_else(|| {
                TerminalRuntimeError::missing(
                    "runtime-host-import-bindings",
                    format!("slot {slot:?} has no admitted host realization"),
                )
            })?;
        let kind = match provision.realization {
            BoundarySettlementRealization::Builtin(BoundaryRealization::LinuxWriteLine(_)) => {
                OutputKind::Line
            }
            BoundarySettlementRealization::Builtin(BoundaryRealization::HostedWriteByteI32(_)) => {
                OutputKind::Byte
            }
            BoundarySettlementRealization::Builtin(
                BoundaryRealization::NearestIeeeFloatArithmetic(realization),
            ) => {
                bind_numeric_import(program, instance, *slot, realization)?;
                installed.numeric.push(*slot);
                continue;
            }
            BoundarySettlementRealization::Builtin(BoundaryRealization::WasmIntrinsic) => {
                let declaration =
                    instance
                        .import(*slot)
                        .ok_or(TerminalRuntimeError::InvalidProvision(
                            "wasm intrinsic provision names no demanded import",
                        ))?;
                let adapter = wasm::WasmIntrinsicImport::admit(
                    program.module(),
                    declaration,
                    std::rc::Rc::clone(&wasm_state),
                )?;
                let synchronous =
                    adapter.completes_locally(program.module(), instance.execution_root(), *slot);
                instance.bind_import(*slot, adapter)?;
                if synchronous {
                    installed.synchronous.push(*slot);
                }
                continue;
            }
            BoundarySettlementRealization::NormalizedForeignCall(ref binding) => {
                let declaration =
                    instance
                        .import(*slot)
                        .ok_or(TerminalRuntimeError::InvalidProvision(
                            "foreign host provision names no demanded import",
                        ))?;
                if !declaration.declaration.as_ref().is_some_and(|checked| {
                    checked.execution == terminal_psi::CheckedBoundaryExecution::Provider
                        && checked.source.contract != [0; 32]
                        && checked.source.callable == declaration.identity
                }) || !binding.has_valid_entry_mechanism()
                    || !provisions.is_some_and(|provisions| {
                        provisions.matches_host_requirement(
                            declaration,
                            binding,
                            &program.module().identities,
                        )
                    })
                {
                    return Err(TerminalRuntimeError::InvalidProvision(
                        "foreign host binding does not match its admitted requirement row",
                    ));
                }
                // Adapters are tried in priority order; the first one that
                // admits the binding takes the slot, and an adapter error stops
                // the search.
                let synchronous = synchronous_foreign_call(declaration);
                macro_rules! bind_admitted {
                    ($admission:expr) => {
                        if let Some(adapter) = $admission? {
                            instance.bind_import(*slot, adapter)?;
                            if synchronous {
                                installed.synchronous.push(*slot);
                            }
                            continue;
                        }
                    };
                }
                let application =
                    provisions.and_then(|provisions| provisions.host_calling_application(*slot));
                let layouts = provisions.map_or(
                    &[][..],
                    TerminalRuntimeHostProvisions::borrowed_storage_layouts,
                );
                bind_admitted!(process::LinuxCommandLineImport::admit(
                    program,
                    declaration,
                    binding,
                    layouts,
                    context.guest_arguments.as_deref(),
                    std::sync::Arc::clone(&linux_argument_files),
                ));
                bind_admitted!(process::MacosCommandLineImport::admit(
                    program,
                    declaration,
                    binding,
                    layouts,
                    context.guest_arguments.as_deref(),
                ));
                bind_admitted!(topology::SystemTopologyImport::admit(
                    program,
                    &context.filesystem,
                    declaration,
                    binding,
                    layouts,
                    std::sync::Arc::clone(&linux_topology_files),
                ));
                bind_admitted!(filesystem::linux::LinuxFilesystemImport::admit(
                    &context.filesystem,
                    program,
                    declaration,
                    binding,
                    layouts,
                ));
                bind_admitted!(filesystem::ConfinedPosixLibcImport::admit(
                    &context.filesystem,
                    program,
                    declaration,
                    binding,
                    layouts,
                ));
                let admit_stdio = |allow_get_last_error| {
                    io::windows_stdio::WindowsStdIoImport::admit(
                        program,
                        declaration,
                        binding,
                        layouts,
                        input.as_ref().cloned(),
                        output.clone(),
                        std::sync::Arc::clone(&windows_stdio_last_error),
                        allow_get_last_error,
                    )
                };
                // A mapped filesystem has priority over the stdio fallback for GetLastError.
                let stdio = if let Some(adapter) = admit_stdio(false)? {
                    Some(adapter)
                } else {
                    bind_admitted!(filesystem::WindowsFilesystemImport::admit(
                        &context.filesystem,
                        program,
                        declaration,
                        binding,
                        layouts,
                    ));
                    admit_stdio(true)?
                };
                if let Some(adapter) = stdio {
                    let descriptor = adapter.uses_host_descriptor();
                    instance.bind_import(*slot, adapter)?;
                    if synchronous {
                        if descriptor {
                            installed.descriptors.push(*slot);
                        } else {
                            installed.synchronous.push(*slot);
                        }
                    }
                    continue;
                }
                let filesystem =
                    context
                        .filesystem
                        .admit(program, declaration, binding, layouts)?;
                if filesystem.as_ref().is_some_and(|call| call.descriptor_io()) {
                    let adapter = native_provider::NativeImport::admit(
                        program,
                        declaration,
                        binding,
                        provisions,
                        &context.native,
                        filesystem,
                        input.as_ref().cloned(),
                        output.clone(),
                    )?
                    .ok_or_else(|| {
                        TerminalRuntimeError::missing(
                            "runtime-filesystem",
                            "filesystem descriptor needs an explicit matching-host native sponsor",
                        )
                    })?;
                    instance.bind_import(*slot, adapter)?;
                    if synchronous {
                        installed.descriptors.push(*slot);
                    }
                    continue;
                }
                bind_admitted!(c_integer_word::CIntegerWordImport::admit(
                    program,
                    declaration,
                    binding,
                    application,
                ));
                bind_admitted!(allocation::AllocationImport::admit(
                    program,
                    declaration,
                    binding,
                    application,
                    std::sync::Arc::clone(allocations),
                    emulates_allocation,
                ));
                bind_admitted!(virtual_memory::VirtualMemoryImport::admit(
                    program,
                    declaration,
                    binding,
                    std::sync::Arc::clone(allocations),
                ));
                if let Some(adapter) = clock::ClockImport::admit(
                    program,
                    declaration,
                    binding,
                    layouts,
                    clock.as_ref().cloned(),
                )? {
                    let timer = adapter.is_timer_wait();
                    let synchronous_read = adapter.is_synchronous_read();
                    instance.bind_import(*slot, adapter)?;
                    if synchronous && timer {
                        installed.timers.push(*slot);
                    } else if synchronous && synchronous_read {
                        installed.synchronous.push(*slot);
                    }
                    continue;
                }
                bind_admitted!(descriptor_io::DescriptorIoImport::admit(
                    program,
                    declaration,
                    binding,
                    layouts,
                    input.as_ref().cloned(),
                    output.clone(),
                    &context.filesystem,
                ));
                bind_admitted!(affine_transform::AffineTransformImport::admit(
                    program,
                    declaration,
                    binding,
                    application,
                ));
                bind_admitted!(integer_division::IntegerDivisionImport::admit(
                    program,
                    declaration,
                    binding,
                    application,
                ));
                bind_admitted!(integer_parsing::IntegerParsingImport::admit(
                    program,
                    declaration,
                    binding,
                    layouts,
                ));
                bind_admitted!(c_string_length::CStringLengthImport::admit(
                    program,
                    declaration,
                    binding,
                    layouts,
                ));
                bind_admitted!(network_address::NetworkAddressImport::admit(
                    declaration,
                    binding,
                    application,
                    std::sync::Arc::clone(addresses),
                ));
                // The admitted _setmode adapter updates only its private mode table.
                bind_admitted!(descriptor_mode::DescriptorModeImport::admit(
                    declaration,
                    binding
                ));
                // These identity queries return directly without waiting or calling guest code.
                bind_admitted!(process::LinuxProcessIdentityImport::admit(
                    declaration,
                    binding
                ));
                bind_admitted!(process::HostedProcessIdentityImport::admit(
                    declaration,
                    binding
                ));
                bind_admitted!(macos_gui::MacosGuiImport::admit(
                    program,
                    context.native.services(),
                    declaration,
                    binding,
                    layouts,
                ));
                bind_admitted!(windows_gui::WindowsGuiImport::admit(
                    program,
                    context.native.services(),
                    declaration,
                    binding,
                    layouts,
                ));
                bind_admitted!(windows_network::WindowsNetworkImport::admit(
                    program,
                    context.native.services(),
                    declaration,
                    binding,
                    layouts,
                ));
                bind_admitted!(process::WindowsCommandLineImport::admit(
                    program,
                    declaration,
                    binding,
                    layouts,
                    context.guest_arguments.as_deref().unwrap_or_default(),
                ));
                bind_admitted!(wasm::WasmImportAdapter::admit(
                    program,
                    declaration,
                    binding,
                    std::rc::Rc::clone(&wasm_state),
                ));
                bind_admitted!(native_provider::NativeImport::admit(
                    program,
                    declaration,
                    binding,
                    provisions,
                    &context.native,
                    filesystem,
                    input.as_ref().cloned(),
                    output.clone(),
                ));
                let qualification = if context.filesystem.is_mapped() {
                    " under the granted directories"
                } else {
                    ""
                };
                return Err(TerminalRuntimeError::missing(
                    "runtime-host-import-bindings",
                    format!(
                        "no trusted host implementation matches boundary {:?} `{}` with mechanism {:?}{qualification}",
                        declaration.id,
                        program
                            .module()
                            .identities
                            .text(declaration.identity)
                            .unwrap_or("<missing identity>"),
                        binding.mechanism
                    ),
                ));
            }
            _ => {
                return Err(TerminalRuntimeError::missing(
                    "runtime-host-import-bindings",
                    format!(
                        "slot {slot:?} needs a runtime adapter for {:?}",
                        provision.realization
                    ),
                ));
            }
        };
        let declaration = instance
            .import(*slot)
            .ok_or(TerminalRuntimeError::InvalidProvision(
                "host provision names no demanded import declaration",
            ))?;
        let signature = TerminalImportSignature::from(declaration);
        let valid = signature.completion == BoundaryCompletion::NormalReturn
            && signature.result.is_unit()
            && match kind {
                OutputKind::Line => {
                    signature.scalar_parameters.is_empty()
                        && signature.structural_parameters.len() == 1
                }
                OutputKind::Byte => {
                    signature.structural_parameters.is_empty()
                        && matches!(signature.scalar_parameters.as_slice(),
                [ScalarType::Integer(integer)] if integer.sign() == IntegerSign::Signed && integer.bits() == Some(32))
                }
            };
        if !valid {
            return Err(TerminalRuntimeError::InvalidProvision(
                "buffered host operation differs from its admitted declaration",
            ));
        }
        instance.bind_import(
            *slot,
            buffered_output::BufferedOutput::new(declaration.id, signature, kind, output.clone()),
        )?;
        if output.writes_host_descriptor() {
            installed.descriptors.push(*slot);
        } else {
            installed.synchronous.push(*slot);
        }
    }
    Ok(installed)
}
