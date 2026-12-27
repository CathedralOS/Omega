// Check the service reach independently of the import locator. Several WASI
// functions are shared by different services, notably file and console I/O.
use language_core::core_vocabulary::{CoreVocabulary, FilesystemService};
use target::TargetProfile;
use terminal_psi::{BoundaryMachineDeclaration, TerminalModule};

use super::super::host_services;
use super::{
    TerminalRuntimeError, WasmHostState, WasmImportKind, wasi_p1::WasiP1Op as Preview1,
    wasi_p2::WasiP2Op as Preview2,
};

// Preview 1 multiplexes console and filesystem calls on one import.
// Preserve the admitted service through dispatch, including the stream ID.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum DescriptorAccess {
    Independent,
    Console(u32),
    File,
}

impl DescriptorAccess {
    pub(super) fn check(
        &self,
        arguments: &[terminal_interpreter::TerminalScalarValue],
    ) -> Result<(), terminal_interpreter::TerminalEffectRejection> {
        if *self == Self::Independent {
            return Ok(());
        }
        let descriptor = super::scalar_u32(arguments, 0)?;
        match self {
            Self::Console(expected) if descriptor == *expected => Ok(()),
            Self::File if descriptor >= 3 => Ok(()),
            Self::Independent | Self::Console(_) | Self::File => {
                Err(terminal_interpreter::TerminalEffectRejection::new(
                    "WASI descriptor outside admitted service",
                ))
            }
        }
    }
}

// The bundled adapters keep Clock (waits) distinct from TimeHost (reads
// and waits). Each raw import and its portable service must resolve to
// canonical declarations from the same package.
fn clock_service(
    module: &TerminalModule,
    id: semantic_vocabulary::ServiceId,
) -> Option<(semantic_vocabulary::PackageKeyIdentity, &str)> {
    let service = module.service(id)?;
    let mut canonical = module
        .interfaces
        .service_schemas
        .iter()
        .filter(|schema| schema.application == service.identity)
        .filter_map(|schema| {
            let package = terminal_semantics::closed_conformances::declaration_package(
                module,
                schema.declaration,
            )
            .ok()??;
            Some((schema, package))
        });
    let (Some((schema, package)), None) = (canonical.next(), canonical.next()) else {
        return None;
    };
    let surface = &module
        .service_schema(schema.declaration, service.identity)
        .ok()?
        .surface;
    let name = surface.identity_text(surface.trait_name);
    (surface.trait_package_identity == Some(package)).then_some((package, name))
}

fn admits_clock_reach(
    module: &TerminalModule,
    declaration: &BoundaryMachineDeclaration,
    target: TargetProfile,
    wait: bool,
) -> bool {
    let mut reach = declaration.reach_beyond_owning_supply();
    let Some(service) = reach.next() else {
        // Direct imports have no additional service beyond their owner.
        return true;
    };
    if reach.any(|other| other != service)
        || !module
            .service(service)
            .is_some_and(|row| row.parents.is_empty())
    {
        return false;
    }
    let Some((package, adapter)) = declaration
        .owning_service
        .and_then(|id| clock_service(module, id))
    else {
        return false;
    };
    let Some((owner, name)) = clock_service(module, service) else {
        return false;
    };
    if package != owner || !(name == "TimeHost" || (wait && name == "Clock")) {
        return false;
    }
    let adapter_name = if target == TargetProfile::Wasm32Wasi {
        "Wasm32WasiClockIo"
    } else if target == TargetProfile::Wasm64Wasi {
        "Wasm64WasiClockIo"
    } else if target == TargetProfile::Wasm32WasiP2 {
        "Wasm32WasiP2ClockIo"
    } else {
        return false;
    };
    adapter
        == format!(
            "package:{}::time/platforms/wasm/{}/clock_io.omg::{adapter_name}",
            wire::digest_encoder::hex(&package.digest()),
            target.target_name(),
        )
}

impl WasmImportKind {
    pub(super) fn admit_services(
        &self,
        module: &TerminalModule,
        declaration: &BoundaryMachineDeclaration,
        target: TargetProfile,
        state: &WasmHostState<'_>,
    ) -> Result<DescriptorAccess, TerminalRuntimeError> {
        use CoreVocabulary::{
            ProcessArgumentsService, StandardErrorService, StandardInputService,
            StandardOutputService,
        };
        use FilesystemService::{
            ContentRead, ContentWrite, DirectoryEnumeration, MetadataMutation, MetadataQuery,
            NamespaceMutation,
        };
        use WasmImportKind::{WasiP1, WasiP2};
        let invalid = TerminalRuntimeError::InvalidProvision(
            "WASI import lacks the required target, service or host supply",
        );
        if !matches!(
            (self, target),
            (
                WasiP1(_),
                TargetProfile::Wasm32Wasi | TargetProfile::Wasm64Wasi
            ) | (WasiP2(_), TargetProfile::Wasm32WasiP2)
        ) || !declaration.published_synchronous_entries.is_empty()
        {
            return Err(invalid);
        }
        let admits = |role| host_services::admit_services(module, declaration, Some(role)).is_ok();
        let filesystem = |required: &[FilesystemService]| {
            state.fds.first().is_some_and(Option::is_some)
                && declaration.reach_beyond_owning_supply().all(|service| {
                    module
                        .core_filesystem_service(service)
                        .is_ok_and(|role| required.contains(&role))
                })
                && required.iter().all(|role| {
                    declaration
                        .reach_beyond_owning_supply()
                        .any(|service| module.core_filesystem_service(service) == Ok(*role))
                })
        };
        let empty = || host_services::admit_services(module, declaration, None).is_ok();
        let output = || {
            if admits(StandardOutputService) {
                Some(DescriptorAccess::Console(1))
            } else if admits(StandardErrorService) {
                Some(DescriptorAccess::Console(2))
            } else {
                None
            }
        };
        let input = || state.input.is_some() && admits(StandardInputService);
        let allowed = match self {
            WasiP1(Preview1::ArgsSizesGet | Preview1::ArgsGet)
            | WasiP2(Preview2::CliGetArguments) => admits(ProcessArgumentsService),
            WasiP1(Preview1::FdWrite) => {
                return output()
                    .or_else(|| filesystem(&[ContentWrite]).then_some(DescriptorAccess::File))
                    .ok_or(invalid);
            }
            WasiP1(Preview1::FdRead) => {
                return input()
                    .then_some(DescriptorAccess::Console(0))
                    .or_else(|| filesystem(&[ContentRead]).then_some(DescriptorAccess::File))
                    .ok_or(invalid);
            }
            WasiP2(Preview2::CliGetStdout) => admits(StandardOutputService),
            WasiP2(Preview2::CliGetStderr) => admits(StandardErrorService),
            WasiP2(
                Preview2::CliGetStdin | Preview2::StreamBlockingRead | Preview2::StreamDropInput,
            ) => input(),
            WasiP2(Preview2::StreamBlockingWriteAndFlush | Preview2::StreamDropOutput) => {
                return output().ok_or(invalid);
            }
            WasiP2(Preview2::ErrorDrop) => input() || output().is_some(),
            WasiP2(Preview2::CabiReadU32 | Preview2::CabiCopyBytes) => {
                empty() || admits(ProcessArgumentsService) || input()
            }
            WasiP1(Preview1::ClockTimeGet) | WasiP2(Preview2::MonotonicNow | Preview2::WallNow) => {
                state.clock.is_some() && admits_clock_reach(module, declaration, target, false)
            }
            WasiP1(Preview1::PollOneoff)
            | WasiP2(
                Preview2::MonotonicSubscribeDuration
                | Preview2::PollableBlock
                | Preview2::PollableDrop,
            ) => state.clock.is_some() && admits_clock_reach(module, declaration, target, true),
            WasiP1(Preview1::FdClose | Preview1::FdSync | Preview1::FdDatasync)
            | WasiP2(
                Preview2::FsGetDirectories
                | Preview2::FsDropDescriptor
                | Preview2::FsDropDirStream
                | Preview2::FsSync
                | Preview2::FsSyncData,
            ) => filesystem(&[]),
            WasiP1(Preview1::FdPread) | WasiP2(Preview2::FsRead) => filesystem(&[ContentRead]),
            WasiP1(Preview1::FdPwrite) | WasiP2(Preview2::FsWrite) => filesystem(&[ContentWrite]),
            WasiP1(
                Preview1::FdFilestatGet | Preview1::PathFilestatGet | Preview1::PathReadlink,
            )
            | WasiP2(Preview2::FsStatAt | Preview2::FsReadlinkAt) => filesystem(&[MetadataQuery]),
            WasiP2(Preview2::FsStat) => filesystem(&[MetadataQuery]) || filesystem(&[ContentWrite]),
            WasiP1(Preview1::FdFilestatSetSize) | WasiP2(Preview2::FsSetSize) => {
                filesystem(&[ContentWrite, MetadataMutation])
            }
            WasiP1(Preview1::FdFilestatSetTimes) | WasiP2(Preview2::FsSetTimes) => {
                filesystem(&[MetadataMutation])
            }
            WasiP1(Preview1::FdReaddir)
            | WasiP2(Preview2::FsReadDirectory | Preview2::FsReadDirectoryEntry) => {
                filesystem(&[DirectoryEnumeration])
            }
            WasiP1(Preview1::PathOpen) | WasiP2(Preview2::FsOpenAt) => {
                filesystem(&[
                    ContentRead,
                    ContentWrite,
                    MetadataMutation,
                    NamespaceMutation,
                ]) || (matches!(self, WasiP2(_)) && filesystem(&[MetadataQuery]))
            }
            WasiP1(Preview1::PathCreateDirectory) => {
                filesystem(&[MetadataMutation, NamespaceMutation])
            }
            WasiP1(
                Preview1::PathUnlinkFile
                | Preview1::PathRemoveDirectory
                | Preview1::PathRename
                | Preview1::PathSymlink
                | Preview1::PathLink,
            )
            | WasiP2(
                Preview2::FsCreateDirectoryAt
                | Preview2::FsUnlinkFileAt
                | Preview2::FsRemoveDirectoryAt
                | Preview2::FsRenameAt
                | Preview2::FsSymlinkAt
                | Preview2::FsLinkAt,
            ) => filesystem(&[NamespaceMutation]),
        };
        allowed
            .then_some(DescriptorAccess::Independent)
            .ok_or(invalid)
    }
}

#[cfg(test)]
mod tests {
    use super::DescriptorAccess;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    use terminal_interpreter::TerminalScalarValue;

    #[test]
    fn shared_wasi_imports_preserve_the_admitted_descriptor() {
        let descriptor = |value| {
            [TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                value: IntegerValue::Unsigned(value),
            }]
        };
        let stdout = DescriptorAccess::Console(1);
        assert!(stdout.check(&descriptor(1)).is_ok());
        assert!(stdout.check(&descriptor(2)).is_err());
        assert!(stdout.check(&descriptor(3)).is_err());
        assert!(DescriptorAccess::File.check(&descriptor(0)).is_err());
        assert!(DescriptorAccess::File.check(&descriptor(1)).is_err());
        assert!(DescriptorAccess::File.check(&descriptor(3)).is_ok());
    }
}
