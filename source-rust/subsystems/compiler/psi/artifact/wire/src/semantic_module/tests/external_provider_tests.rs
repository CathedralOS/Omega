// Tests `ExternalProviderConformance` wire round-trips, fingerprint binding, coordinate validation, and retired binding-tag refusal.

use super::{entry_tests::identity_table, module_wire::encode_raw, numeric_intrinsic_tests};
use crate::{decode_module, encode_module, semantic_fingerprint};
use numerics::intrinsics::NumericIntrinsic;
use semantic_vocabulary::ExternalBindingIdentity;
use semantic_vocabulary::PackageKeyIdentity;
use terminal_psi::*;

fn module() -> TerminalModule {
    let mut module = numeric_intrinsic_tests::module(NumericIntrinsic::Negation(
        numeric_literals::FloatFormat::F32,
    ));
    module.identities = identity_table(8);
    module.interfaces.external_providers = vec![ExternalProviderConformance {
        sealed_intrinsic: None,
        requirement: NominalDeclarationIdentity::new(TerminalIdentityIndex(3)),
        requirement_identity: TerminalIdentityIndex(3),
        requirement_package: None,
        numeric_intrinsic: module.interfaces.boundary_machines[0].numeric_intrinsic,
        requirement_schema: Some(ExternalRequirementSchema {
            identity: TerminalIdentityIndex(3),
            method: TerminalIdentityIndex(4),
            owner: TerminalIdentityIndex(3),
        }),
        target: Some("macos_arm64".into()),
        realization: CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(TerminalIdentityIndex(4)),
            state: NominalDeclarationIdentity::new(TerminalIdentityIndex(5)),
            semantic_declaration: TerminalIdentityIndex(6),
            parameter_types: vec![TerminalIdentityIndex(7)],
            callable: TerminalIdentityIndex(8),
            result_type: TerminalIdentityIndex(7),
            contract: [17; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        },
        realization_package: PackageKeyIdentity::from_digest([1; 32]),
        provider: Some(ExternalProviderOwner {
            declaration: NominalDeclarationIdentity::new(TerminalIdentityIndex(6)),
            identity: TerminalIdentityIndex(6),
            package: PackageKeyIdentity::from_digest([2; 32]),
        }),
        binding: ExternalBindingIdentity::CompilerIntrinsic,
    }];
    module
}

#[test]
fn external_provider_satisfaction_round_trips_all_mechanisms_without_source() {
    for binding in [
        ExternalBindingIdentity::CompilerIntrinsic,
        ExternalBindingIdentity::Syscall { number: 14 },
    ] {
        let mut module = module();
        module.interfaces.external_providers[0].binding = binding;
        let bytes = encode_module(&module).unwrap();
        let decoded = decode_module(&bytes).unwrap();
        assert_eq!(decoded, module);
        assert_eq!(encode_module(&decoded).unwrap(), bytes);
        let mut missing = module.clone();
        missing.interfaces.external_providers.clear();
        assert_ne!(
            semantic_fingerprint(&module).unwrap(),
            semantic_fingerprint(&missing).unwrap()
        );
    }
}

#[test]
fn external_provider_satisfaction_survives_without_an_executable_boundary_call() {
    let mut module = module();
    module.interfaces.boundary_machines.clear();
    let bytes = encode_module(&module).unwrap();
    let decoded = decode_module(&bytes).unwrap();
    assert_eq!(
        decoded.interfaces.external_providers,
        module.interfaces.external_providers
    );
    assert!(decoded.interfaces.boundary_machines.is_empty());
    assert_eq!(encode_module(&decoded).unwrap(), bytes);
}

#[test]
fn external_provider_satisfaction_rejects_missing_coordinates_and_duplicate_edges() {
    for mutation in 0..5 {
        let mut module = module();
        let candidate = &mut module.interfaces.external_providers[0];
        match mutation {
            0 => candidate.realization.callable = TerminalIdentityIndex(99),
            1 => candidate
                .realization
                .parameter_types
                .push(TerminalIdentityIndex(99)),
            2 => candidate.provider.as_mut().unwrap().identity = TerminalIdentityIndex(99),
            3 => {
                let duplicate = candidate.clone();
                module.interfaces.external_providers.push(duplicate);
            }
            4 => candidate.target = Some("".into()),
            _ => unreachable!(),
        }
        let bytes = encode_raw(&module).unwrap();
        let error = decode_module(&bytes).unwrap_err().to_string();
        assert!(
            error.contains("external provider") || error.contains("numeric intrinsic"),
            "{error}"
        );
    }
}

#[test]
fn external_provider_satisfaction_binds_declaration_package_owner_and_mechanism() {
    let original = module();
    let fingerprint = semantic_fingerprint(&original).unwrap();
    for mutation in 0..5 {
        let mut changed = original.clone();
        let candidate = &mut changed.interfaces.external_providers[0];
        match mutation {
            0 => candidate.realization.contract = [18; 32],
            1 => candidate.realization_package = PackageKeyIdentity::from_digest([3; 32]),
            2 => {
                candidate.provider.as_mut().unwrap().package =
                    PackageKeyIdentity::from_digest([4; 32])
            }
            3 => candidate.provider = None,
            4 => candidate.binding = ExternalBindingIdentity::Syscall { number: 14 },
            _ => unreachable!(),
        }
        assert_ne!(semantic_fingerprint(&changed).unwrap(), fingerprint);
    }
}

#[test]
fn retired_external_provider_binding_tags_are_refused() {
    let intrinsic_module = module();
    use crate::columns::{DECLARATIONS, replace_table, unpack};
    let intrinsic = encode_module(&intrinsic_module).unwrap();
    let intrinsic_bytes = unpack(&intrinsic, DECLARATIONS);

    let mut syscall_module = module();
    syscall_module.interfaces.external_providers[0].binding =
        ExternalBindingIdentity::Syscall { number: 14 };
    let syscall = encode_module(&syscall_module).unwrap();
    let syscall_bytes = unpack(&syscall, DECLARATIONS);

    let tag_offset = intrinsic_bytes
        .iter()
        .zip(syscall_bytes.iter())
        .position(|(left, right)| left != right)
        .expect("external binding tag offset must differ between intrinsic and syscall");
    assert_eq!(intrinsic_bytes[tag_offset], 3);
    assert_eq!(syscall_bytes[tag_offset], 2);

    for retired_tag in [0u8, 1u8, 4u8, 5u8, 6u8, 7u8] {
        for base in [&intrinsic, &syscall] {
            let mutated = replace_table(base, DECLARATIONS, |rows| rows[tag_offset] = retired_tag);
            assert_eq!(
                decode_module(&mutated).unwrap_err(),
                crate::CodecError::InvalidTag("external provider binding", retired_tag)
            );
        }
    }
}
