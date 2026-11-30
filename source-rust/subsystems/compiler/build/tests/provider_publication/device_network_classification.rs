//! End-to-end physical network classification for device-backed outbound flows
//! versus in-memory recordings using the selected provider and its actual backing.

use provider_admission::{
    CheckedPhysicalTerminalMechanismIdentity, TerminalAuthorityPolicy, TerminalAuthorityPolicyRow,
    terminal_authority_policy_with_rows,
};
use semantic_vocabulary::{TerminalAuthorityClass, TerminalAuthorityDisposition};
use target::TargetProfile;

const PROTOCOL_STACK_MAIN: &str = r#"use {omega}/language/core/assembly.omg as assembly;
use {omega}/language/core/network_authority.omg as net;

public boundary trait PacketLink {
    machine send_frame(byte: u8) reaches |net|::NetworkSend + |assembly|::PortIo crashes none;
}

public RecordedLink satisfies PacketLink {
    machine send_frame(byte: u8) reaches |net|::NetworkSend + |assembly|::PortIo crashes none {
        let recorded: u8 = byte;
    }
}

public DeviceNicLink satisfies PacketLink {
    machine send_frame(byte: u8) reaches |net|::NetworkSend + |assembly|::PortIo crashes none {
        asm {
            out 0x0300u16, byte;
        }
    }
}

public DeviceDoorbellLink satisfies PacketLink {
    machine send_frame(byte: u8) reaches |net|::NetworkSend + |assembly|::PortIo crashes none {
        asm clobbers r10, r11, r15, rax, rdx {
            out 0x0300u16, 0x01u8
        }
    }
}

machine main() reaches |net|::NetworkSend + |assembly|::PortIo crashes none {
    PacketLink::send_frame(0x41u8);
}
"#;

fn build_with_provider(provider: &str, exclusion: Option<&str>) -> String {
    let exclude = exclusion.map_or_else(String::new, |class| {
        format!("    Build::exclude_physical_authority(b, PhysicalAuthorityClass::{class});\n")
    });
    format!(
        r#"use main.omg as app;
machine build(b: @mutable BuildPlan) {{
    b.product = BuildProduct::Application {{ name: "device_network_stack" }};
    Build::bind(b, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::PacketLink, |app|::{provider}>(b, linux_x86_64);
{exclude}}}
"#
    )
}

fn emit_with_policy(
    name: &str,
    provider: &str,
    exclusion: Option<&str>,
    policy: Option<TerminalAuthorityPolicy>,
) -> Result<(), String> {
    let target = TargetProfile::LinuxX64;
    let dir =
        platform_custody::temporary_directory::TemporaryDirectory::create(name, false).unwrap();
    let build_path = dir.path().join("build.omg");
    std::fs::write(&build_path, build_with_provider(provider, exclusion)).unwrap();
    std::fs::write(dir.path().join("main.omg"), PROTOCOL_STACK_MAIN).unwrap();
    let (returned, inputs) = super::run_project_build(&build_path, &[target]);
    let product = returned.open_product(Some(&inputs)).unwrap();
    let stage = product.product_stage(&[target]).unwrap();
    let mut timings = source_compiler::CompileTimings::default();
    let checked = stage
        .check_targets(&[target], None, &mut timings)
        .unwrap_or_else(|errors| panic!("checking `{name}` failed: {errors:?}"));
    let mut native = checked.into_native_program(target).unwrap();
    if let Some(policy) = policy {
        native = native.with_terminal_authority_policy(policy);
    }
    native
        .emit(&[], &Default::default())
        .map(|_| ())
        .map_err(|error| format!("{error:?}"))
}

fn device_tx_policy(port: u16, classes: &[TerminalAuthorityClass]) -> TerminalAuthorityPolicy {
    terminal_authority_policy_with_rows(vec![TerminalAuthorityPolicyRow::new(
        CheckedPhysicalTerminalMechanismIdentity::port_write(TargetProfile::LinuxX64, port).into(),
        TerminalAuthorityDisposition::from_classes(classes.iter().copied()),
    )])
    .unwrap()
}

#[test]
fn device_backed_outbound_flow_distinguishes_off_machine_transmit_from_host_stack_and_recording() {
    use TerminalAuthorityClass::{OffMachineNetworkTransmit, PortIo};

    // 1. In-memory recording exercises neither network class nor PortIo, even
    //    without any receiving policy row for the dormant device providers.
    for class in ["HostNetworkStack", "OffMachineNetworkTransmit", "PortIo"] {
        emit_with_policy("recording-ok", "RecordedLink", Some(class), None)
            .unwrap_or_else(|error| panic!("recording should satisfy {class} exclusion: {error}"));
    }

    // 2. Both dynamic-byte (`out 0x0300u16, byte`) and immediate (`out 0x0300u16, 0x01u8`)
    //    device-backed outbound providers follow the receiving policy for port 0x0300:
    //    - HostNetworkStack exclusion PASSES (no host socket stack used).
    //    - OffMachineNetworkTransmit exclusion REFUSES.
    //    - PortIo exclusion REFUSES (device access still requires PortIo).
    //    - Missing or wrong-port classification REFUSES even HostNetworkStack exclusion.
    let nic_policy = || device_tx_policy(0x0300, &[PortIo, OffMachineNetworkTransmit]);
    let wrong_port_policy = || device_tx_policy(0x0301, &[PortIo, OffMachineNetworkTransmit]);
    let serial_only_policy = || device_tx_policy(0x0300, &[PortIo]);

    for provider in ["DeviceNicLink", "DeviceDoorbellLink"] {
        emit_with_policy(
            "device-tx-no-host-stack",
            provider,
            Some("HostNetworkStack"),
            Some(nic_policy()),
        )
        .unwrap_or_else(|error| {
            panic!("{provider} should satisfy HostNetworkStack exclusion: {error}")
        });

        let err = emit_with_policy(
            "device-tx-refuses-off-machine",
            provider,
            Some("OffMachineNetworkTransmit"),
            Some(nic_policy()),
        )
        .unwrap_err();
        assert!(
            err.contains("exercises excluded physical authority class OffMachineNetworkTransmit"),
            "{provider}: {err}"
        );

        let err = emit_with_policy(
            "device-tx-refuses-port-io",
            provider,
            Some("PortIo"),
            Some(nic_policy()),
        )
        .unwrap_err();
        assert!(
            err.contains("exercises excluded physical authority class PortIo"),
            "{provider}: {err}"
        );

        // Unclassified port or classification for a different port fails closed.
        for (label, policy) in [
            ("unclassified", None),
            ("wrong-port", Some(wrong_port_policy())),
        ] {
            let err =
                emit_with_policy(label, provider, Some("HostNetworkStack"), policy).unwrap_err();
            assert!(
                err.contains("has no physical authority classification"),
                "{provider}/{label}: {err}"
            );
        }

        // Ordinary artifact emission without exclusions requires no receiving policy.
        emit_with_policy("device-tx-ordinary-build", provider, None, None).unwrap_or_else(
            |error| panic!("{provider} ordinary emission should not require a policy: {error}"),
        );

        // If the receiving policy classifies that port as a non-network device (PortIo only),
        // OffMachineNetworkTransmit exclusion passes while PortIo still refuses.
        emit_with_policy(
            "device-serial-passes-off-machine",
            provider,
            Some("OffMachineNetworkTransmit"),
            Some(serial_only_policy()),
        )
        .unwrap_or_else(|error| {
            panic!("{provider} with PortIo-only backing should satisfy OffMachineNetworkTransmit: {error}")
        });
    }
}
