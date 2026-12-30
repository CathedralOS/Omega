// Hosted native tests exercising `NetworkService` name resolution, UDP/TCP
// loopback, refused connections, authority ceilings, and `Run`-backed receive
// buffers over POSIX socket syscalls.
#![cfg(any(target_os = "linux", target_os = "windows", target_os = "macos"))]

#[path = "../../support/project.rs"]
mod project;

#[cfg(target_os = "linux")]
use std::process::Command;

const NET_BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/network_authority.omg as net_auth;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {omega}/language/core/process/process_exit.omg as proc_exit;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "linux_net_test" };
    let allowed: [BoundaryServiceReference; 8] = [
        Build::service::<|proc_auth|::StandardOutput>(builder),
        Build::service::<|proc_exit|::ProcessExit>(builder),
        Build::service::<|net_auth|::Network>(builder),
        Build::service::<|net_auth|::NetworkResolveName>(builder),
        Build::service::<|net_auth|::NetworkServe>(builder),
        Build::service::<|net_auth|::NetworkInitiateContact>(builder),
        Build::service::<|net_auth|::NetworkSend>(builder),
        Build::service::<|net_auth|::NetworkReceive>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;

#[cfg(target_os = "linux")]
const NET_MAIN: &str = r#"use {omega}/language/core/authority/network_authority.omg as net_auth;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {system}/console/console.omg as console;
use {system}/network/network.omg as net;

machine test_resolve() -> bool8
blocks?
reaches |net_auth|::NetworkResolveName {
    let r1: |net|::ResolveOutcome = blocks? |net|::NetworkService::resolve_name("127.0.0.1", 4444, |net|::AddressFamily::Ipv4);
    let ok1: bool8 = match r1 {
        |net|::ResolveOutcome::Ok { address } -> address.port == 4444 && address.octets[0] == 127 && address.octets[3] == 1,
        _ -> false
    };
    let r2: |net|::ResolveOutcome = blocks? |net|::NetworkService::resolve_name("localhost", 8080, |net|::AddressFamily::Ipv4);
    let ok2: bool8 = match r2 {
        |net|::ResolveOutcome::Ok { address } -> address.port == 8080 && address.octets[0] == 127 && address.octets[3] == 1,
        _ -> false
    };
    let r3: |net|::ResolveOutcome = blocks? |net|::NetworkService::resolve_name("bad host!", 80, |net|::AddressFamily::Ipv4);
    let ok3: bool8 = match r3 {
        |net|::ResolveOutcome::Error { kind } -> kind in |net|::NetworkErrorKind::InvalidInput,
        _ -> false
    };
    ok1 && ok2 && ok3
}

machine test_udp_loopback() -> bool8
blocks?
reaches |net_auth|::NetworkInitiateContact + |net_auth|::NetworkSend + |net_auth|::NetworkReceive {
    let lo: |net|::EndpointAddress = |net|::ipv4_endpoint(127, 0, 0, 1, 0);
    let srv_res: |net|::DatagramSocketOutcome = blocks? |net|::NetworkService::bind_datagram(lo);
    transition srv_res {
        |net|::DatagramSocketOutcome::Ok { socket } -> blocks? with_srv(socket),
        |net|::DatagramSocketOutcome::Error { .. } -> false
    }

    machine with_srv(srv: |net|::DatagramSocket) -> bool8
    blocks?
    reaches |net_auth|::NetworkInitiateContact + |net_auth|::NetworkSend + |net_auth|::NetworkReceive {
        let srv_ep: |net|::EndpointAddress = srv.local;
        let cli_res: |net|::DatagramSocketOutcome = blocks? |net|::NetworkService::bind_datagram(|net|::ipv4_endpoint(127, 0, 0, 1, 0));
        let outcome: bool8 = match cli_res {
            |net|::DatagramSocketOutcome::Ok { socket } -> blocks? exchange(srv, socket, srv_ep),
            |net|::DatagramSocketOutcome::Error { .. } -> {
                _ = blocks? |net|::NetworkService::close_datagram(srv);
                false
            }
        };
        outcome
    }

    machine exchange(srv: |net|::DatagramSocket, cli: |net|::DatagramSocket, srv_ep: |net|::EndpointAddress) -> bool8
    blocks?
    reaches |net_auth|::NetworkInitiateContact + |net_auth|::NetworkSend + |net_auth|::NetworkReceive {
        let sres: |net|::TransferOutcome = blocks? |net|::NetworkService::send_datagram_to(@cli, srv_ep, "ping");
        mutable buf: [u8; 16];
        let rres: |net|::DatagramReceiveOutcome = blocks? |net|::NetworkService::receive_datagram(@srv, @mutable buf[..], 16);
        let ok_send: bool8 = match sres {
            |net|::TransferOutcome::Ok { count } -> count == 4,
            _ -> false
        };
        let ok_recv: bool8 = match rres {
            |net|::DatagramReceiveOutcome::Ok { count, peer } ->
                count == 4 && buf[0] == 112 && buf[1] == 105 && buf[2] == 110 && buf[3] == 103 && peer.port == cli.local.port,
            _ -> false
        };
        let c1: |net|::NetworkUnitOutcome = blocks? |net|::NetworkService::close_datagram(cli);
        let c2: |net|::NetworkUnitOutcome = blocks? |net|::NetworkService::close_datagram(srv);
        let ok_c: bool8 = (c1 in |net|::NetworkUnitOutcome::Ok) && (c2 in |net|::NetworkUnitOutcome::Ok);
        srv_ep.port > 0 && ok_send && ok_recv && ok_c
    }
}

machine test_tcp_loopback() -> bool8
blocks?
reaches |net_auth|::NetworkServe + |net_auth|::NetworkInitiateContact + |net_auth|::NetworkSend + |net_auth|::NetworkReceive {
    let lo: |net|::EndpointAddress = |net|::ipv4_endpoint(127, 0, 0, 1, 0);
    let lres: |net|::ListenerOutcome = blocks? |net|::NetworkService::bind_listener(lo, 4);
    transition lres {
        |net|::ListenerOutcome::Ok { listener } -> blocks? with_listener(listener),
        |net|::ListenerOutcome::Error { .. } -> false
    }

    machine with_listener(lis: |net|::ListenerSocket) -> bool8
    blocks?
    reaches |net_auth|::NetworkServe + |net_auth|::NetworkInitiateContact + |net_auth|::NetworkSend + |net_auth|::NetworkReceive {
        let ep: |net|::EndpointAddress = lis.local;
        let cres: |net|::FlowOutcome = blocks? |net|::NetworkService::connect_flow(ep);
        let outcome: bool8 = match cres {
            |net|::FlowOutcome::Ok { flow } -> blocks? accept_and_echo(lis, flow),
            |net|::FlowOutcome::Error { .. } -> {
                _ = blocks? |net|::NetworkService::close_listener(lis);
                false
            }
        };
        outcome
    }

    machine accept_and_echo(lis: |net|::ListenerSocket, cli: |net|::ConnectedFlow) -> bool8
    blocks?
    reaches |net_auth|::NetworkServe + |net_auth|::NetworkSend + |net_auth|::NetworkReceive {
        let ares: |net|::FlowOutcome = blocks? |net|::NetworkService::accept_flow(@lis);
        let outcome: bool8 = match ares {
            |net|::FlowOutcome::Ok { flow } -> blocks? run_echo(lis, cli, flow),
            |net|::FlowOutcome::Error { .. } -> {
                _ = blocks? |net|::NetworkService::close_flow(cli);
                _ = blocks? |net|::NetworkService::close_listener(lis);
                false
            }
        };
        outcome
    }

    machine run_echo(lis: |net|::ListenerSocket, cli: |net|::ConnectedFlow, srv: |net|::ConnectedFlow) -> bool8
    blocks?
    reaches |net_auth|::NetworkSend + |net_auth|::NetworkReceive {
        let s1: |net|::TransferOutcome = blocks? |net|::NetworkService::send_flow(@cli, "hello-qmp");
        mutable b1: [u8; 32];
        let r1: |net|::TransferOutcome = blocks? |net|::NetworkService::receive_flow(@srv, @mutable b1[..], 32);
        let s2: |net|::TransferOutcome = blocks? |net|::NetworkService::send_flow(@srv, "ok");
        mutable b2: [u8; 8];
        let r2: |net|::TransferOutcome = blocks? |net|::NetworkService::receive_flow(@cli, @mutable b2[..], 8);
        let ok_s1: bool8 = match s1 { |net|::TransferOutcome::Ok { count } -> count == 9, _ -> false };
        let ok_r1: bool8 = match r1 { |net|::TransferOutcome::Ok { count } -> count == 9 && b1[0] == 104 && b1[8] == 112, _ -> false };
        let ok_s2: bool8 = match s2 { |net|::TransferOutcome::Ok { count } -> count == 2, _ -> false };
        let ok_r2: bool8 = match r2 { |net|::TransferOutcome::Ok { count } -> count == 2 && b2[0] == 111 && b2[1] == 107, _ -> false };
        let c1: |net|::NetworkUnitOutcome = blocks? |net|::NetworkService::close_flow(cli);
        let c2: |net|::NetworkUnitOutcome = blocks? |net|::NetworkService::close_flow(srv);
        let c3: |net|::NetworkUnitOutcome = blocks? |net|::NetworkService::close_listener(lis);
        let ok_c: bool8 = (c1 in |net|::NetworkUnitOutcome::Ok)
            && (c2 in |net|::NetworkUnitOutcome::Ok)
            && (c3 in |net|::NetworkUnitOutcome::Ok);
        ok_s1 && ok_r1 && ok_s2 && ok_r2 && ok_c
    }
}

machine test_negative_refused() -> bool8
blocks?
reaches |net_auth|::NetworkServe + |net_auth|::NetworkInitiateContact {
    let lres: |net|::ListenerOutcome = blocks? |net|::NetworkService::bind_listener(|net|::ipv4_endpoint(127, 0, 0, 1, 0), 1);
    transition lres {
        |net|::ListenerOutcome::Ok { listener } -> blocks? probe_closed(listener),
        |net|::ListenerOutcome::Error { .. } -> false
    }

    machine probe_closed(lis: |net|::ListenerSocket) -> bool8
    blocks?
    reaches |net_auth|::NetworkInitiateContact {
        let ep: |net|::EndpointAddress = lis.local;
        _ = blocks? |net|::NetworkService::close_listener(lis);
        let cres: |net|::FlowOutcome = blocks? |net|::NetworkService::connect_flow(ep);
        let outcome: bool8 = match cres {
            |net|::FlowOutcome::Error { kind } -> kind in |net|::NetworkErrorKind::Refused,
            |net|::FlowOutcome::Ok { flow } -> {
                _ = blocks? |net|::NetworkService::close_flow(flow);
                false
            }
        };
        outcome
    }
}

public machine main()
blocks?
reaches |proc_auth|::StandardOutput
    + |proc_exit|::ProcessExit
    + |net_auth|::NetworkResolveName
    + |net_auth|::NetworkServe
    + |net_auth|::NetworkInitiateContact
    + |net_auth|::NetworkSend
    + |net_auth|::NetworkReceive {
    let ok_res: bool8 = blocks? test_resolve();
    let ok_udp: bool8 = blocks? test_udp_loopback();
    let ok_tcp: bool8 = blocks? test_tcp_loopback();
    let ok_neg: bool8 = blocks? test_negative_refused();
    match ok_res && ok_udp && ok_tcp && ok_neg {
        true -> {
            |console|::Console::write_line("linux-net ok");
            |proc_exit|::ProcessExit::exit_process(0);
        },
        false -> {
            |console|::Console::write_line("linux-net FAIL");
            |proc_exit|::ProcessExit::exit_process(1);
        }
    };
}
"#;

#[cfg(target_os = "linux")]
#[test]
fn linux_native_network_loopback_tcp_udp_and_refused() {
    let directory = project::stage(
        "linux-native-network",
        &[("build.omg", NET_BUILD), ("main.omg", NET_MAIN)],
    );
    let directory = directory.path();
    let built = project::omega(directory, &["build", "--build-dir", "out", "build.omg"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let ran = Command::new(directory.join("out/linux_net_test"))
        .current_dir(directory)
        .output()
        .unwrap();
    assert!(
        ran.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ran.stdout),
        String::from_utf8_lossy(&ran.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "linux-net ok");

    for target in [
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let output_directory = format!("out-{target}");
        let cross = project::omega(
            directory,
            &[
                "build",
                "--target",
                target,
                "--build-dir",
                &output_directory,
                "build.omg",
            ],
        );
        assert!(
            cross.status.success(),
            "{target} build failed: {}",
            String::from_utf8_lossy(&cross.stderr)
        );
    }
}

#[cfg(target_os = "linux")]
#[test]
fn linux_native_network_requires_authority_ceiling() {
    let directory = project::stage(
        "linux-native-network-reach",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg as proc_exit;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "linux_net_reach" };
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|proc_exit|::ProcessExit>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/authority/network_authority.omg as net_auth;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {system}/network/network.omg as net;

public machine main()
blocks?
reaches |proc_exit|::ProcessExit + |net_auth|::NetworkInitiateContact {
    let res: |net|::FlowOutcome = blocks? |net|::NetworkService::connect_flow(|net|::ipv4_endpoint(127, 0, 0, 1, 9));
    match res {
        |net|::FlowOutcome::Ok { flow } -> { _ = blocks? |net|::NetworkService::close_flow(flow); },
        |net|::FlowOutcome::Error { .. } -> {}
    };
    |proc_exit|::ProcessExit::exit_process(0);
}
"#,
            ),
        ],
    );
    let output = project::omega(
        directory.path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
    let reason = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "network call should fail when NetworkInitiateContact is absent from system ceiling"
    );
    assert!(
        reason.contains("dependency `system` exceeds its reach ceiling")
            && reason.contains("Network"),
        "{reason}"
    );
}

#[cfg(target_os = "linux")]
#[test]
fn linux_native_network_receive_alongside_access_policy_run() {
    let directory = project::stage(
        "linux-native-network-run-live",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/network_authority.omg as net_auth;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "linux_net_run_live" };
    let allowed: [BoundaryServiceReference; 9] = [
        Build::service::<|proc_auth|::StandardOutput>(builder),
        Build::service::<|proc_exit|::ProcessExit>(builder),
        Build::service::<|vm|::OsPageMemory>(builder),
        Build::service::<|net_auth|::Network>(builder),
        Build::service::<|net_auth|::NetworkResolveName>(builder),
        Build::service::<|net_auth|::NetworkServe>(builder),
        Build::service::<|net_auth|::NetworkInitiateContact>(builder),
        Build::service::<|net_auth|::NetworkSend>(builder),
        Build::service::<|net_auth|::NetworkReceive>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/authority/network_authority.omg as net_auth;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {system}/network/network.omg as net;
use {system}/virtual_memory/pages.omg as pages;
use {system}/virtual_memory/virtual_memory.omg as vm;

public data Scratch {
    buf: [u8; 32];
}

public machine main()
blocks?
reaches |proc_exit|::ProcessExit
    + |vm|::OsPageMemory
    + |net_auth|::NetworkServe
    + |net_auth|::NetworkInitiateContact
    + |net_auth|::NetworkSend
    + |net_auth|::NetworkReceive
crashes? Trap
crashes? Abort {
    match |pages|::allocate_zeroed::<Scratch>(1u64) {
        |pages|::ZeroedAllocation::Ready { storage } -> blocks? with_storage(move storage),
        |pages|::ZeroedAllocation::Failed -> |proc_exit|::ProcessExit::exit_process(1)
    };

    machine with_storage(storage: |pages|::PageBuffer<Scratch>)
    blocks?
    reaches |proc_exit|::ProcessExit
        + |vm|::OsPageMemory
        + |net_auth|::NetworkServe
        + |net_auth|::NetworkInitiateContact
        + |net_auth|::NetworkSend
        + |net_auth|::NetworkReceive
    crashes? Trap
    crashes? Abort {
        mutable scratch_run: |pages|::PageBuffer<Scratch> = move storage;
        let ok: bool8 = blocks? run_loopback(@mutable scratch_run);
        |pages|::release_plain::<Scratch>(move scratch_run);
        transition ok {
            true -> |proc_exit|::ProcessExit::exit_process(0),
            false -> |proc_exit|::ProcessExit::exit_process(1)
        }
    }

    machine run_loopback(r: @mutable |pages|::PageBuffer<Scratch>) -> bool8
    blocks?
    reaches |net_auth|::NetworkServe
        + |net_auth|::NetworkInitiateContact
        + |net_auth|::NetworkSend
        + |net_auth|::NetworkReceive {
        let rw: @mutable [Scratch] = |pages|::as_mut_slice(r);
        transition rw.length == 1u64 {
            true -> blocks? invoke_loopback(rw),
            false -> false
        }
    }

    machine invoke_loopback(rw: @mutable [Scratch]) -> bool8
    requires rw.length == 1u64
    blocks?
    reaches |net_auth|::NetworkServe
        + |net_auth|::NetworkInitiateContact
        + |net_auth|::NetworkSend
        + |net_auth|::NetworkReceive {
        blocks? bind_and_echo(@mutable rw[0])
    }

    machine bind_and_echo(scratch: @mutable Scratch) -> bool8
    blocks?
    reaches |net_auth|::NetworkServe
        + |net_auth|::NetworkInitiateContact
        + |net_auth|::NetworkSend
        + |net_auth|::NetworkReceive {
        let lres: |net|::ListenerOutcome = blocks? |net|::NetworkService::bind_listener(|net|::ipv4_endpoint(127, 0, 0, 1, 0), 4);
        transition lres {
            |net|::ListenerOutcome::Ok { listener } -> blocks? connect_and_echo(listener, scratch),
            |net|::ListenerOutcome::Error { .. } -> false
        }
    }

    machine connect_and_echo(lis: |net|::ListenerSocket, scratch: @mutable Scratch) -> bool8
    blocks?
    reaches |net_auth|::NetworkServe
        + |net_auth|::NetworkInitiateContact
        + |net_auth|::NetworkSend
        + |net_auth|::NetworkReceive {
        let cres: |net|::FlowOutcome = blocks? |net|::NetworkService::connect_flow(lis.local);
        let outcome: bool8 = match cres {
            |net|::FlowOutcome::Ok { flow } -> blocks? accept_and_recv(lis, flow, scratch),
            |net|::FlowOutcome::Error { .. } -> {
                _ = blocks? |net|::NetworkService::close_listener(lis);
                false
            }
        };
        outcome
    }

    machine accept_and_recv(lis: |net|::ListenerSocket, cli: |net|::ConnectedFlow, scratch: @mutable Scratch) -> bool8
    blocks?
    reaches |net_auth|::NetworkServe + |net_auth|::NetworkSend + |net_auth|::NetworkReceive {
        let ares: |net|::FlowOutcome = blocks? |net|::NetworkService::accept_flow(@lis);
        let outcome: bool8 = match ares {
            |net|::FlowOutcome::Ok { flow } -> blocks? recv_into_run(lis, cli, flow, scratch),
            |net|::FlowOutcome::Error { .. } -> {
                _ = blocks? |net|::NetworkService::close_flow(cli);
                _ = blocks? |net|::NetworkService::close_listener(lis);
                false
            }
        };
        outcome
    }

    machine recv_into_run(
        lis: |net|::ListenerSocket,
        cli: |net|::ConnectedFlow,
        srv: |net|::ConnectedFlow,
        scratch: @mutable Scratch
    ) -> bool8
    blocks?
    reaches |net_auth|::NetworkSend + |net_auth|::NetworkReceive {
        let s: |net|::TransferOutcome = blocks? |net|::NetworkService::send_flow(@cli, "hi");
        let r: |net|::TransferOutcome = blocks? |net|::NetworkService::receive_flow(@srv, @mutable scratch.buf[..], 32);
        let ok_s: bool8 = match s { |net|::TransferOutcome::Ok { count } -> count == 2, _ -> false };
        let ok_r: bool8 = match r {
            |net|::TransferOutcome::Ok { count } -> count == 2 && scratch.buf[0] == 104 && scratch.buf[1] == 105,
            _ -> false
        };
        _ = blocks? |net|::NetworkService::close_flow(cli);
        _ = blocks? |net|::NetworkService::close_flow(srv);
        _ = blocks? |net|::NetworkService::close_listener(lis);
        ok_s && ok_r
    }
}
"#,
            ),
        ],
    );
    let directory = directory.path();
    let built = project::omega(directory, &["build", "--build-dir", "out", "build.omg"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let ran = Command::new(directory.join("out/linux_net_run_live"))
        .current_dir(directory)
        .output()
        .unwrap();
    assert!(
        ran.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ran.stdout),
        String::from_utf8_lossy(&ran.stderr)
    );
}

#[cfg(target_os = "linux")]
#[test]
fn connection_status_alone_joins_two_mutable_scalar_loans() {
    // Keep the selected machine set small. The full loopback client also
    // selects records that used to mask the out-of-table scalar lookup.
    // Zero is not an encoded socket, so the guard must skip getsockopt.
    let source = r#"use {system}/network/readiness.omg as poll;
use {system}/network/network.omg as net;
use {omega}/language/core/process/process_exit.omg as proc;

machine main() {
    let result: |net|::NetworkUnitOutcome = |poll|::PollHost::connection_status(0);
    let code: i32 = match result {
        |net|::NetworkUnitOutcome::Error { .. } -> 0,
        _ -> 1
    };
    |proc|::ProcessExit::exit_process(code)
}
"#;
    let directory = project::stage(
        "poll-connection-status",
        &[("build.omg", NET_BUILD), ("main.omg", source)],
    );
    let result = project::build_and_run(directory.path(), &["build.omg"]);
    assert!(result.status.success(), "{result:?}");
}

#[test]
fn socket_readiness_reports_only_the_ready_socket_and_clears_after_drain() {
    let build = include_str!("../../fixtures/network_readiness/run/loopback/build.omg");
    let main_source = include_str!("../../fixtures/network_readiness/run/loopback/main.omg");
    let directory = project::stage(
        "socket-readiness",
        &[("build.omg", build), ("main.omg", main_source)],
    );
    let result = project::build_and_run(directory.path(), &["build.omg"]);
    assert!(result.status.success(), "{result:?}");
}

#[test]
fn connected_datagrams_reject_invalid_sends_and_preserve_message_boundaries() {
    let peer = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
    peer.set_read_timeout(Some(std::time::Duration::from_secs(3)))
        .unwrap();
    let main_source = include_str!("../../fixtures/network/native/connected/main.omg")
        .replace("43210", &peer.local_addr().unwrap().port().to_string());
    let directory = project::stage(
        "connected-datagram",
        &[("build.omg", NET_BUILD), ("main.omg", &main_source)],
    );
    let result = project::build_and_run(directory.path(), &["build.omg"]);
    assert!(result.status.success(), "{result:?}");
    let mut received = vec![0; 65536];
    let count = peer.recv(&mut received).unwrap();
    assert_eq!(count, 16385);
    assert_eq!(received[0], 17);
    assert_eq!(received[16384], 91);
    assert!(received[1..16384].iter().all(|byte| *byte == 0));
    #[cfg(windows)]
    {
        // The same declaration must pass Winsock layout admission in Psi.
        // Without a live network grant the call still stops before guest I/O.
        let denied = project::omega(directory.path(), &["run", "build.omg"]);
        let diagnostic = String::from_utf8_lossy(&denied.stderr);
        assert!(!denied.status.success());
        assert!(
            diagnostic.contains("Psi synchronization admission refused"),
            "{diagnostic}"
        );
        peer.set_nonblocking(true).unwrap();
        assert_eq!(
            peer.recv(&mut received).unwrap_err().kind(),
            std::io::ErrorKind::WouldBlock
        );
    }
    #[cfg(target_os = "linux")]
    for target in ["windows_x86_64", "windows_arm64"] {
        let output = project::omega(
            directory.path(),
            &[
                "build",
                "--target",
                target,
                "--build-dir",
                target,
                "build.omg",
            ],
        );
        assert!(
            output.status.success(),
            "{target}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}
