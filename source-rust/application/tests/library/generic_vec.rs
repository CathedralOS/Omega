// We verify canonical `Vec<T>` across `core/vec.omg`, `system/vec/vec.omg`, and
// `allocation/vec/vec.omg` for linear elements, zero-sized types, contained
// loans, rejection recovery, and the scalar oracle.
#[path = "../support/project.rs"]
mod project;
#[path = "../support/mod.rs"]
mod support;

use std::process::{Command, Stdio};

const BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/memory/extent.omg as extent;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/process/external_binding.omg as binding;
use {omega}/language/core/process/process_exit.omg as process;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "generic_vec_test" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: "allocation" }));
    Build::accept_boundary::<|app|::RwMemorySupply>(builder);
    Build::accept_boundary::<|app|::RoMemorySupply>(builder);
    Build::accept_boundary::<|app|::TestRoots>(builder);
    Build::accept_boundary::<|app|::TestVacant>(builder);

    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, linux_x86_64);
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, linux_x86_64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::RwMemory>, |app|::RwMemorySupply>(builder, linux_x86_64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::RoMemory>, |app|::RoMemorySupply>(builder, linux_x86_64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::NativeAllocation::allocate>(builder, linux_x86_64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "calloc", version: "GLIBC_2.2.5" } });
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, linux_x86_64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "exit", version: "GLIBC_2.2.5" } });

    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, linux_arm64);
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, linux_arm64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::RwMemory>, |app|::RwMemorySupply>(builder, linux_arm64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::RoMemory>, |app|::RoMemorySupply>(builder, linux_arm64);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::NativeAllocation::allocate>(builder, linux_arm64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "calloc", version: "GLIBC_2.17" } });
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, linux_arm64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "exit", version: "GLIBC_2.17" } });

    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, macos_arm64);
    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, macos_x86_64);
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, macos_arm64);
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, macos_x86_64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::RwMemory>, |app|::RwMemorySupply>(builder, macos_arm64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::RwMemory>, |app|::RwMemorySupply>(builder, macos_x86_64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::RoMemory>, |app|::RoMemorySupply>(builder, macos_arm64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::RoMemory>, |app|::RoMemorySupply>(builder, macos_x86_64);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::NativeAllocation::allocate>(builder, macos_arm64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::MachODylibSymbol { install_name: "libSystem.B.dylib", symbol: "_calloc" } });
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, macos_arm64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::MachODylibSymbol { install_name: "libSystem.B.dylib", symbol: "_exit" } });

    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, windows_x86_64);
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, windows_x86_64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::RwMemory>, |app|::RwMemorySupply>(builder, windows_x86_64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::RoMemory>, |app|::RoMemorySupply>(builder, windows_x86_64);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::NativeAllocation::allocate>(builder, windows_x86_64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::PeByName { library: "msvcrt.dll", export: "calloc" } });
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, windows_x86_64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::PeByName { library: "kernel32.dll", export: "ExitProcess" } });

    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, windows_arm64);
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, windows_arm64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::RwMemory>, |app|::RwMemorySupply>(builder, windows_arm64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::RoMemory>, |app|::RoMemorySupply>(builder, windows_arm64);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::NativeAllocation::allocate>(builder, windows_arm64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::PeByName { library: "msvcrt.dll", export: "calloc" } });
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, windows_arm64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::PeByName { library: "kernel32.dll", export: "ExitProcess" } });
}
"#;

const PRELUDE: &str = r#"use {omega}/language/core/process/process_exit.omg as process;
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/memory/extent.omg as extent;
use {omega}/language/core/memory/content.omg as content;
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/collections/vec.omg as core_vec;
use {system}/vec/vec.omg as sys_vec;
use {allocation}/vec/vec.omg as vec;
use {allocation}/bump/bump.omg as bump;

data RwMemory {}
data RoMemory {}

RwMemorySupply satisfies |layout|::ResourceProfileSupply<RwMemory> {
    machine profile(storage: @|extent|::Extent in |extent|::Extent::Granted) -> |layout|::ResourceProfile
    reaches none
    {
        let services: [u64; 32];
        mutable regions: [|layout|::ResourceRegion; 32];
        match storage.length == 0 {
            true -> |layout|::ResourceProfile { regions: regions, region_count: 0 },
            false -> {
                regions[0] = |layout|::ResourceRegion {
                    range: |layout|::RelativeRange { offset: 0, length: storage.length },
                    peer: |layout|::PeerWritability::Exclusive,
                    stable: |layout|::StableCapability::ReadWrite,
                    external: |layout|::ExternalCapability::None,
                    atomic: |layout|::AtomicCapability::None,
                    reach: |layout|::BoundaryReach { services: services, service_count: 0 },
                };
                |layout|::ResourceProfile { regions: regions, region_count: 1 }
            },
        }
    }
}

RoMemorySupply satisfies |layout|::ResourceProfileSupply<RoMemory> {
    machine profile(storage: @|extent|::Extent in |extent|::Extent::Granted) -> |layout|::ResourceProfile
    reaches none
    {
        let services: [u64; 32];
        mutable regions: [|layout|::ResourceRegion; 32];
        match storage.length == 0 {
            true -> |layout|::ResourceProfile { regions: regions, region_count: 0 },
            false -> {
                regions[0] = |layout|::ResourceRegion {
                    range: |layout|::RelativeRange { offset: 0, length: storage.length },
                    peer: |layout|::PeerWritability::Exclusive,
                    stable: |layout|::StableCapability::Read,
                    external: |layout|::ExternalCapability::None,
                    atomic: |layout|::AtomicCapability::None,
                    reach: |layout|::BoundaryReach { services: services, service_count: 0 },
                };
                |layout|::ResourceProfile { regions: regions, region_count: 1 }
            },
        }
    }
}

boundary trait NativeAllocation {
    machine allocate(count: u64, width: u64) -> address reaches none;
}

TestRoots satisfies |extent|::ExtentRootProvider {
    machine grant(root: |extent|::Extent) -> |extent|::Extent
    reaches none
    ensures |extent|::no_wrap(result.base, result.length)
    crashes? Trap
    {
        transition root.length <= 1048576 && root.base <= 18446744073708503039 {
            true -> ok(root),
            false -> reject_wrap(root)
        }
        machine ok(root: |extent|::Extent) -> |extent|::Extent
        requires root.length <= 1048576, root.base <= 18446744073708503039
        ensures |extent|::no_wrap(result.base, result.length)
        { root }
        machine reject_wrap(root: |extent|::Extent) -> |extent|::Extent crashes Trap { crash Trap; }
    }
}

TestVacant satisfies |extent|::VacantContentTransfer {
    machine transfer(storage: |extent|::Extent in |extent|::Extent::Granted) -> |extent|::Extent
    reaches none
    ensures result in |extent|::Extent::Granted,
        |proof|::Identity::<|content|::IntervalSet<|nat|::Nat>>(
            |extent|::Granted::content(old(@storage)),
            |extent|::Granted::content(@result)
        )
    { storage as - |extent|::Extent::Granted }
}

const MAX_BASE: address = 18446744073708503039;

machine acquire_vacant(bytes: u64) -> |core_vec|::Vacant
requires bytes <= 1048576
ensures result.length == bytes, result.base <= MAX_BASE
crashes? Trap crashes? Abort
{
    let addr: address = NativeAllocation::allocate(1, bytes);
    transition addr != 0 && addr <= MAX_BASE {
        true -> make(addr, bytes),
        false -> fail()
    }
    machine make(addr: address, bytes: u64) -> |core_vec|::Vacant
    requires addr != 0, addr <= MAX_BASE, bytes <= 1048576
    ensures result.length == bytes, result.base <= MAX_BASE
    crashes? Trap crashes? Abort
    {
        let granted: |extent|::Extent in |extent|::Extent::Granted =
            |extent|::ExtentRootProvider::grant(|extent|::Extent { base: addr, length: bytes })
                as + |extent|::Extent::Granted;
        let vacant: |core_vec|::Vacant =
            |extent|::VacantContentTransfer::transfer(granted)
                as + |extent|::Extent::Granted + |extent|::Extent::Vacant;
        transition vacant.length == bytes && vacant.base <= MAX_BASE {
            true -> vacant,
            false -> fail_vacant(vacant)
        }
    }
    machine fail_vacant(v: |core_vec|::Vacant) -> |core_vec|::Vacant crashes Trap { crash Trap; }
    machine fail() -> |core_vec|::Vacant crashes Trap { crash Trap; }
}
"#;

fn command(directory: &std::path::Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_omega"));
    cmd.current_dir(directory)
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .stdin(Stdio::null());
    cmd
}

fn run_psi_and_native(name: &str, body: &str) {
    let source = format!("{PRELUDE}\n{body}");
    let dir = project::stage(name, &[("main.omg", &source), ("build.omg", BUILD)]);

    let interpreted = command(dir.path())
        .args(["run", "build.omg"])
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&interpreted.stderr);
    assert!(
        interpreted.status.success(),
        "Psi failed for {name}:\n{report}"
    );

    let native = project::build_and_run_command(command(dir.path()).args(["build", "build.omg"]));
    assert!(
        native.compiler.status.success(),
        "Native build failed for {name}:\n{}",
        String::from_utf8_lossy(&native.compiler.stderr)
    );
    let guest = native.execution.expect("native guest execution");
    assert!(
        guest.status.success(),
        "Native run failed for {name}: {guest:?}"
    );
}

fn inspect_machine(name: &str, machine: &str, body: &str) -> (bool, String, String) {
    let source = format!("{PRELUDE}\n{body}");
    let dir = project::stage(name, &[("main.omg", &source), ("build.omg", BUILD)]);
    let output = command(dir.path())
        .args(["psi", "inspect", "--machine", machine, "build.omg"])
        .output()
        .unwrap();
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

#[test]
fn generic_vec_linear_elements_order_growth_bump_reset_and_negative_twins() {
    let body = r#"
public data Token [linear]
requires self.id <= 1000, self.tag <= 1000
{
    id: u64;
    tag: u64;
}

machine dispose_token(token: Token) -> u64
requires token.id <= 1000, token.tag <= 1000
{
    let { id, tag } = move token;
    id + tag
}

machine linear_done(b: |bump|::Bump) { |process|::ProcessExit::exit_process(0); }
machine linear_fail_bump(b: |bump|::Bump) crashes? Trap { crash Trap; }
machine linear_fail_vec(v: |vec|::Vec<Token>, b: |bump|::Bump) crashes? Trap { crash Trap; }
machine linear_fail_vec_with_token(v: |vec|::Vec<Token>, t: Token, b: |bump|::Bump) crashes? Trap { crash Trap; }
machine linear_fail_vec_with_extra(v: |vec|::Vec<Token>, e: |core_vec|::Vacant, b: |bump|::Bump) crashes? Trap { crash Trap; }
machine linear_fail_vec_extra_token(v: |vec|::Vec<Token>, e: |core_vec|::Vacant, t: Token, b: |bump|::Bump) crashes? Trap { crash Trap; }

machine main() crashes? Trap crashes? Abort {
    let arena_backing: |core_vec|::Vacant = acquire_vacant(96);
    mutable strategy: |bump|::Bump = |bump|::open(arena_backing);
    let initial: |core_vec|::Vacant = |bump|::allocate(@mutable strategy, 32, 96);

    // Open through core, inspect through system and allocation — one canonical Vec<T>.
    let v0: |vec|::Vec<Token> = |core_vec|::open::<Token>(initial);
    let cap0: u64 = |sys_vec|::capacity::<Token>(@v0);
    let len0: u64 = |vec|::length::<Token>(@v0);
    transition cap0 == 2 && len0 == 0 {
        true -> step1(v0, strategy),
        false -> linear_fail_vec(v0, strategy)
    }

    machine step1(v0: |vec|::Vec<Token>, strategy: |bump|::Bump)
    requires v0.live.count == 0, v0.live.storage.length == 0, v0.spare.length == 32,
        strategy.remaining == 64, strategy.capacity == 96,
        strategy.base <= 18446744073708503039,
        embed(strategy.tail.base) == embed(strategy.base) + 32,
        v0.spare.base == strategy.base
    crashes? Trap
    {
        transition |vec|::push::<Token, RwMemory>(v0, Token { id: 10, tag: 1 }) {
            |core_vec|::PushOutcome::Pushed { vec as v1 } -> check_step2(v1, strategy),
            |core_vec|::PushOutcome::Rejected { vec as kept, value, reason as _ } ->
                linear_fail_vec_with_token(kept, value, strategy)
        }
    }

    machine check_step2(v1: |vec|::Vec<Token>, strategy: |bump|::Bump)
    requires v1.live.count == 1,
        embed(v1.live.storage.length) + embed(v1.spare.length) == 32,
        strategy.remaining == 64, strategy.capacity == 96,
        strategy.base <= 18446744073708503039,
        embed(strategy.tail.base) == embed(strategy.base) + 32,
        v1.live.storage.base == strategy.base
    crashes? Trap
    {
        transition v1.live.storage.length > 0 {
            true -> step2(v1, strategy),
            false -> linear_fail_vec(v1, strategy)
        }
    }

    machine step2(v1: |vec|::Vec<Token>, strategy: |bump|::Bump)
    requires v1.live.count == 1,
        v1.live.storage.length > 0,
        embed(v1.live.storage.length) + embed(v1.spare.length) == 32,
        strategy.remaining == 64, strategy.capacity == 96,
        strategy.base <= 18446744073708503039,
        embed(strategy.tail.base) == embed(strategy.base) + 32,
        v1.live.storage.base == strategy.base
    crashes? Trap
    {
        transition |vec|::push::<Token, RwMemory>(v1, Token { id: 20, tag: 2 }) {
            |core_vec|::PushOutcome::Pushed { vec as v2 } -> check_step_grow(v2, strategy),
            |core_vec|::PushOutcome::Rejected { vec as kept, value, reason as _ } ->
                linear_fail_vec_with_token(kept, value, strategy)
        }
    }

    machine check_step_grow(v2: |vec|::Vec<Token>, strategy: |bump|::Bump)
    requires v2.live.count == 2,
        embed(v2.live.storage.length) + embed(v2.spare.length) == 32,
        strategy.remaining == 64, strategy.capacity == 96,
        strategy.base <= 18446744073708503039,
        embed(strategy.tail.base) == embed(strategy.base) + 32,
        v2.live.storage.base == strategy.base
    crashes? Trap
    {
        transition v2.live.storage.length > 0 {
            true -> step_grow(v2, strategy),
            false -> linear_fail_vec(v2, strategy)
        }
    }

    machine step_grow(v2: |vec|::Vec<Token>, strategy: |bump|::Bump)
    requires v2.live.count == 2,
        v2.live.storage.length > 0,
        embed(v2.live.storage.length) + embed(v2.spare.length) == 32,
        strategy.remaining == 64, strategy.capacity == 96,
        strategy.base <= 18446744073708503039,
        embed(strategy.tail.base) == embed(strategy.base) + 32,
        v2.live.storage.base == strategy.base
    crashes? Trap
    {
        mutable updated_strategy: |bump|::Bump = strategy;
        let replacement: |core_vec|::Vacant = |bump|::allocate(@mutable updated_strategy, 64, 64);
        do_grow(v2, replacement, updated_strategy)
    }

    machine do_grow(
        v2: |vec|::Vec<Token>,
        replacement: |core_vec|::Vacant,
        strategy: |bump|::Bump
    )
    requires v2.live.count == 2,
        v2.live.storage.length > 0,
        embed(v2.live.storage.length) + embed(v2.spare.length) == 32,
        v2.live.storage.base == strategy.base,
        replacement.length == 64,
        embed(replacement.base) == embed(strategy.base) + 32,
        strategy.remaining == 0, strategy.capacity == 96,
        strategy.base <= 18446744073708503039
    crashes? Trap
    {
        transition |vec|::grow::<Token, RwMemory, RwMemory>(v2, replacement) {
            |core_vec|::GrowOutcome::Grown { vec as grown, retired_storage } ->
                step3(grown, retired_storage, strategy),
            |core_vec|::GrowOutcome::Rejected { vec as kept, replacement as ret, reason as _ } ->
                linear_fail_vec_with_extra(kept, ret, strategy)
        }
    }

    machine step3(
        v2: |vec|::Vec<Token>,
        retired: |core_vec|::Vacant,
        strategy: |bump|::Bump
    )
    requires v2.live.count == 2,
        v2.live.storage.length > 0,
        embed(v2.live.storage.length) + embed(v2.spare.length) == 64,
        retired.base == strategy.base, retired.length == 32,
        strategy.base <= 18446744073708503039,
        embed(v2.live.storage.base) == embed(strategy.base) + 32,
        strategy.remaining == 0, strategy.capacity == 96
    crashes? Trap
    {
        transition |vec|::push::<Token, RwMemory>(v2, Token { id: 30, tag: 3 }) {
            |core_vec|::PushOutcome::Pushed { vec as v3 } -> drain_and_reset(v3, retired, strategy),
            |core_vec|::PushOutcome::Rejected { vec as kept, value, reason as _ } ->
                linear_fail_vec_extra_token(kept, retired, value, strategy)
        }
    }

    machine drain_and_reset(
        v3: |vec|::Vec<Token>,
        retired: |core_vec|::Vacant,
        strategy: |bump|::Bump
    )
    requires v3.live.count == 3,
        embed(v3.live.storage.length) + embed(v3.spare.length) == 64,
        retired.base == strategy.base, retired.length == 32,
        strategy.base <= 18446744073708503039,
        embed(v3.live.storage.base) == embed(strategy.base) + 32,
        strategy.remaining == 0, strategy.capacity == 96
    crashes? Trap
    {
        let p3: |vec|::Popped<Token> = |vec|::pop::<Token, RwMemory>(v3);
        let s3: u64 = dispose_token(p3.value);
        let p2: |vec|::Popped<Token> = |vec|::pop::<Token, RwMemory>(p3.vec);
        let s2: u64 = dispose_token(p2.value);
        let p1: |vec|::Popped<Token> = |vec|::pop::<Token, RwMemory>(p2.vec);
        let s1: u64 = dispose_token(p1.value);
        close_and_reset(p1.vec, retired, strategy, s1, s2, s3)
    }

    machine close_and_reset(
        empty_vec: |vec|::Vec<Token>,
        retired: |core_vec|::Vacant,
        strategy: |bump|::Bump,
        s1: u64,
        s2: u64,
        s3: u64
    )
    requires empty_vec.live.count == 0,
        embed(empty_vec.live.storage.length) + embed(empty_vec.spare.length) == 64,
        embed(empty_vec.live.storage.base) == embed(strategy.base) + 32,
        retired.base == strategy.base, retired.length == 32,
        strategy.base <= 18446744073708503039,
        strategy.remaining == 0, strategy.capacity == 96
    crashes? Trap
    {
        let final_backing: |core_vec|::Vacant = |vec|::close_empty::<Token>(empty_vec);
        let recombined: |core_vec|::Vacant = |extent|::merge_vacant_extents(retired, final_backing);
        let reset_bump: |bump|::Bump = |bump|::reset(strategy, recombined);
        verify_linear_results(reset_bump, s1, s2, s3)
    }

    machine verify_linear_results(reset_bump: |bump|::Bump, s1: u64, s2: u64, s3: u64) crashes? Trap {
        transition s3 == 33 && s2 == 22 && s1 == 11 && reset_bump.remaining == 96 {
            true -> linear_done(reset_bump),
            false -> linear_fail_bump(reset_bump)
        }
    }
}
"#;
    run_psi_and_native("generic-vec-linear-bump", body);

    // Negative 1: leaking a linear Vec<Token> is rejected.
    let leak_body = r#"
public data Token [linear] { id: u64; }
machine bad_leak(v: |vec|::Vec<Token>) {}
machine main() {}
"#;
    let (ok, _, stderr) = inspect_machine("generic-vec-leak", "bad_leak", leak_body);
    assert!(!ok, "leaking linear Vec must be rejected");
    assert!(stderr.contains("a linear value is still held"), "{stderr}");

    // Negative 2: closing a non-empty Vec<Token> is rejected.
    let close_nonempty = r#"
public data Token [linear] { id: u64; }
machine bad_close(v: |vec|::Vec<Token>) -> |core_vec|::Vacant
requires v.live.count == 1
{ |vec|::close_empty::<Token>(v) }
machine main() {}
"#;
    let (ok, _, stderr) =
        inspect_machine("generic-vec-close-nonempty", "bad_close", close_nonempty);
    assert!(!ok, "close_empty on non-empty Vec must be rejected");
    assert!(
        stderr.contains("cannot prove requires contract"),
        "{stderr}"
    );

    // Negative 3: popping an empty Vec<Token> is rejected.
    let pop_empty = r#"
public data Token [linear] { id: u64; }
machine bad_pop(v: |vec|::Vec<Token>) -> |vec|::Popped<Token>
requires v.live.count == 0
crashes? Trap
{ |vec|::pop::<Token, RwMemory>(v) }
machine main() {}
"#;
    let (ok, _, stderr) = inspect_machine("generic-vec-pop-empty", "bad_pop", pop_empty);
    assert!(!ok, "popping an empty Vec must be rejected");
    assert!(
        stderr.contains("cannot prove requires contract"),
        "{stderr}"
    );
}

#[test]
fn generic_vec_zero_sized_elements_with_cleanup_preserve_count_and_disposal() {
    let body = r#"
public data ZstTicket [linear] {}
public data ZstDrain [linear] {
    backing: |core_vec|::Vacant;
    disposed: u64;
}

machine dispose_ticket(ticket: ZstTicket, disposed: u64) -> u64
requires disposed < 10000
ensures result == disposed + 1
{
    let {} = move ticket;
    disposed + 1
}

machine drain_tickets(v: |vec|::Vec<ZstTicket>, disposed: u64) -> ZstDrain
requires v.live.count <= 100, embed(disposed) + embed(v.live.count) <= 1000,
    embed(v.live.storage.length) + embed(v.spare.length) == 0
ensures result.backing.length == 0
terminates by v.live.count
crashes? Trap
{
    transition v.live.count == 0 {
        true -> finish_empty(v, disposed),
        false -> pop_one(v, disposed)
    }
    machine finish_empty(v: |vec|::Vec<ZstTicket>, disposed: u64) -> ZstDrain
    requires v.live.count == 0,
        embed(v.live.storage.length) + embed(v.spare.length) == 0
    ensures result.backing.length == 0
    {
        let backing: |core_vec|::Vacant = |vec|::close_empty::<ZstTicket>(v);
        ZstDrain { backing: backing, disposed: disposed }
    }
    machine pop_one(v: |vec|::Vec<ZstTicket>, disposed: u64) -> ZstDrain
    requires v.live.count > 0, v.live.count <= 100, embed(disposed) + embed(v.live.count) <= 1000,
        embed(v.live.storage.length) + embed(v.spare.length) == 0
    ensures result.backing.length == 0
    crashes? Trap
    {
        transition disposed < 10000 {
            true -> do_pop(v, disposed),
            false -> fail_pop(v, disposed)
        }
    }
    machine do_pop(v: |vec|::Vec<ZstTicket>, disposed: u64) -> ZstDrain
    requires v.live.count > 0, v.live.count <= 100, disposed < 10000,
        embed(disposed) + embed(v.live.count) <= 1000,
        embed(v.live.storage.length) + embed(v.spare.length) == 0
    ensures result.backing.length == 0
    crashes? Trap
    {
        let popped: |vec|::Popped<ZstTicket> = |vec|::pop::<ZstTicket, RwMemory>(v);
        let next_disposed: u64 = dispose_ticket(popped.value, disposed);
        drain_tickets(popped.vec, next_disposed)
    }
    machine fail_pop(v: |vec|::Vec<ZstTicket>, disposed: u64) -> ZstDrain
    ensures result.backing.length == 0
    crashes Trap
    { crash Trap; }
}

machine main() crashes? Trap crashes? Abort {
    let backing: |core_vec|::Vacant = acquire_vacant(16);
    let split: |extent|::VacantExtentParts = |extent|::split_vacant_extent(backing, 0);
    let v0: |vec|::Vec<ZstTicket> = |vec|::open::<ZstTicket>(split.taken);
    transition |vec|::push::<ZstTicket, RwMemory>(v0, ZstTicket {}) {
        |core_vec|::PushOutcome::Pushed { vec as v1 } -> push2(v1, split.rest),
        |core_vec|::PushOutcome::Rejected { vec as kept, value, reason as _ } -> fail_ticket(kept, value, split.rest)
    }

    machine push2(v1: |vec|::Vec<ZstTicket>, rest: |core_vec|::Vacant)
    requires v1.live.count == 1,
        embed(v1.live.storage.length) + embed(v1.spare.length) == 0,
        rest.length == 16
    crashes? Trap
    {
        transition |vec|::push::<ZstTicket, RwMemory>(v1, ZstTicket {}) {
            |core_vec|::PushOutcome::Pushed { vec as v2 } -> push3(v2, rest),
            |core_vec|::PushOutcome::Rejected { vec as kept, value, reason as _ } -> fail_ticket(kept, value, rest)
        }
    }

    machine push3(v2: |vec|::Vec<ZstTicket>, rest: |core_vec|::Vacant)
    requires v2.live.count == 2,
        embed(v2.live.storage.length) + embed(v2.spare.length) == 0,
        rest.length == 16
    crashes? Trap
    {
        transition |vec|::push::<ZstTicket, RwMemory>(v2, ZstTicket {}) {
            |core_vec|::PushOutcome::Pushed { vec as v3 } -> finish(v3, rest),
            |core_vec|::PushOutcome::Rejected { vec as kept, value, reason as _ } -> fail_ticket(kept, value, rest)
        }
    }

    machine finish(v3: |vec|::Vec<ZstTicket>, rest: |core_vec|::Vacant)
    requires v3.live.count == 3,
        embed(v3.live.storage.length) + embed(v3.spare.length) == 0,
        rest.length == 16
    crashes? Trap
    {
        let occupied_bytes: u64 = v3.live.storage.length;
        let drained: ZstDrain = drain_tickets(v3, 0);
        let { backing as empty_back, disposed } = move drained;
        let whole: |core_vec|::Vacant = |extent|::merge_vacant_extents(empty_back, rest);
        transition occupied_bytes == 0 && disposed == 3 && whole.length == 16 {
            true -> done(whole),
            false -> fail_whole(whole)
        }
    }

    machine done(whole: |core_vec|::Vacant) { |process|::ProcessExit::exit_process(0); }
    machine fail_whole(whole: |core_vec|::Vacant) crashes Trap { crash Trap; }
    machine fail_ticket(v: |vec|::Vec<ZstTicket>, t: ZstTicket, rest: |core_vec|::Vacant) crashes Trap { crash Trap; }
}
"#;
    run_psi_and_native("generic-vec-zst-cleanup", body);

    // Negative: closing a non-empty ZST Vec (storage.length == 0, live.count == 1) is rejected.
    let bad_zst_close = r#"
public data ZstTicket [linear] {}
machine bad_close(v: |vec|::Vec<ZstTicket>) -> |core_vec|::Vacant
requires v.live.count == 1, v.live.storage.length == 0
{ |vec|::close_empty::<ZstTicket>(v) }
machine main() {}
"#;
    let (ok, _, stderr) =
        inspect_machine("generic-vec-zst-close-nonempty", "bad_close", bad_zst_close);
    assert!(!ok, "close_empty on non-empty ZST Vec must be rejected");
    assert!(
        stderr.contains("cannot prove requires contract"),
        "{stderr}"
    );
}

#[test]
fn generic_vec_contained_loans_survive_push_grow_pop_and_reject_invalidation() {
    let body = r#"
public data LoanSource
requires self.amount <= 1000
{ amount: u64; }
public data LoanItem<'a> [linear]
requires self.weight <= 1000
{
    borrowed: @'a LoanSource;
    weight: u64;
}

machine read_loan<'a>(item: LoanItem<'a>) -> u64
{
    let { borrowed, weight } = move item;
    let amount: u64 = borrowed.amount;
    match amount <= 1000 && weight <= 1000 {
        true -> amount + weight,
        false -> 0,
    }
}

machine exercise_loans<'a>(
    first: @'a LoanSource,
    second: @'a LoanSource,
    backing1: |core_vec|::Vacant,
    backing2: |core_vec|::Vacant
) crashes? Trap
requires backing1.length == 32, backing2.length == 64
{
    let v0: |vec|::Vec<LoanItem<'a>> = |core_vec|::open::<LoanItem<'a>>(backing1);
    let p_out1: |vec|::PushOutcome<LoanItem<'a>> =
        |core_vec|::push::<LoanItem<'a>, RwMemory>(v0, LoanItem { borrowed: first, weight: 7 });
    transition p_out1 {
        |core_vec|::PushOutcome::Pushed { vec as v1 } -> push2(v1, backing2, second),
        |core_vec|::PushOutcome::Rejected { vec as kept, value, reason as _ } -> fail_item(kept, value, backing2)
    }

    machine push2<'a>(v1: |vec|::Vec<LoanItem<'a>>, backing2: |core_vec|::Vacant, second: @'a LoanSource)
    requires v1.live.count == 1, embed(v1.live.storage.length) + embed(v1.spare.length) == 32, backing2.length == 64
    crashes? Trap
    {
        let p_out2: |vec|::PushOutcome<LoanItem<'a>> =
            |core_vec|::push::<LoanItem<'a>, RwMemory>(v1, LoanItem { borrowed: second, weight: 11 });
        transition p_out2 {
            |core_vec|::PushOutcome::Pushed { vec as v2 } -> relocate(v2, backing2),
            |core_vec|::PushOutcome::Rejected { vec as kept, value, reason as _ } -> fail_item(kept, value, backing2)
        }
    }

    machine relocate<'a>(v2: |vec|::Vec<LoanItem<'a>>, backing2: |core_vec|::Vacant)
    requires v2.live.count == 2, embed(v2.live.storage.length) + embed(v2.spare.length) == 32, backing2.length == 64
    crashes? Trap
    {
        let g_out: |vec|::GrowOutcome<LoanItem<'a>> =
            |core_vec|::grow::<LoanItem<'a>, RwMemory, RwMemory>(v2, backing2);
        transition g_out {
            |core_vec|::GrowOutcome::Grown { vec as grown, retired_storage } -> check_pop(grown, retired_storage),
            |core_vec|::GrowOutcome::Rejected { vec as kept, replacement, reason as _ } -> fail(kept, replacement)
        }
    }

    machine check_pop<'a>(grown: |vec|::Vec<LoanItem<'a>>, retired_storage: |core_vec|::Vacant)
    requires grown.live.count == 2, retired_storage.length == 32,
        embed(grown.live.storage.length) + embed(grown.spare.length) == 64
    crashes? Trap
    {
        let p2: |vec|::Popped<LoanItem<'a>> = |core_vec|::pop::<LoanItem<'a>, RwMemory>(grown);
        let val2: u64 = read_loan(p2.value);
        let p1: |vec|::Popped<LoanItem<'a>> = |core_vec|::pop::<LoanItem<'a>, RwMemory>(p2.vec);
        let val1: u64 = read_loan(p1.value);
        let final_back: |core_vec|::Vacant = |core_vec|::close_empty::<LoanItem<'a>>(p1.vec);
        transition val2 == 211 && val1 == 107 && retired_storage.length == 32 && final_back.length == 64 {
            true -> done(retired_storage, final_back),
            false -> fail_two(retired_storage, final_back)
        }
    }

    machine done(a: |core_vec|::Vacant, b: |core_vec|::Vacant) { |process|::ProcessExit::exit_process(0); }
    machine fail_two(a: |core_vec|::Vacant, b: |core_vec|::Vacant) crashes Trap { crash Trap; }
    machine fail<'a>(v: |vec|::Vec<LoanItem<'a>>, extra: |core_vec|::Vacant) crashes Trap { crash Trap; }
    machine fail_item<'a>(v: |vec|::Vec<LoanItem<'a>>, item: LoanItem<'a>, extra: |core_vec|::Vacant) crashes Trap { crash Trap; }
}

machine main() crashes? Trap crashes? Abort {
    let first_value: LoanSource = LoanSource { amount: 100 };
    let second_value: LoanSource = LoanSource { amount: 200 };
    let backing1: |core_vec|::Vacant = acquire_vacant(32);
    let backing2: |core_vec|::Vacant = acquire_vacant(64);
    exercise_loans(@first_value, @second_value, backing1, backing2);
}
"#;
    run_psi_and_native("generic-vec-contained-loans", body);

    // Negative: mutating a lender while a Vec holds a contained loan is rejected.
    let bad_loan = r#"
public data LoanSource { amount: u64; }
public data LoanItem<'a> [linear] {
    borrowed: @'a LoanSource;
    weight: u64;
}
machine bad_invalidate<'a>(backing: |core_vec|::Vacant) -> u64
requires backing.length == 32
{
    mutable target: LoanSource = LoanSource { amount: 10 };
    let v0: |vec|::Vec<LoanItem<'a>> = |core_vec|::open::<LoanItem<'a>>(backing);
    let pushed: |vec|::PushOutcome<LoanItem<'a>> =
        |core_vec|::push::<LoanItem<'a>, RwMemory>(v0, LoanItem { borrowed: @target, weight: 1 });
    match pushed {
        |core_vec|::PushOutcome::Pushed { vec as v1 } -> {
            target.amount = 20;
            let p: |vec|::Popped<LoanItem<'a>> = |core_vec|::pop::<LoanItem<'a>, RwMemory>(v1);
            let { borrowed, weight } = move p.value;
            let out: u64 = borrowed.amount + weight;
            let ret: |core_vec|::Vacant = |core_vec|::close_empty::<LoanItem<'a>>(p.vec);
            out
        },
        |core_vec|::PushOutcome::Rejected { vec as kept, value, reason as _ } -> {
            let { borrowed as _, weight } = move value;
            let ret: |core_vec|::Vacant = |core_vec|::close_empty::<LoanItem<'a>>(kept);
            weight
        },
    }
}
machine main() {}
"#;
    let (ok, _, stderr) =
        inspect_machine("generic-vec-loan-invalidate", "bad_invalidate", bad_loan);
    assert!(
        !ok,
        "mutating lender while Vec holds contained loan must be rejected"
    );
    assert!(
        stderr.contains("conflicting") || stderr.contains("borrowed") || stderr.contains("loan"),
        "{stderr}"
    );
}

#[test]
fn generic_vec_rejected_initialization_and_failed_growth_restore_backing() {
    let body = r#"
public data Token [linear]
requires self.id <= 1000, self.tag <= 1000
{
    id: u64;
    tag: u64;
}

machine dispose_token(token: Token) -> u64
requires token.id <= 1000, token.tag <= 1000
{
    let { id, tag } = move token;
    id + tag
}

machine main() crashes? Trap crashes? Abort {
    let backing: |core_vec|::Vacant = acquire_vacant(32);
    let tiny: |core_vec|::Vacant = acquire_vacant(8);
    let ro_dst: |core_vec|::Vacant = acquire_vacant(64);
    let small_arena: |core_vec|::Vacant = acquire_vacant(16);
    mutable exhausted_bump: |bump|::Bump = |bump|::open(small_arena);

    let v0: |vec|::Vec<Token> = |vec|::open::<Token>(backing);
    transition |vec|::push::<Token, RwMemory>(v0, Token { id: 100, tag: 1 }) {
        |core_vec|::PushOutcome::Pushed { vec as v1 } ->
            test_rejected_init(v1, tiny, ro_dst, exhausted_bump),
        |core_vec|::PushOutcome::Rejected { vec as kept, value, reason as _ } ->
            fail_all_token(kept, value, tiny, ro_dst, exhausted_bump)
    }

    machine test_rejected_init(
        v1: |vec|::Vec<Token>,
        tiny: |core_vec|::Vacant,
        ro_dst: |core_vec|::Vacant,
        exhausted_bump: |bump|::Bump
    )
    requires v1.live.count == 1,
        tiny.length == 8, ro_dst.length == 64, exhausted_bump.remaining == 16
    crashes? Trap
    {
        let spare_base_before: address = v1.spare.base;
        let spare_len_before: u64 = v1.spare.length;
        // RoMemory rejects writes AFTER push splits the spare tail; push must
        // restore spare geometry and return the exact linear Token intact.
        transition |vec|::push::<Token, RoMemory>(v1, Token { id: 200, tag: 2 }) {
            |core_vec|::PushOutcome::Pushed { vec as unexpected } ->
                fail_all(unexpected, tiny, ro_dst, exhausted_bump),
            |core_vec|::PushOutcome::Rejected { vec as restored, value, reason as _ } ->
                check_restored(restored, value, spare_base_before, spare_len_before, tiny, ro_dst, exhausted_bump)
        }
    }

    machine check_restored(
        restored: |vec|::Vec<Token>,
        value: Token,
        spare_base_before: address,
        spare_len_before: u64,
        tiny: |core_vec|::Vacant,
        ro_dst: |core_vec|::Vacant,
        exhausted_bump: |bump|::Bump
    )
    requires restored.live.count == 1,
        tiny.length == 8, ro_dst.length == 64, exhausted_bump.remaining == 16
    crashes? Trap
    {
        transition restored.spare.base == spare_base_before && restored.spare.length == spare_len_before {
            true -> retry_push(restored, value, tiny, ro_dst, exhausted_bump),
            false -> fail_all_token(restored, value, tiny, ro_dst, exhausted_bump)
        }
    }

    machine retry_push(
        v1: |vec|::Vec<Token>,
        value: Token,
        tiny: |core_vec|::Vacant,
        ro_dst: |core_vec|::Vacant,
        exhausted_bump: |bump|::Bump
    )
    requires v1.live.count == 1,
        tiny.length == 8, ro_dst.length == 64, exhausted_bump.remaining == 16
    crashes? Trap
    {
        transition |vec|::push::<Token, RwMemory>(v1, value) {
            |core_vec|::PushOutcome::Pushed { vec as v2 } ->
                test_failed_growth(v2, tiny, ro_dst, exhausted_bump),
            |core_vec|::PushOutcome::Rejected { vec as kept, value as ret, reason as _ } ->
                fail_all_token(kept, ret, tiny, ro_dst, exhausted_bump)
        }
    }

    machine test_failed_growth(
        v2: |vec|::Vec<Token>,
        tiny: |core_vec|::Vacant,
        ro_dst: |core_vec|::Vacant,
        exhausted_bump: |bump|::Bump
    )
    requires v2.live.count == 2,
        tiny.length == 8, ro_dst.length == 64, exhausted_bump.remaining == 16
    crashes? Trap
    {
        // 1. Undersized replacement -> GrowOutcome::Rejected (RangeTooSmall)
        transition |vec|::grow::<Token, RwMemory, RwMemory>(v2, tiny) {
            |core_vec|::GrowOutcome::Grown { vec as unexpected, retired_storage } ->
                fail_all(unexpected, retired_storage, ro_dst, exhausted_bump),
            |core_vec|::GrowOutcome::Rejected { vec as kept1, replacement as ret_tiny, reason as _ } ->
                test_ro_growth(kept1, ret_tiny, ro_dst, exhausted_bump)
        }
    }

    machine test_ro_growth(
        kept1: |vec|::Vec<Token>,
        ret_tiny: |core_vec|::Vacant,
        ro_dst: |core_vec|::Vacant,
        exhausted_bump: |bump|::Bump
    )
    requires kept1.live.count == 2,
        ret_tiny.length == 8, ro_dst.length == 64, exhausted_bump.remaining == 16
    crashes? Trap
    {
        // 2. Read-only destination -> GrowOutcome::Rejected (IncompatibleSupply)
        transition |vec|::grow::<Token, RwMemory, RoMemory>(kept1, ro_dst) {
            |core_vec|::GrowOutcome::Grown { vec as unexpected, retired_storage } ->
                fail_all(unexpected, ret_tiny, retired_storage, exhausted_bump),
            |core_vec|::GrowOutcome::Rejected { vec as kept2, replacement as ret_ro, reason as _ } ->
                test_bump_exhausted(kept2, ret_tiny, ret_ro, exhausted_bump)
        }
    }

    machine test_bump_exhausted(
        kept2: |vec|::Vec<Token>,
        ret_tiny: |core_vec|::Vacant,
        ret_ro: |core_vec|::Vacant,
        exhausted_bump: |bump|::Bump
    )
    requires kept2.live.count == 2,
        ret_tiny.length == 8, ret_ro.length == 64, exhausted_bump.remaining == 16
    crashes? Trap
    {
        mutable updated_exhausted_bump: |bump|::Bump = exhausted_bump;
        // 3. Exhausted Bump -> BumpGrowOutcome::Exhausted
        transition |vec|::try_grow_with_bump::<Token, RwMemory, RwMemory>(kept2, @mutable updated_exhausted_bump, 64) {
            |vec|::BumpGrowOutcome::Exhausted { vec as kept3 } ->
                drain_kept(kept3, ret_tiny, ret_ro, updated_exhausted_bump),
            |vec|::BumpGrowOutcome::Grown { vec as unexpected, retired_storage } ->
                fail_all(unexpected, ret_tiny, retired_storage, updated_exhausted_bump),
            |vec|::BumpGrowOutcome::Rejected { vec as unexpected, rejected_storage, reason as _ } ->
                fail_all(unexpected, ret_tiny, rejected_storage, updated_exhausted_bump)
        }
    }

    machine drain_kept(
        kept3: |vec|::Vec<Token>,
        ret_tiny: |core_vec|::Vacant,
        ret_ro: |core_vec|::Vacant,
        exhausted_bump: |bump|::Bump
    )
    requires kept3.live.count == 2,
        ret_tiny.length == 8, ret_ro.length == 64
    crashes? Trap
    {
        let p2: |vec|::Popped<Token> = |vec|::pop::<Token, RwMemory>(kept3);
        let s2: u64 = dispose_token(p2.value);
        let p1: |vec|::Popped<Token> = |vec|::pop::<Token, RwMemory>(p2.vec);
        let s1: u64 = dispose_token(p1.value);
        let final_back: |core_vec|::Vacant = |vec|::close_empty::<Token>(p1.vec);
        transition s2 == 202 && s1 == 101 && ret_tiny.length == 8 && ret_ro.length == 64 && final_back.length == 32 && exhausted_bump.remaining == 16 {
            true -> done(final_back, ret_tiny, ret_ro, exhausted_bump),
            false -> fail_done(final_back, ret_tiny, ret_ro, exhausted_bump)
        }
    }

    machine done(a: |core_vec|::Vacant, b: |core_vec|::Vacant, c: |core_vec|::Vacant, d: |bump|::Bump) {
        |process|::ProcessExit::exit_process(0);
    }
    machine fail_done(a: |core_vec|::Vacant, b: |core_vec|::Vacant, c: |core_vec|::Vacant, d: |bump|::Bump) crashes Trap { crash Trap; }
    machine fail_all(v: |vec|::Vec<Token>, b: |core_vec|::Vacant, c: |core_vec|::Vacant, d: |bump|::Bump) crashes Trap { crash Trap; }
    machine fail_all_token(v: |vec|::Vec<Token>, t: Token, b: |core_vec|::Vacant, c: |core_vec|::Vacant, d: |bump|::Bump) crashes Trap { crash Trap; }
}
"#;
    run_psi_and_native("generic-vec-rejection-recovery", body);
}

#[test]
fn allocation_scalar_vec_oracle_grows_reads_and_closes_cleanly() {
    let body = r#"
machine main() crashes? Trap crashes? Abort {
    let b1: |core_vec|::Vacant = acquire_vacant(8);
    let b2: |core_vec|::Vacant = acquire_vacant(16);
    let v0: |vec|::ScalarVec = |vec|::open_u32(b1, 2);
    let v1: |vec|::ScalarVec = |vec|::push_u32::<RwMemory>(v0, 41);
    let v2: |vec|::ScalarVec = |vec|::push_u32::<RwMemory>(v1, 43);
    let grown: |vec|::ScalarGrowth = |vec|::grow_u32::<RwMemory>(v2, b2, 4);
    let v3: |vec|::ScalarVec = |vec|::push_u32::<RwMemory>(grown.vec, 47);
    let r0: |vec|::ScalarRead = |vec|::get_u32::<RwMemory>(v3, 0);
    let r1: |vec|::ScalarRead = |vec|::get_u32::<RwMemory>(r0.vec, 1);
    let r2: |vec|::ScalarRead = |vec|::get_u32::<RwMemory>(r1.vec, 2);
    let closed: |core_vec|::Vacant = |vec|::close_u32::<RwMemory>(r2.vec);
    transition r0.value == 41 && r1.value == 43 && r2.value == 47 && grown.retired_storage.length == 8 && closed.length == 16 {
        true -> done(grown.retired_storage, closed),
        false -> fail(grown.retired_storage, closed)
    }
    machine done(a: |core_vec|::Vacant, b: |core_vec|::Vacant) { |process|::ProcessExit::exit_process(0); }
    machine fail(a: |core_vec|::Vacant, b: |core_vec|::Vacant) crashes Trap { crash Trap; }
}
"#;
    run_psi_and_native("allocation-scalar-vec-oracle", body);
}
