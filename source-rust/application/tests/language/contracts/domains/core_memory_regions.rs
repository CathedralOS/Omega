// Integration tests for bundled `core/memory/region.omg` and
// `core/memory/backing.omg` (`Region`, `Unmapped`/`ReadOnly`/`ReadWrite`,
// `UnknownFill`/`ZeroFilled`, `ActiveVirtual`, `ActiveAddressSpace`,
// `split_vacant`, `merge_vacant`, `attenuate_read_only`, `forget_zeroed`,
// `BackingAcquisition`, `InitialBackingEntry`, and `VirtualMapping`).

use crate::program;

#[test]
fn untrusted_cathedral_physical_frame_allocator_splits_and_merges_unmapped_regions() {
    let source = r#"
use {omega}/language/core/memory/region.omg as region;

data PhysicalRam {}

data FramePool [linear] {
    free_base: address;
    free_length: u64;
    free_region [erased]: |region|::Region<PhysicalRam, |region|::Access::Unmapped, |region|::UnknownFill, free_base, free_length>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

data PhysicalFrame [linear] {
    base: address;
    region [erased]: |region|::Region<PhysicalRam, |region|::Access::Unmapped, |region|::UnknownFill, base, 4096u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

data PopFrameOutcome {
    case Allocated(frame: PhysicalFrame, pool: FramePool);
    case Exhausted(pool: FramePool);
}

machine pop_frame(pool: FramePool) -> PopFrameOutcome {
    let { free_base, free_length, free_region } = pool;
    let outcome: PopFrameOutcome = match free_length < 4096u64 {
        true -> PopFrameOutcome::Exhausted {
            pool: FramePool {
                free_base: free_base,
                free_length: free_length,
                free_region: move free_region,
            },
        },
        false -> {
            let remaining_length: u64 = free_length - 4096u64;
            let next_base: address = match remaining_length == 0u64 {
                true -> free_base,
                false -> free_base + 4096u64,
            };
            let parts: |region|::VacantRegionParts<
                PhysicalRam,
                |region|::Access::Unmapped,
                |region|::UnknownFill,
                free_base,
                4096u64,
                next_base,
                remaining_length
            > = |region|::split_vacant::<
                PhysicalRam,
                |region|::Access::Unmapped,
                |region|::UnknownFill,
                free_base,
                free_length,
                4096u64,
                next_base,
                remaining_length
            >(move free_region);
            let { left, right } = parts;
            PopFrameOutcome::Allocated {
                frame: PhysicalFrame { base: free_base, region: move left },
                pool: FramePool {
                    free_base: next_base,
                    free_length: remaining_length,
                    free_region: move right,
                },
            }
        },
    };
    outcome
}

machine push_frame_adjacent(frame: PhysicalFrame, pool: FramePool) -> FramePool
    requires embed(pool.free_length) + 4096 <= 18446744073709551615,
        pool.free_length == 0u64 || embed(pool.free_base) == embed(frame.base) + 4096
{
    let { base as frame_base, region as frame_region } = frame;
    let { free_base, free_length, free_region } = pool;
    let total_length: u64 = free_length + 4096u64;
    let merged: |region|::Region<PhysicalRam, |region|::Access::Unmapped, |region|::UnknownFill, frame_base, total_length>
        in |region|::Region::Backed & |region|::Region::Vacant = match free_length == 0u64 {
            true -> |region|::merge_vacant::<
                PhysicalRam,
                |region|::Access::Unmapped,
                |region|::UnknownFill,
                frame_base,
                4096u64,
                free_base,
                free_length,
                frame_base,
                total_length
            >(move frame_region, move free_region),
            false -> |region|::merge_vacant::<
                PhysicalRam,
                |region|::Access::Unmapped,
                |region|::UnknownFill,
                frame_base,
                4096u64,
                free_base,
                free_length,
                frame_base,
                total_length
            >(move frame_region, move free_region),
        };
    FramePool {
        free_base: frame_base,
        free_length: total_length,
        free_region: move merged,
    }
}

machine main() {}
"#;
    let (output, report) = program::invoke(source, &["psi", "inspect", "--machine", "pop_frame"]);
    assert!(
        output.status.success(),
        "untrusted physical frame allocator pop_frame must pass: {report}"
    );
    let (output, report) = program::invoke(
        source,
        &["psi", "inspect", "--machine", "push_frame_adjacent"],
    );
    assert!(
        output.status.success(),
        "untrusted physical frame allocator push_frame_adjacent must pass: {report}"
    );
}

#[test]
fn region_attenuation_and_address_space_separation_enforce_one_way_laws() {
    let valid_attenuate_and_merge = r#"
use {omega}/language/core/memory/region.omg as region;

machine attenuate_and_merge(
    left: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ZeroFilled, 4096, 64>
        in |region|::Region::Backed & |region|::Region::Vacant,
    right: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadOnly, |region|::UnknownFill, 4160, 64>
        in |region|::Region::Backed & |region|::Region::Vacant
) -> |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadOnly, |region|::UnknownFill, 4096, 128>
    in |region|::Region::Backed & |region|::Region::Vacant
{
    let left_ro: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadOnly, |region|::ZeroFilled, 4096, 64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |region|::attenuate_read_only::<|region|::ActiveVirtual, |region|::ZeroFilled, 4096, 64>(move left);
    let left_unknown: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadOnly, |region|::UnknownFill, 4096, 64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |region|::forget_zeroed::<|region|::ActiveVirtual, |region|::Access::ReadOnly, 4096, 64>(move left_ro);
    |region|::merge_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadOnly,
        |region|::UnknownFill,
        4096,
        64,
        4160,
        64,
        4096,
        128
    >(move left_unknown, move right)
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        valid_attenuate_and_merge,
        &["psi", "inspect", "--machine", "attenuate_and_merge"],
    );
    assert!(
        output.status.success(),
        "attenuate_read_only + forget_zeroed + merge_vacant must pass: {report}"
    );

    // Negative twin 1: merging regions from distinct address spaces must reject.
    let cross_space_merge = r#"
use {omega}/language/core/memory/region.omg as region;

data ProcessA {}
data ProcessB {}

machine bad_merge(
    left: |region|::Region<ProcessA, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64>
        in |region|::Region::Backed & |region|::Region::Vacant,
    right: |region|::Region<ProcessB, |region|::Access::ReadWrite, |region|::UnknownFill, 4160, 64>
        in |region|::Region::Backed & |region|::Region::Vacant
) -> |region|::Region<ProcessA, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 128>
    in |region|::Region::Backed & |region|::Region::Vacant
{
    |region|::merge_vacant::<
        ProcessA,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        4096,
        64,
        4160,
        64,
        4096,
        128
    >(move left, move right)
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        cross_space_merge,
        &["psi", "inspect", "--machine", "bad_merge"],
    );
    assert!(
        !output.status.success(),
        "merging ProcessA and ProcessB regions must reject: {report}"
    );

    // Negative twin 2: merging ZeroFilled with UnknownFill without forget_zeroed must reject.
    let mixed_fill_merge = r#"
use {omega}/language/core/memory/region.omg as region;

machine bad_fill_merge(
    left: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ZeroFilled, 4096, 64>
        in |region|::Region::Backed & |region|::Region::Vacant,
    right: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4160, 64>
        in |region|::Region::Backed & |region|::Region::Vacant
) -> |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ZeroFilled, 4096, 128>
    in |region|::Region::Backed & |region|::Region::Vacant
{
    |region|::merge_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::ZeroFilled,
        4096,
        64,
        4160,
        64,
        4096,
        128
    >(move left, move right)
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        mixed_fill_merge,
        &["psi", "inspect", "--machine", "bad_fill_merge"],
    );
    assert!(
        !output.status.success(),
        "merging ZeroFilled with UnknownFill into ZeroFilled must reject: {report}"
    );

    // Negative twin 3: escalating ReadOnly to ReadWrite via conservation outside authorized issuer must reject.
    let escalate_access = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/measure.omg as measure;
use {omega}/language/core/proof/foundation.omg as proof;

machine bad_escalate(
    readonly: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadOnly, |region|::UnknownFill, 4096, 64>
        in |region|::Region::Backed & |region|::Region::Vacant
) -> |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64>
    in |region|::Region::Backed & |region|::Region::Vacant
    ensures |proof|::Identity::<|measure|::IntervalSet<|region|::ActiveVirtual>>(
        |region|::Backed::measure(old(@readonly)),
        |region|::Backed::measure(@result)
    ),
    |proof|::Identity::<|measure|::IntervalSet<|region|::ActiveVirtual>>(
        |region|::Vacant::measure(old(@readonly)),
        |region|::Vacant::measure(@result)
    )
{
    let {} = readonly;
    let forged: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64> =
        |region|::Region {};
    forged as + |region|::Region::Backed + |region|::Region::Vacant
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        escalate_access,
        &["psi", "inspect", "--machine", "bad_escalate"],
    );
    assert!(
        !output.status.success(),
        "escalating ReadOnly to ReadWrite outside authorized core issuer must reject: {report}"
    );
    assert!(
        report.contains("authorized issuer route"),
        "escalation twin must reject on unauthorized cross-carrier conservation transfer: {report}"
    );

    // Negative twin 3b: escalating UnknownFill to ZeroFilled via conservation outside authorized issuer must reject.
    let escalate_fill = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/measure.omg as measure;
use {omega}/language/core/proof/foundation.omg as proof;

machine bad_forge_zeroed(
    unknown: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64>
        in |region|::Region::Backed & |region|::Region::Vacant
) -> |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ZeroFilled, 4096, 64>
    in |region|::Region::Backed & |region|::Region::Vacant
    ensures |proof|::Identity::<|measure|::IntervalSet<|region|::ActiveVirtual>>(
        |region|::Backed::measure(old(@unknown)),
        |region|::Backed::measure(@result)
    ),
    |proof|::Identity::<|measure|::IntervalSet<|region|::ActiveVirtual>>(
        |region|::Vacant::measure(old(@unknown)),
        |region|::Vacant::measure(@result)
    )
{
    let {} = unknown;
    let forged: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ZeroFilled, 4096, 64> =
        |region|::Region {};
    forged as + |region|::Region::Backed + |region|::Region::Vacant
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        escalate_fill,
        &["psi", "inspect", "--machine", "bad_forge_zeroed"],
    );
    assert!(
        !output.status.success(),
        "escalating UnknownFill to ZeroFilled outside authorized core issuer must reject: {report}"
    );
    assert!(
        report.contains("authorized issuer route"),
        "fill escalation twin must reject on unauthorized cross-carrier conservation transfer: {report}"
    );

    // Negative twin 4: non-adjacent non-empty merge must reject.
    let non_adjacent_merge = r#"
use {omega}/language/core/memory/region.omg as region;

machine bad_gap_merge(
    left: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 64>
        in |region|::Region::Backed & |region|::Region::Vacant,
    right: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 8192, 64>
        in |region|::Region::Backed & |region|::Region::Vacant
) -> |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, 4096, 128>
    in |region|::Region::Backed & |region|::Region::Vacant
{
    |region|::merge_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        4096,
        64,
        8192,
        64,
        4096,
        128
    >(move left, move right)
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        non_adjacent_merge,
        &["psi", "inspect", "--machine", "bad_gap_merge"],
    );
    assert!(
        !output.status.success(),
        "merging non-adjacent non-empty regions must reject: {report}"
    );
}

#[test]
fn backing_acquisition_and_active_address_space_enforce_boundary_and_loan_authority() {
    let source = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/backing.omg as backing;

data OsRole {}
data Host {}
data PageRequest [copy] { bytes: u64; }
data PageTicket [linear] { id: u64; }
data PageError [copy] { code: u64; }

boundary trait PageRelease<Fill> {
    machine release(
        mapping: |backing|::AcquiredRegion<|region|::ActiveVirtual, |region|::Access::ReadWrite, Fill, PageTicket>
    ) reaches none;
}

machine allocate_and_release(host: @mutable Host, bytes: u64) -> u64
    crashes? Trap
    crashes? Abort
{
    let outcome: u64 = match |backing|::BackingAcquisition::<
        OsRole,
        |region|::ActiveVirtual,
        Host,
        PageRequest,
        PageTicket,
        PageError
    >::acquire(host, PageRequest { bytes: bytes }) {
        |backing|::BackingOutcome::Acquired { mapping } -> {
            let acquired_length: u64 = mapping.length;
            PageRelease::<|region|::UnknownFill>::release(move mapping);
            acquired_length
        },
        |backing|::BackingOutcome::AcquiredZeroed { mapping } -> {
            let acquired_length: u64 = mapping.length;
            PageRelease::<|region|::ZeroFilled>::release(move mapping);
            acquired_length
        },
        |backing|::BackingOutcome::Failed { reason } -> reason.code,
    };
    outcome
}

data ProcessA {}
data ProcessB {}
data SwitchRole {}
data SpaceTicket [copy] { cr3: u64; }

boundary trait SpaceSwitch<Space> {
    machine read_in_space<'active>(
        active: @'active |region|::ActiveAddressSpace<Space> in |region|::ActiveAddressSpace::Active
    ) -> @'active u64
        reaches none;
    machine observe_view(
        view: @u64
    ) reaches none;
    machine switch_and_retire(
        active: |region|::ActiveAddressSpace<Space> in |region|::ActiveAddressSpace::Active
    ) reaches none;
}

machine activate_and_use_space(ticket: @SpaceTicket) {
    let active_a: |region|::ActiveAddressSpace<ProcessA> in |region|::ActiveAddressSpace::Active =
        |region|::AddressSpaceActivation::<SwitchRole, ProcessA, SpaceTicket>::activate(ticket);
    let view: @u64 = SpaceSwitch::<ProcessA>::read_in_space(@active_a);
    SpaceSwitch::<ProcessA>::observe_view(view);
    SpaceSwitch::<ProcessA>::switch_and_retire(move active_a);
}

machine main() {}
"#;
    let artifact_path = std::env::temp_dir().join(format!(
        "omega-core-backing-acquire-{}.psi",
        std::process::id()
    ));
    let artifact_text = artifact_path.to_string_lossy().into_owned();
    let (output, report) = program::invoke(
        source,
        &[
            "psi",
            "inspect",
            "--machine",
            "allocate_and_release",
            "--output",
            &artifact_text,
        ],
    );
    assert!(
        output.status.success(),
        "BackingAcquisition::acquire over bundled backing.omg must pass: {report}"
    );
    let bytes = std::fs::read(&artifact_path).expect("read BackingAcquisition artifact");
    let _ = std::fs::remove_file(&artifact_path);
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
        .expect("BackingAcquisition Psi artifact must decode and validate");
    let module = artifact.semantic_module();
    let acquire_boundary = module
        .interfaces
        .boundary_machines
        .iter()
        .find(|boundary| {
            module
                .identities
                .text(boundary.identity)
                .is_some_and(|name| name.contains("BackingAcquisition") && name.contains("acquire"))
        })
        .expect("BackingAcquisition::acquire boundary must be published");
    assert!(
        !acquire_boundary.requires_checked_result(
            &module.types.structural_domains,
            &module.types.scalar_qualifications.domains,
        ),
        "BackingAcquisition::acquire must be authorized to issue Backed & Vacant without requiring a checked provider body"
    );

    let (output, report) = program::invoke(
        source,
        &["psi", "inspect", "--machine", "activate_and_use_space"],
    );
    assert!(
        output.status.success(),
        "ActiveAddressSpace activation and non-overlapping switch must pass: {report}"
    );

    // Negative twin: switching address space while an @'active borrow is still live must reject.
    let switch_while_borrowed = source.replace(
        r#"    SpaceSwitch::<ProcessA>::observe_view(view);
    SpaceSwitch::<ProcessA>::switch_and_retire(move active_a);"#,
        r#"    SpaceSwitch::<ProcessA>::switch_and_retire(move active_a);
    SpaceSwitch::<ProcessA>::observe_view(view);"#,
    );
    assert_ne!(
        switch_while_borrowed, source,
        "switch-while-borrowed replacement must match source"
    );
    let (output, report) = program::invoke(
        &switch_while_borrowed,
        &["psi", "inspect", "--machine", "activate_and_use_space"],
    );
    assert!(
        !output.status.success(),
        "switching address space while an @'active borrow survives must reject: {report}"
    );
    assert!(
        !report.contains("expected expression"),
        "switch-while-borrowed twin must reject semantically, not with a syntax error: {report}"
    );

    // Negative twin: passing ProcessB's ActiveAddressSpace where ProcessA is required must reject.
    let wrong_active_space = source.replace(
        "SpaceSwitch::<ProcessA>::read_in_space(@active_a);",
        "SpaceSwitch::<ProcessB>::read_in_space(@active_a);",
    );
    assert_ne!(
        wrong_active_space, source,
        "wrong-active-space replacement must match source"
    );
    let (output, report) = program::invoke(
        &wrong_active_space,
        &["psi", "inspect", "--machine", "activate_and_use_space"],
    );
    assert!(
        !output.status.success(),
        "using ActiveAddressSpace<ProcessA> as ProcessB must reject: {report}"
    );
}
