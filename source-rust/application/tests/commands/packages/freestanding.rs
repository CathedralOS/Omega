// Verifies that a UEFI package can depend on the bundled `allocation` package, retain custody of carved extents, and reject callers that drop the required length contract without modifying `omega.lock`.
use super::project;

#[test]
fn uefi_package_can_partition_backing_with_the_bundled_bump_strategy() {
    let directory = project::stage(
        "bundled-bump",
        &[
            (
                "build.omg",
                r#"machine build(plan: @mutable BuildPlan) {
                    plan.product = BuildProduct::Package { name: "allocator_consumer" };
                    _ = Build::dependency(plan, Source::Bundled { name: "allocation" });
                }"#,
            ),
            (
                "allocator.omg",
                r#"use {allocation}/bump/bump.omg as bump;
                use {omega}/language/core/memory/extent.omg as range;
                public data Partition {
                    issued: |range|::Extent in |range|::Extent::Granted & |range|::Extent::Vacant;
                    strategy: |bump|::Bump;
                }
                public machine carve(whole: |range|::Extent in |range|::Extent::Granted & |range|::Extent::Vacant, size: u64) -> Partition
                requires size <= whole.length
                {
                    let available: u64 = whole.length;
                    mutable state: |bump|::Bump = |bump|::open(whole);
                    let piece: |range|::Extent in |range|::Extent::Granted & |range|::Extent::Vacant =
                        |bump|::allocate(@mutable state, size, available);
                    Partition { issued: piece, strategy: state }
                }"#,
            ),
        ],
    );
    let update = ["packages", "update", "--offline", "--target", "uefi_x86_64"];
    let (accepted, diagnostic) = project::status(&project::omega(directory.path(), &update));
    assert!(accepted, "{diagnostic}");
    let lock = directory.path().join("omega.lock");
    let accepted_lock = std::fs::read(&lock).unwrap();

    assert!(!String::from_utf8_lossy(&accepted_lock).contains("name \"system\""));

    let source = directory.path().join("allocator.omg");
    let unbounded = std::fs::read_to_string(&source)
        .unwrap()
        .replace("requires size <= whole.length", "");
    std::fs::write(source, unbounded).unwrap();
    let (accepted, diagnostic) = project::status(&project::omega(directory.path(), &update));
    assert!(!accepted);
    assert!(
        diagnostic.contains("cannot prove requires contract for call allocate from carve"),
        "{diagnostic}"
    );
    assert_eq!(std::fs::read(lock).unwrap(), accepted_lock);
}

#[test]
fn freestanding_hardware_reviews_both_simd_layers_without_system() {
    let directory = project::stage(
        "freestanding-hardware",
        &[
            (
                "build.omg",
                r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "kernel_consumer" };
    _ = Build::dependency(builder, Source::Bundled { name: "hardware" });
}"#,
            ),
            (
                "main.omg",
                r#"use {hardware}/x86_64/sse2.omg;
use {hardware}/x86_64/x86_64.omg as reg;
use {hardware}/simd/simd.omg;
use {hardware}/simd/u8x16.omg;
public machine vector_add(left: @|reg|::M128i, right: @|reg|::M128i) -> |reg|::M128i {
    |sse2|::mm_add_epi8(left, right)
}
public machine lane_add(left: @|simd|::Lanes<u8, 16>, right: @|simd|::Lanes<u8, 16>) -> |simd|::Lanes<u8, 16> {
    |u8x16|::wrapping_add(left,right)
}"#,
            ),
        ],
    );
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "uefi_x86_64",
        "--target",
        "linux_arm64",
    ];
    let (accepted, diagnostic) = project::status(&project::omega(directory.path(), &update));
    assert!(accepted, "{diagnostic}");
    let lock = std::fs::read_to_string(directory.path().join("omega.lock")).unwrap();
    assert!(lock.contains("name \"hardware\""));
    assert!(!lock.contains("name \"system\""));
}
