// Verifies that a UEFI package can depend on the bundled `allocation_bump` strategy, retain custody of carved extents, and reject callers that drop the required length contract without modifying `omega.lock`.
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
                    _ = Build::dependency(plan, Source::Bundled { name: "allocation_bump" });
                }"#,
            ),
            (
                "allocator.omg",
                r#"use {allocation_bump}/bump/bump.omg as bump;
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
