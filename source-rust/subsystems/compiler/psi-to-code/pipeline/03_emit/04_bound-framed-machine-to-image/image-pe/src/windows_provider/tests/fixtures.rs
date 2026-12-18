// Includes the pre-encoded x86-64 helper export byte fixtures for `windows_provider` tests.

include!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../tests/fixtures/windows-internet-provider/exports.rs"
));
