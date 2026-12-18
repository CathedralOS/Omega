// Unit and Windows loader tests verifying the emitted `omega_host.dll` internet provider container.

use super::emit_windows_internet_provider;
use machine_code::{EncodedAuxiliaryExport, WindowsInternetProviderCode};

mod fixtures;
const EXPECTED_IMAGE: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../tests/fixtures/windows-internet-provider/expected.pe"
));

fn windows_internet_provider_dll() -> Vec<u8> {
    // The PE writer consumes only the bytes. The encoder test checks the
    // effects of these same exports against the independent decoder.
    let export = |bytes: &[u8]| EncodedAuxiliaryExport {
        bytes: bytes.to_vec(),
        effects: calling_conventions::StateEffectsEvidence::empty(),
    };
    emit_windows_internet_provider(&WindowsInternetProviderCode {
        make_address: export(fixtures::INET_MAKEADDR),
        local_address: export(fixtures::INET_LNAOF),
    })
}

fn image_imports_windows_internet_provider(image: &[u8]) -> bool {
    image
        .windows(b"omega_host.dll".len())
        .any(|row| row == b"omega_host.dll")
}
#[test]
fn complete_container_matches_the_previous_provider() {
    assert_eq!(windows_internet_provider_dll(), EXPECTED_IMAGE);
}
#[cfg(windows)]
use runtime_abi::HostInternetAddress;

#[test]
fn provider_image_names_its_library_and_exports() {
    let image = windows_internet_provider_dll();
    assert!(image_imports_windows_internet_provider(&image));
    assert!(
        image
            .windows(b"inet_makeaddr\0".len())
            .any(|window| window == b"inet_makeaddr\0")
    );
    assert!(
        image
            .windows(b"inet_lnaof\0".len())
            .any(|window| window == b"inet_lnaof\0")
    );
    assert_eq!(&image[0..2], b"MZ");
}

#[cfg(windows)]
#[test]
fn loaded_provider_matches_the_classful_definition() {
    let plan = entry_planning::test_support::windows_internet::plan_windows_internet_provider();
    let code = placement::encoding::test_support::encode_windows_internet_provider(plan).unwrap();
    let image = emit_windows_internet_provider(&code);
    assert_eq!(image, EXPECTED_IMAGE);
    let path = std::env::temp_dir().join(format!("omega_host_provider_{}.dll", std::process::id()));
    std::fs::write(&path, &image).unwrap();
    let observed = call_loaded(&path).expect("omega_host.dll loaded");
    let _ = std::fs::remove_file(&path);
    for (network, host, made, local) in observed {
        let expected = HostInternetAddress::make(network, host).unwrap();
        let local_expected = expected.host_number().unwrap();
        let stored: u32 = unsafe { std::mem::transmute(expected) };
        assert_eq!(made, stored);
        assert_eq!(local, local_expected);
    }
}

#[cfg(windows)]
fn call_loaded(path: &std::path::Path) -> Result<Vec<(u32, u32, u32, u32)>, String> {
    unsafe extern "system" {
        fn LoadLibraryA(name: *const u8) -> *mut core::ffi::c_void;
        fn GetProcAddress(
            module: *mut core::ffi::c_void,
            name: *const u8,
        ) -> *mut core::ffi::c_void;
        fn FreeLibrary(module: *mut core::ffi::c_void) -> i32;
    }
    let mut file = path.to_string_lossy().into_owned();
    file.push('\0');
    let module = unsafe { LoadLibraryA(file.as_ptr()) };
    if module.is_null() {
        return Err("LoadLibrary failed".to_owned());
    }
    let make = unsafe { GetProcAddress(module, c"inet_makeaddr".as_ptr().cast()) };
    let host = unsafe { GetProcAddress(module, c"inet_lnaof".as_ptr().cast()) };
    if make.is_null() || host.is_null() {
        unsafe { FreeLibrary(module) };
        return Err("export missing".to_owned());
    }
    let make: unsafe extern "C" fn(u32, u32) -> u32 = unsafe { std::mem::transmute(make) };
    let host: unsafe extern "C" fn(u32) -> u32 = unsafe { std::mem::transmute(host) };
    let pairs = [(10u32, 66051u32), (44048, 513), (10, 1027), (200, 3)]
        .into_iter()
        .map(|(network, host_number)| {
            let made = unsafe { make(network, host_number) };
            let local = unsafe { host(made) };
            (network, host_number, made, local)
        })
        .collect();
    unsafe { FreeLibrary(module) };
    Ok(pairs)
}
