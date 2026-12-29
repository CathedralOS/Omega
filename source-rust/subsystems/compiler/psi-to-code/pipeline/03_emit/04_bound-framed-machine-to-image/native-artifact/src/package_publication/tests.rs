// Unit tests for macOS `.app` package staging, deterministic publication receipts, and rejection of tampered or disturbed bundle trees.

use super::*;
use crate::publication::executable_container_digest;
use std::fs;
use std::fs::read;
use std::process::id;
use std::sync::atomic::{AtomicU64, Ordering};

static SEQUENCE: AtomicU64 = AtomicU64::new(0);

struct PublicationDirectory(PathBuf);

impl PublicationDirectory {
    fn new() -> Self {
        let sequence = SEQUENCE.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("omega-package-publication-{}-{sequence}", id()));
        fs::create_dir(&path).expect("create package publication test directory");
        Self(path)
    }
}

impl Drop for PublicationDirectory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn signed_executable_for(
    target: target::NativeTarget,
    text: Vec<u8>,
    identifier: &str,
) -> image::ImageBytes {
    let size = text.len();
    let mut image = image::FinalImage::with_capacity(
        target,
        image::FinalImageMemory {
            text,
            ..Default::default()
        },
        image::FinalImageSymbolHandle::invalid(),
        1,
        0,
        0,
    );
    image.symbol_table.entry_symbol = image.symbol_table.symbols.insert(image::FinalImageSymbol {
        name: "entry".into(),
        section: image::FinalImageSection::Text,
        size,
        kind: native_object::SymbolKind::Function,
        ..Default::default()
    });
    image_macho::emit_macho_program_for_platform(
        image,
        Some(identifier),
        0,
        target::MachoPlatform::Macos,
    )
    .expect("emit signed fixture")
    .bytes
}

fn signed_executable(identifier: &str) -> image::ImageBytes {
    signed_executable_for(
        target::NativeTarget::macos_arm64(),
        0xd65f_03c0u32.to_le_bytes().to_vec(),
        identifier,
    )
}

#[test]
fn package_publication_is_deterministic_and_binds_the_signed_identifier() {
    for (target, ret_instruction) in [
        (
            target::NativeTarget::macos_arm64(),
            0xd65f_03c0u32.to_le_bytes().to_vec(),
        ),
        (target::NativeTarget::macos_x64(), vec![0xc3]),
    ] {
        let directory = PublicationDirectory::new();
        let identifier = target::ApplicationIdentifier::new(b"org.omega.window-test").unwrap();
        let executable =
            signed_executable_for(target, ret_instruction.clone(), identifier.as_str());
        let digest = executable_container_digest(&executable);
        let publish = || {
            publish_apple_application_package(
                target::MachoPlatform::Macos,
                &directory.0,
                "window_test",
                &identifier,
                signed_executable_for(target, ret_instruction.clone(), identifier.as_str()),
                digest,
            )
            .unwrap()
        };
        let first = publish();
        assert_eq!(
            first.inner_executable_path().unwrap(),
            directory
                .0
                .join("window_test.app/Contents/MacOS/window_test")
        );
        assert_eq!(
            read(first.inner_executable_path().unwrap()).unwrap(),
            executable.as_slice()
        );
        let plist_path = first.package_root().join("Contents/Info.plist");
        let first_plist = read(&plist_path).unwrap();
        assert_eq!(plist_identifier(&first_plist), Some(identifier.as_str()));
        assert_eq!(first.components().len(), 2);
        assert!(
            !directory.0.join("window_test").exists(),
            "no redundant flat output"
        );
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                fs::metadata(first.inner_executable_path().unwrap())
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o777,
                0o755
            );
        }
        assert_eq!(publish(), first);
        assert_eq!(read(plist_path).unwrap(), first_plist);
        assert!(first.has_consistent_package_evidence());
        let mut changed = first.clone();
        changed.application_identifier = target::ApplicationIdentifier::new(b"org.other").unwrap();
        assert!(
            !changed.has_consistent_package_evidence(),
            "a changed identifier must fail the receipt replay"
        );
        let mut changed = first.clone();
        changed.components.reverse();
        assert!(
            !changed.has_consistent_package_evidence(),
            "reordered members must fail the receipt replay"
        );
        let mut changed = first.clone();
        changed.package_root = directory.0.join("different.app").into();
        assert!(
            !changed.has_consistent_package_evidence(),
            "a changed package root must fail the receipt replay"
        );
        let mut changed = first;
        changed.executable_byte_count += 1;
        assert!(
            !changed.has_consistent_package_evidence(),
            "an executable byte count that disagrees with its member must fail the replay"
        );
    }
}

#[test]
fn invalid_identity_paths_and_staging_leave_the_previous_package_untouched() {
    let directory = PublicationDirectory::new();
    let identifier = target::ApplicationIdentifier::new(b"org.omega.window-test").unwrap();
    let executable = signed_executable(identifier.as_str());
    let digest = executable_container_digest(&executable);
    let previous = directory.0.join("window_test.app");
    fs::create_dir(&previous).unwrap();
    fs::write(previous.join("previous"), b"retained").unwrap();
    let wrong_identifier = target::ApplicationIdentifier::new(b"org.other").unwrap();
    assert!(
        publish_apple_application_package(
            target::MachoPlatform::Macos,
            &directory.0,
            "window_test",
            &identifier,
            signed_executable(identifier.as_str()),
            executable_container_digest(b"different bytes"),
        )
        .is_err()
    );
    assert!(
        publish_apple_application_package(
            target::MachoPlatform::Macos,
            &directory.0,
            "window_test",
            &wrong_identifier,
            signed_executable(identifier.as_str()),
            digest,
        )
        .is_err()
    );
    for name in [
        "",
        "../window_test",
        "/window_test",
        "bad&name",
        "bad\\name",
    ] {
        assert!(
            publish_apple_application_package(
                target::MachoPlatform::Macos,
                &directory.0,
                name,
                &identifier,
                signed_executable(identifier.as_str()),
                digest,
            )
            .is_err(),
            "{name}"
        );
    }
    assert_eq!(read(previous.join("previous")).unwrap(), b"retained");
    assert_eq!(
        fs::read_dir(&directory.0).unwrap().count(),
        1,
        "failed staging leaves no temporary package"
    );
}

fn publication_rejects_disturbed_tree(stage: bool, disturb: &impl Fn(&Path)) {
    let directory = PublicationDirectory::new();
    let identifier = target::ApplicationIdentifier::new(b"org.omega.window-test").unwrap();
    let executable = signed_executable(identifier.as_str());
    let digest = executable_container_digest(&executable);
    let result = if stage {
        publish_package_with_observers(
            target::MachoPlatform::Macos,
            &directory.0,
            "window_test",
            &identifier,
            executable,
            digest,
            PublicationObservers {
                after_staging: disturb,
                after_installation: |_: &Path| {},
            },
        )
    } else {
        publish_package_with_observers(
            target::MachoPlatform::Macos,
            &directory.0,
            "window_test",
            &identifier,
            executable,
            digest,
            PublicationObservers {
                after_staging: |_: &Path| {},
                after_installation: disturb,
            },
        )
    };
    assert!(result.is_err(), "a disturbed package tree must reject");
    assert_eq!(
        fs::read_dir(&directory.0).unwrap().count(),
        0,
        "a refused package leaves no staged or installed tree"
    );
}

#[test]
fn package_publication_rejects_an_extra_empty_directory_in_the_staged_tree() {
    for extra in ["Contents/Resources", "Extra", "Contents/MacOS/Extra"] {
        publication_rejects_disturbed_tree(true, &|root| {
            fs::create_dir_all(root.join(extra)).unwrap();
        });
    }
}

#[test]
fn package_publication_rejects_an_extra_empty_directory_in_the_installed_tree() {
    for extra in ["Contents/Resources", "Extra", "Contents/MacOS/Extra"] {
        publication_rejects_disturbed_tree(false, &|root| {
            fs::create_dir_all(root.join(extra)).unwrap();
        });
    }
}

#[test]
fn package_publication_rejects_an_extra_file_in_either_tree() {
    for stage in [true, false] {
        publication_rejects_disturbed_tree(stage, &|root| {
            fs::write(root.join("Contents/PkgInfo"), b"APPL????").unwrap();
        });
    }
}

#[cfg(unix)]
#[test]
fn package_publication_rejects_an_extra_symlink_in_either_tree() {
    for stage in [true, false] {
        publication_rejects_disturbed_tree(stage, &|root| {
            std::os::unix::fs::symlink("MacOS", root.join("Contents/Resources")).unwrap();
        });
    }
}

#[test]
fn receipt_evidence_rejects_invalid_application_names() {
    let identifier = target::ApplicationIdentifier::new(b"org.omega.window-test").unwrap();
    let executable = signed_executable(identifier.as_str());
    let container_digest = executable_container_digest(&executable);
    let plist_digest = package_component_digest(b"<plist/>");
    let executable_digest = package_component_digest(&executable);

    let receipt_for = |name: &str| {
        let components = vec![
            PackagePublicationComponent {
                relative_path: Path::new("Contents").join("Info.plist").into(),
                byte_count: 8,
                digest: plist_digest,
            },
            PackagePublicationComponent {
                relative_path: Path::new("Contents").join("MacOS").join(name).into(),
                byte_count: executable.len(),
                digest: executable_digest,
            },
        ];
        NativePackagePublicationReceipt::new(
            Path::new("/tmp").join(format!("{name}.app")),
            name.to_owned(),
            identifier.clone(),
            container_digest,
            executable.len(),
            components,
        )
    };

    assert!(
        receipt_for("window_test").has_consistent_package_evidence(),
        "a receipt with a valid local ASCII application name must pass replay"
    );
    for invalid in [
        "",
        "../window_test",
        "/window_test",
        "bad&name",
        "bad\\name",
    ] {
        assert!(
            !receipt_for(invalid).has_consistent_package_evidence(),
            "a receipt with invalid application name {invalid:?} must fail replay"
        );
    }
}

#[test]
fn ios_and_simulator_package_publication_emits_flat_bundle_with_supported_platform() {
    for (platform, expected_platform) in [
        (target::MachoPlatform::Ios, "iPhoneOS"),
        (target::MachoPlatform::IosSimulator, "iPhoneSimulator"),
    ] {
        let directory = PublicationDirectory::new();
        let identifier = target::ApplicationIdentifier::new(b"org.omega.ios-smoke").unwrap();
        let executable = signed_executable(identifier.as_str());
        let digest = executable_container_digest(&executable);
        let receipt = publish_apple_application_package(
            platform,
            &directory.0,
            "ios_smoke",
            &identifier,
            executable,
            digest,
        )
        .expect("iOS package publication should succeed");
        assert!(receipt.has_consistent_package_evidence());
        assert_eq!(
            receipt.inner_executable_path().as_deref(),
            Some(
                directory
                    .0
                    .join("ios_smoke.app")
                    .join("ios_smoke")
                    .as_path()
            )
        );
        let plist =
            String::from_utf8(read(directory.0.join("ios_smoke.app").join("Info.plist")).unwrap())
                .unwrap();
        assert!(plist.contains(&format!("<string>{expected_platform}</string>")));
        assert!(plist.contains("<key>LSRequiresIPhoneOS</key>"));
        assert!(plist.contains("<string>org.omega.ios-smoke</string>"));
    }
}
