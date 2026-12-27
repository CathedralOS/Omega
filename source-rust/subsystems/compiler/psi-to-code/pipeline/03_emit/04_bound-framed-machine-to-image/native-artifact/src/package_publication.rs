// We stage, validate, install, and replay macOS `.app` application bundles
// (`publish_macos_application_package`) and issue self-verifying
// `NativePackagePublicationReceipt` records. Before touching the destination
// bundle, we verify the executable's container digest and Mach-O `CodeDirectory`
// identifier, stage the exact two-file tree (`Contents/Info.plist` and
// `Contents/MacOS/<name>`) into a PID-tagged temporary sibling directory, replay
// every written file and directory entry, atomically swap the staged tree into
// `<name>.app`, mark the executable bit, and replay the installed tree again.
// Any failure removes the temporary or newly installed tree so a broken bundle
// never survives on disk.

// We only publish the minimal two-member macOS `.app` contract (`Info.plist`
// and `Contents/MacOS/<name>`) and reject any extra files, empty directories,
// or symlinks in either the staged or installed tree. Richer bundle layouts
// (resources, frameworks, or notarized archives) are intentionally outside this
// publisher.

// Unit tests live in `package_publication/tests.rs` and hook into staging and
// installation via `PublicationObservers`.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::ExecutableContainerDigest;
use crate::digest_encoder::DomainDigestEncoder;
use crate::publication;
use crate::{NativePackageEvidenceDigest, PackageComponentDigest};

use std::process::id;

fn package_component_digest(bytes: &[u8]) -> PackageComponentDigest {
    PackageComponentDigest::from_digest(DomainDigestEncoder::content(
        b"omega.published-package-component.blake3.v1\0",
        bytes,
    ))
}

fn native_package_evidence_digest(
    package_root: &Path,
    application_name: &str,
    application_identifier: &target::ApplicationIdentifier,
    executable_container_digest: ExecutableContainerDigest,
    components: &[PackagePublicationComponent],
) -> NativePackageEvidenceDigest {
    let mut digest = DomainDigestEncoder::new(b"omega.native-package-evidence.blake3.v1\0");
    let root = package_root.as_os_str().as_encoded_bytes();
    digest.u64(root.len() as u64);
    digest.raw(root);
    digest.u64(application_name.len() as u64);
    digest.raw(application_name.as_bytes());
    let identifier = application_identifier.as_str().as_bytes();
    digest.u64(identifier.len() as u64);
    digest.raw(identifier);
    digest.raw(executable_container_digest.as_bytes());
    digest.u64(components.len() as u64);
    for component in components {
        let relative = component.relative_path.as_os_str().as_encoded_bytes();
        digest.u64(relative.len() as u64);
        digest.raw(relative);
        digest.u64(component.byte_count as u64);
        digest.raw(component.digest.as_bytes());
    }
    NativePackageEvidenceDigest::from_digest(digest.finish())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePublicationComponent {
    relative_path: Arc<Path>,
    byte_count: usize,
    digest: PackageComponentDigest,
}

impl PackagePublicationComponent {
    pub fn relative_path(&self) -> &Path {
        &self.relative_path
    }

    pub const fn byte_count(&self) -> usize {
        self.byte_count
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativePackagePublicationReceipt {
    package_root: Arc<Path>,    // Must end in `<application_name>.app`.
    application_name: Arc<str>, // Local ASCII `[A-Za-z0-9_-]+`; prevents path traversal and XML escaping hazards in `Info.plist`.
    application_identifier: target::ApplicationIdentifier, // Must match both `CFBundleIdentifier` in `Info.plist` and the Mach-O `CodeDirectory` identifier.
    executable_container_digest: ExecutableContainerDigest,
    executable_byte_count: usize, // Must equal `components[1].byte_count`.
    components: Vec<PackagePublicationComponent>, // Exact two-element contract order: `[Contents/Info.plist, Contents/MacOS/<application_name>]`.
    package_evidence_digest: NativePackageEvidenceDigest,
}

impl NativePackagePublicationReceipt {
    pub fn new(
        package_root: impl Into<Arc<Path>>,
        application_name: impl Into<Arc<str>>,
        application_identifier: target::ApplicationIdentifier,
        executable_container_digest: ExecutableContainerDigest,
        executable_byte_count: usize,
        components: Vec<PackagePublicationComponent>,
    ) -> Self {
        let package_root = package_root.into();
        let application_name = application_name.into();
        let package_evidence_digest = native_package_evidence_digest(
            &package_root,
            &application_name,
            &application_identifier,
            executable_container_digest,
            &components,
        );
        Self {
            package_root,
            application_name,
            application_identifier,
            executable_container_digest,
            executable_byte_count,
            components,
            package_evidence_digest,
        }
    }

    pub fn package_root(&self) -> &Path {
        &self.package_root
    }

    pub fn application_name(&self) -> &str {
        &self.application_name
    }

    pub const fn application_identifier(&self) -> &target::ApplicationIdentifier {
        &self.application_identifier
    }

    pub const fn executable_container_digest(&self) -> ExecutableContainerDigest {
        self.executable_container_digest
    }

    pub const fn executable_byte_count(&self) -> usize {
        self.executable_byte_count
    }

    pub fn components(&self) -> &[PackagePublicationComponent] {
        &self.components
    }

    pub const fn package_evidence_digest(&self) -> NativePackageEvidenceDigest {
        self.package_evidence_digest
    }

    pub(crate) fn executable_component(&self) -> Option<&PackagePublicationComponent> {
        let macos_expected = Path::new("Contents")
            .join("MacOS")
            .join(self.application_name.as_ref());
        let ios_expected = PathBuf::from(self.application_name.as_ref());
        let mut matching = self.components.iter().filter(|component| {
            component.relative_path.as_ref() == macos_expected.as_path()
                || component.relative_path.as_ref() == ios_expected.as_path()
        });
        let component = matching.next()?;
        matching.next().is_none().then_some(component)
    }

    pub fn has_consistent_package_evidence(&self) -> bool {
        if !is_valid_application_name(&self.application_name) {
            return false;
        }
        let macos_members = [
            Path::new("Contents").join("Info.plist"),
            Path::new("Contents")
                .join("MacOS")
                .join(self.application_name.as_ref()),
        ];
        let ios_members = [
            PathBuf::from("Info.plist"),
            PathBuf::from(self.application_name.as_ref()),
        ];
        let matches_layout = |contract_members: &[PathBuf; 2]| {
            self.components.len() == contract_members.len()
                && self
                    .components
                    .iter()
                    .zip(contract_members)
                    .all(|(component, expected)| {
                        component.relative_path.as_ref() == expected.as_path()
                    })
        };
        let members_match = matches_layout(&macos_members) || matches_layout(&ios_members);
        let root_matches = self
            .package_root
            .file_name()
            .and_then(|file_name| file_name.to_str())
            .and_then(|file_name| file_name.strip_suffix(".app"))
            == Some(self.application_name.as_ref());
        let executable_matches =
            members_match && self.components[1].byte_count == self.executable_byte_count;
        members_match
            && root_matches
            && executable_matches
            && self.package_evidence_digest
                == native_package_evidence_digest(
                    &self.package_root,
                    &self.application_name,
                    &self.application_identifier,
                    self.executable_container_digest,
                    &self.components,
                )
    }

    pub fn binds_executable(&self, executable: &crate::ExecutablePublicationReceipt) -> bool {
        self.has_consistent_package_evidence()
            && self.inner_executable_path().as_deref() == Some(executable.output_path())
            && self.executable_container_digest == executable.container_digest()
            && self.executable_byte_count == executable.container_byte_count()
    }

    pub fn inner_executable_path(&self) -> Option<PathBuf> {
        self.executable_component()
            .map(|component| self.package_root.join(component.relative_path()))
    }
}

fn info_plist_bytes(
    platform: target::MachoPlatform,
    application_name: &str,
    identifier: &str,
) -> Vec<u8> {
    if let Some(supported_platform) = platform.ios_supported_platform_name() {
        format!(
            "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n\
             <!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n\
             <plist version=\"1.0\">\n\
             <dict>\n\
             \t<key>CFBundleExecutable</key>\n\
             \t<string>{application_name}</string>\n\
             \t<key>CFBundleIdentifier</key>\n\
             \t<string>{identifier}</string>\n\
             \t<key>CFBundleInfoDictionaryVersion</key>\n\
             \t<string>6.0</string>\n\
             \t<key>CFBundleName</key>\n\
             \t<string>{application_name}</string>\n\
             \t<key>CFBundlePackageType</key>\n\
             \t<string>APPL</string>\n\
             \t<key>CFBundleShortVersionString</key>\n\
             \t<string>1.0</string>\n\
             \t<key>CFBundleSupportedPlatforms</key>\n\
             \t<array>\n\
             \t\t<string>{supported_platform}</string>\n\
             \t</array>\n\
             \t<key>CFBundleVersion</key>\n\
             \t<string>1</string>\n\
             \t<key>LSRequiresIPhoneOS</key>\n\
             \t<true/>\n\
             \t<key>MinimumOSVersion</key>\n\
             \t<string>17.0</string>\n\
             </dict>\n\
             </plist>\n"
        )
        .into_bytes()
    } else {
        format!(
            "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n\
             <!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n\
             <plist version=\"1.0\">\n\
             <dict>\n\
             \t<key>CFBundleExecutable</key>\n\
             \t<string>{application_name}</string>\n\
             \t<key>CFBundleIdentifier</key>\n\
             \t<string>{identifier}</string>\n\
             \t<key>CFBundleName</key>\n\
             \t<string>{application_name}</string>\n\
             \t<key>CFBundlePackageType</key>\n\
             \t<string>APPL</string>\n\
             </dict>\n\
             </plist>\n"
        )
        .into_bytes()
    }
}

fn plist_identifier(plist: &[u8]) -> Option<&str> {
    let text = std::str::from_utf8(plist).ok()?;
    let value = text
        .split_once("<key>CFBundleIdentifier</key>\n\t<string>")?
        .1;
    value.split_once("</string>").map(|(value, _)| value)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum PackageEntryKind {
    Directory,
    RegularFile,
    Other,
}

fn package_tree_entries(root: &Path) -> Result<Vec<(PathBuf, PackageEntryKind)>, String> {
    let mut entries_found = Vec::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(directory) = pending.pop() {
        let entries = std::fs::read_dir(&directory)
            .map_err(|error| format!("failed to read {}: {error}", directory.display()))?;
        for entry in entries {
            let entry = entry
                .map_err(|error| format!("failed to read {}: {error}", directory.display()))?;
            let file_type = entry.file_type().map_err(|error| {
                format!("failed to inspect {}: {error}", entry.path().display())
            })?;
            let kind = if file_type.is_dir() {
                pending.push(entry.path());
                PackageEntryKind::Directory
            } else if file_type.is_file() {
                PackageEntryKind::RegularFile
            } else {
                PackageEntryKind::Other
            };
            let relative = entry
                .path()
                .strip_prefix(root)
                .expect("walked entry is inside the package root")
                .to_path_buf();
            entries_found.push((relative, kind));
        }
    }
    entries_found.sort();
    Ok(entries_found)
}

fn expected_package_tree(
    members: &[PackagePublicationComponent],
) -> Vec<(PathBuf, PackageEntryKind)> {
    let mut entries = Vec::new();
    for member in members {
        let relative = member.relative_path().to_owned();
        entries.push((relative.clone(), PackageEntryKind::RegularFile));
        for ancestor in relative.ancestors().skip(1) {
            if ancestor.as_os_str().is_empty() {
                continue;
            }
            entries.push((ancestor.to_path_buf(), PackageEntryKind::Directory));
        }
    }
    entries.sort();
    entries.dedup();
    entries
}

pub fn apple_executable_leaf(platform: target::MachoPlatform, name: &str) -> PathBuf {
    if platform.is_ios() {
        PathBuf::from(name)
    } else {
        Path::new("Contents").join("MacOS").join(name)
    }
}

pub fn publish_macos_application_package(
    build_dir: &Path,
    application_name: &str,
    application_identifier: &target::ApplicationIdentifier,
    executable_bytes: image::ImageBytes,
    executable_container_digest: ExecutableContainerDigest,
) -> Result<NativePackagePublicationReceipt, String> {
    publish_apple_application_package(
        target::MachoPlatform::Macos,
        build_dir,
        application_name,
        application_identifier,
        executable_bytes,
        executable_container_digest,
    )
}

pub fn publish_apple_application_package(
    platform: target::MachoPlatform,
    build_dir: &Path,
    application_name: &str,
    application_identifier: &target::ApplicationIdentifier,
    executable_bytes: image::ImageBytes,
    executable_container_digest: ExecutableContainerDigest,
) -> Result<NativePackagePublicationReceipt, String> {
    publish_package_with_observers(
        platform,
        build_dir,
        application_name,
        application_identifier,
        executable_bytes,
        executable_container_digest,
        PublicationObservers::none(),
    )
}

struct PublicationObservers<S, I> {
    after_staging: S,
    after_installation: I,
}

impl PublicationObservers<fn(&Path), fn(&Path)> {
    fn none() -> Self {
        Self {
            after_staging: |_| {},
            after_installation: |_| {},
        }
    }
}

fn is_valid_application_name(application_name: &str) -> bool {
    !application_name.is_empty()
        && application_name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-'))
}

fn publish_package_with_observers(
    platform: target::MachoPlatform,
    build_dir: &Path,
    application_name: &str,
    application_identifier: &target::ApplicationIdentifier,
    executable_bytes: image::ImageBytes,
    executable_container_digest: ExecutableContainerDigest,
    observers: PublicationObservers<impl Fn(&Path), impl Fn(&Path)>,
) -> Result<NativePackagePublicationReceipt, String> {
    if publication::executable_container_digest(&executable_bytes) != executable_container_digest {
        return Err(
            "macOS package executable bytes do not match the container commitment".to_owned(),
        );
    }
    if !is_valid_application_name(application_name) {
        return Err("macOS package publication requires a local ASCII application name".to_owned());
    }
    let encoded_identifier =
        image_macho::code_signature_identifier(&executable_bytes).ok_or_else(|| {
            "macOS package publication requires a signed executable CodeDirectory".to_owned()
        })?;
    if encoded_identifier != application_identifier.as_str() {
        return Err(
            "macOS package publication found an executable CodeDirectory identifier that differs from the retained build identifier"
                .to_owned(),
        );
    }
    let plist = info_plist_bytes(platform, application_name, application_identifier.as_str());
    let plist_leaf = if platform.is_ios() {
        PathBuf::from("Info.plist")
    } else {
        Path::new("Contents").join("Info.plist")
    };
    let executable_leaf = apple_executable_leaf(platform, application_name);
    let byte_count = executable_bytes.len();
    let components = vec![
        PackagePublicationComponent {
            relative_path: Arc::from(plist_leaf.as_path()),
            byte_count: plist.len(),
            digest: package_component_digest(&plist),
        },
        PackagePublicationComponent {
            relative_path: Arc::from(executable_leaf.as_path()),
            byte_count,
            digest: package_component_digest(&executable_bytes),
        },
    ];
    let expected_shape = expected_package_tree(&components);
    let commitment = executable_bytes.commitment();
    let app_root = build_dir.join(format!("{application_name}.app"));
    let staged = build_dir.join(format!(".{application_name}.app.{}.tmp", id()));
    let _ = std::fs::remove_dir_all(&staged);
    let stage_result = (|| -> Result<(), String> {
        let destination = staged.join(&executable_leaf);
        let parent = destination
            .parent()
            .ok_or("package member has no parent directory")?;
        std::fs::create_dir_all(parent)
            .map_err(|error| format!("failed to stage {}: {error}", parent.display()))?;
        let plist_path = staged.join(&plist_leaf);
        std::fs::write(&plist_path, &plist)
            .map_err(|error| format!("failed to stage {}: {error}", plist_path.display()))?;
        if std::fs::read(&plist_path).map_err(|error| error.to_string())? != plist {
            return Err("staged package member failed exact replay".into());
        }
        executable_bytes.install(&destination, true)?;
        (observers.after_staging)(&staged);
        if package_tree_entries(&staged)? != expected_shape {
            return Err("staged macOS package shape is not the exact contract tree".to_owned());
        }
        Ok(())
    })();
    if let Err(error) = stage_result {
        let _ = std::fs::remove_dir_all(&staged);
        return Err(error);
    }
    if app_root.exists() {
        std::fs::remove_dir_all(&app_root)
            .map_err(|error| format!("failed to replace {}: {error}", app_root.display()))?;
    }
    if let Err(error) = std::fs::rename(&staged, &app_root) {
        let _ = std::fs::remove_dir_all(&staged);
        return Err(format!("failed to publish {}: {error}", app_root.display()));
    }
    (observers.after_installation)(&app_root);
    let installed_result = (|| -> Result<(), String> {
        if package_tree_entries(&app_root)? != expected_shape {
            return Err("installed macOS package shape is not the exact contract tree".to_owned());
        }
        let installed_plist = std::fs::read(app_root.join(&plist_leaf)).map_err(|error| {
            format!(
                "failed to replay {}: {error}",
                app_root.join(&plist_leaf).display()
            )
        })?;
        if installed_plist != plist {
            return Err("installed package member failed exact replay".to_owned());
        }
        // The signed identifier was checked on these exact bytes before staging.
        commitment.verify(&app_root.join(&executable_leaf))?;
        let plist_identifier = plist_identifier(&installed_plist)
            .ok_or_else(|| "installed Info.plist carries no CFBundleIdentifier".to_owned())?;
        if plist_identifier != application_identifier.as_str() {
            return Err(
                "installed package identifier disagrees across plist, retained identity, and executable signature"
                    .to_owned(),
            );
        }
        Ok(())
    })();
    if let Err(error) = installed_result {
        let _ = std::fs::remove_dir_all(&app_root);
        return Err(error);
    }
    Ok(NativePackagePublicationReceipt::new(
        app_root,
        application_name,
        application_identifier.clone(),
        executable_container_digest,
        byte_count,
        components,
    ))
}

#[cfg(test)]
mod tests;
