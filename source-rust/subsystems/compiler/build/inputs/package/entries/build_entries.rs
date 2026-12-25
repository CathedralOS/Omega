// Tracks the entered Build declaration files and content commitments belonging
// to a package's captured source acquisition.
use build_consent::source_acquisition::capture::CapturedSourceTree;
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use source_admission::{RetainedDeclaration, SourceOrigin};
use source_text::Span;
use std::path::Path;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PackageBuildEntries {
    // Package-relative source, byte commitment, and declaration name span (sorted by name).
    files: Vec<(Box<str>, ([u8; 32], Span))>,
}

impl Record for PackageBuildEntries {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            output.sequence(self.files.len())?;
            for (name, entry) in &self.files {
                name.write(output)?;
                entry.write(output)?;
            }
            Ok(())
        })
    }

    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let length = input.sequence::<(Box<str>, ([u8; 32], Span))>()?;
            let mut files: Vec<(Box<str>, ([u8; 32], Span))> = Vec::with_capacity(length);
            for _ in 0..length {
                let name = Box::<str>::read(input)?;
                let entry = <([u8; 32], Span)>::read(input)?;
                if files.last().is_none_or(|(last, _)| *last < name) {
                    files.push((name, entry));
                } else {
                    match crate::package::search_sorted_by(&files, |(existing, _)| {
                        existing.cmp(&name)
                    }) {
                        Ok(_) => return Err(input.error("duplicate map key")),
                        Err(index) => files.insert(index, (name, entry)),
                    }
                }
            }
            Ok(Self { files })
        })
    }
}

impl PackageBuildEntries {
    pub fn from_selected<'a>(
        root: &Path,
        tree: &CapturedSourceTree,
        declarations: impl IntoIterator<Item = &'a RetainedDeclaration>,
    ) -> Result<Self, String> {
        let mut files: Vec<(Box<str>, ([u8; 32], Span))> = Vec::new();
        for declaration in declarations {
            let source = declaration.source();
            // The compiler's synthetic default Build entry lives in toolchain
            // virtual space, not in the package's captured source tree.
            if source.origin == SourceOrigin::Toolchain
                && source.path.as_ref()
                    == Path::new(source_admission::source_identity::DEFAULT_BUILD_PATH)
            {
                continue;
            }
            if declaration.kind() != symbols::SymbolKind::Machine
                || source.origin != SourceOrigin::User
                || source.dependency_scope != source_provenance::DependencyScope::Build
                || source.package_root.as_ref() != root
            {
                return Err(
                    "selected Build entry is outside its original source acquisition".into(),
                );
            }
            let file = source.logical_filename()?.into_boxed_str();
            let entry = (
                crate::digest_encoder::content_identity(source.source.as_bytes()),
                declaration.span(),
            );
            files.push((file, entry));
        }
        if files.len() > 1 && !files.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            if !files.is_sorted_by(|left, right| left.0 <= right.0) {
                files.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            }
            for adjacent_pair in files.windows(2) {
                if adjacent_pair[0].0 == adjacent_pair[1].0
                    && adjacent_pair[0].1 != adjacent_pair[1].1
                {
                    return Err("Build stages disagree on the selected declaration's source".into());
                }
            }
            files.dedup_by(|right, left| right.0 == left.0);
        }
        let entries = Self { files };
        entries.require_capture(tree)?;
        Ok(entries)
    }

    pub(crate) fn require_capture(&self, tree: &CapturedSourceTree) -> Result<(), String> {
        for (name, (digest, span)) in &self.files {
            let path = Path::new(name.as_ref());
            let bytes = tree.file_bytes(path).map_err(|error| error.to_string())?;
            let source = std::str::from_utf8(bytes)
                .map_err(|_| "stream did not contain valid UTF-8".to_owned())?;
            if tree.canonicalize(path).map_err(|error| error.to_string())? != path
                || crate::digest_encoder::content_identity(bytes) != *digest
                || !crate::source::matches_build_entry(path, source, *span)
            {
                return Err(format!(
                    "entered Build declaration does not match {}",
                    path.display()
                ));
            }
        }
        Ok(())
    }

    pub(in crate::package) fn hash_into(
        &self,
        digest: &mut crate::digest_encoder::DomainDigestEncoder,
    ) {
        digest.u64(self.files.len() as u64);
        for (name, (content, span)) in &self.files {
            digest.bytes(name.as_bytes());
            digest.raw(content);
            digest.u64(span.start as u64);
            digest.u64(span.end as u64);
        }
    }

    pub(crate) fn filenames(&self) -> impl Iterator<Item = &Path> {
        self.files.iter().map(|(name, _)| Path::new(name.as_ref()))
    }

    pub(in crate::package) fn contains(&self, path: &Path) -> bool {
        path.to_str().is_some_and(|name| {
            // Stored keys always use `/` separators, so normalize native
            // separators on Windows before binary-searching.
            if std::path::MAIN_SEPARATOR == '/' {
                crate::package::lookup_sorted_by(&self.files, |(existing, _)| {
                    existing.as_ref().cmp(name)
                })
                .is_some()
            } else {
                let normalized = name.replace(std::path::MAIN_SEPARATOR, "/");
                crate::package::lookup_sorted_by(&self.files, |(existing, _)| {
                    existing.as_ref().cmp(normalized.as_str())
                })
                .is_some()
            }
        })
    }
}
