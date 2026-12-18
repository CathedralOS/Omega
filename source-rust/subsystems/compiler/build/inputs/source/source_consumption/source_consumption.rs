// We derive the canonical source-consumption commitment
// (`PackageSourceConsumptionCommitment`) and subject (`PackageCompilationSubject`)
// for a package-aware compilation. We project retained `SourceFile` records and
// generated-source custody rows into sorted, deduplicated `ConsumedSourceUnit`
// records (`derive_consumed_source_units`) and hash them alongside the root
// package identity, root role, package roster, and dependency edges under
// `OMEGA-PACKAGE-SOURCE-CONSUMPTION-V5` (`derive_source_consumption_commitment`).

// Authored physical files share identical bytes across `Build` and `Product`
// checked scopes and collapse to a single `ConsumedSourceUnit` row. Generated
// source instances (`PackageGeneratedSource`) include their checked scope in
// their canonical coordinate because `.omega/generated/<path>` may legitimately
// carry different bytes in `Build` vs. `Product` scopes; two generated units at
// the exact same coordinate with differing bytes still fail closed.

// Sibling module: `checked_sources.rs` holds pre-build (`BuildSourceCustody`)
// and sealed (`CheckedSourceCustody`) source-consumption custody.

use diagnostics::Diagnostic;
use source_admission::SourceFile;
use source_admission::SourceOrigin;
use worker_budget::prelude::*;

mod checked_sources;
pub use checked_sources::{BuildSourceCustody, CheckedSourceCustody};

// @Volatile: frozen domain tag for `PackageSourceConsumptionCommitment`; bump on layout changes.
const SOURCE_CONSUMPTION_DOMAIN: &[u8] = b"OMEGA-PACKAGE-SOURCE-CONSUMPTION-V5\0";

pub use source_provenance::ConsumedSourceUnit;
pub use source_provenance::ConsumedSourceUnitKind;
use source_provenance::hash_canonical_consumed_unit;

pub use source_provenance::PackageSourceConsumptionCommitment;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageCompilationSubject {
    root: semantic_vocabulary::PackageKeyIdentity,
    dependency_closure: crate::PackageDependencyClosure,
    source_consumption_commitment: PackageSourceConsumptionCommitment,
    consumed_units: Vec<ConsumedSourceUnit>, // Strictly sorted, unique consumed units committed into `source_consumption_commitment`.
}

impl PackageCompilationSubject {
    pub const fn root(&self) -> semantic_vocabulary::PackageKeyIdentity {
        self.root
    }

    pub const fn dependency_closure(&self) -> &crate::PackageDependencyClosure {
        &self.dependency_closure
    }

    pub const fn root_role(&self) -> crate::BuildDeclarationKind {
        self.dependency_closure.root_role()
    }

    pub const fn source_consumption_commitment(&self) -> PackageSourceConsumptionCommitment {
        self.source_consumption_commitment
    }

    pub fn consumed_units(&self) -> &[ConsumedSourceUnit] {
        &self.consumed_units
    }
}

#[doc(hidden)]
pub fn derive_source_consumption_commitment(
    consumed_units: &[ConsumedSourceUnit],
    inputs: &crate::PackageCompilationInputs,
) -> Result<PackageSourceConsumptionCommitment, Vec<Diagnostic>> {
    if consumed_units.is_empty() {
        return Err(vec![
            Diagnostic::error(
                "internal compiler error: package source consumption record is missing saved frontend source metadata",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]);
    }
    if consumed_units.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err(
            vec![Diagnostic::error(
            "package source consumption commitment requires strictly ordered unique consumed units",
        ).with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid)],
        );
    }

    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(SOURCE_CONSUMPTION_DOMAIN);
    digest.raw(&inputs.root().digest());
    digest.byte(canonical_root_role(inputs.root_role()));
    inputs.hash_source_consumption_graph(&mut digest);
    digest.u64(u64::try_from(consumed_units.len()).expect("loaded source count fits u64"));
    for unit in consumed_units {
        hash_canonical_consumed_unit(&mut digest, unit);
    }
    Ok(PackageSourceConsumptionCommitment::from_retained_digest(
        digest.finish(),
    ))
}

fn canonical_root_role(role: crate::BuildDeclarationKind) -> u8 {
    match role {
        crate::BuildDeclarationKind::Package => 0,
        crate::BuildDeclarationKind::Application => 1,
        crate::BuildDeclarationKind::SharedLibrary => 2,
        crate::BuildDeclarationKind::Workspace => {
            unreachable!("workspace roots reject before source-consumption commitment")
        }
    }
}

#[doc(hidden)]
pub(crate) fn derive_consumed_source_units<'source>(
    sources: impl IntoIterator<Item = &'source SourceFile>,
    generated_sources: &[(
        source_text::SourceId,
        build_consent::build_output::PackageGeneratedSource,
    )],
) -> Result<Vec<ConsumedSourceUnit>, Vec<Diagnostic>> {
    derive_consumed_source_units_with(sources, None, generated_sources)
}

fn derive_consumed_source_units_with<'source>(
    sources: impl IntoIterator<Item = &'source SourceFile>,
    admitted: Option<&source_compiler::representations::source_inputs::SourceMap>,
    generated_sources: &[(
        source_text::SourceId,
        build_consent::build_output::PackageGeneratedSource,
    )],
) -> Result<Vec<ConsumedSourceUnit>, Vec<Diagnostic>> {
    let generated_by_id = GeneratedSourceOrder::new(generated_sources);
    if (1..generated_sources.len())
        .any(|position| generated_by_id.at(position - 1).0 == generated_by_id.at(position).0)
    {
        return Err(vec![
            Diagnostic::error("generated-source custody contains duplicate frontend source IDs")
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]);
    }

    let mut observed_generated = vec![false; generated_sources.len()];
    let source_refs: Vec<&'source SourceFile> = sources.into_iter().collect();
    let compute_unit = |source: &&'source SourceFile| {
        let generated = generated_by_id.find(source.source_id);
        let position = if let Some((position, generated)) = generated {
            validate_generated_source_join(source, generated)?;
            Some(position)
        } else {
            None
        };
        let unit = match admitted.and_then(|map| map.content_digest(source.source_id)) {
            Some(digest) => consumed_source_unit_with_digest(source, position.is_some(), digest)?,
            None => consumed_source_unit(source, position.is_some())?,
        };
        Ok::<_, Vec<Diagnostic>>((position, unit))
    };
    // Only fan out across worker threads when we must compute fresh BLAKE3 digests
    // (`admitted.is_none()`) for at least 16 files; cached `SourceMap` lookups are
    // cheap enough that parallel dispatch overhead would dominate.
    let computed: Vec<(Option<usize>, ConsumedSourceUnit)> =
        if admitted.is_none() && source_refs.len() >= 16 && worker_budget::current_workers() > 1 {
            source_refs
                .par_iter()
                .map(compute_unit)
                .collect::<Result<Vec<_>, _>>()?
        } else {
            source_refs
                .iter()
                .map(compute_unit)
                .collect::<Result<Vec<_>, _>>()?
        };
    let mut units = Vec::with_capacity(computed.len());
    for (position, unit) in computed {
        if let Some(position) = position {
            observed_generated[position] = true;
        }
        units.push(unit);
    }
    if observed_generated.contains(&false) {
        return Err(vec![
            Diagnostic::error(
                "generated-source custody names a source absent from the final checked closure",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]);
    }
    if units.is_empty() {
        return Err(vec![
            Diagnostic::error(
                "internal compiler error: consumed-source projection is missing saved frontend source metadata",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]);
    }
    if units.len() > 1 && !units.windows(2).all(|pair| pair[0] < pair[1]) {
        if !units.is_sorted() {
            units.sort();
        }
        units.dedup();
    }
    if units
        .windows(2)
        .any(|pair| same_source_coordinate(&pair[0], &pair[1]))
    {
        return Err(vec![
            Diagnostic::error(
                "internal compiler error: checked build contains duplicate source IDs",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]);
    }
    Ok(units)
}

struct GeneratedSourceOrder<'source> {
    sources: &'source [(
        source_text::SourceId,
        build_consent::build_output::PackageGeneratedSource,
    )],
    positions: Option<Vec<usize>>, // `None` when `sources` is already ascending by `SourceId`, avoiding an index allocation.
}

impl<'source> GeneratedSourceOrder<'source> {
    fn new(
        sources: &'source [(
            source_text::SourceId,
            build_consent::build_output::PackageGeneratedSource,
        )],
    ) -> Self {
        let positions = sources
            .windows(2)
            .any(|pair| pair[0].0.0 > pair[1].0.0)
            .then(|| {
                let mut positions = (0..sources.len()).collect::<Vec<_>>();
                positions.sort_unstable_by_key(|position| (sources[*position].0.0, *position));
                positions
            });
        Self { sources, positions }
    }

    fn at(
        &self,
        position: usize,
    ) -> &'source (
        source_text::SourceId,
        build_consent::build_output::PackageGeneratedSource,
    ) {
        &self.sources[self
            .positions
            .as_ref()
            .map_or(position, |positions| positions[position])]
    }

    fn find(
        &self,
        source_id: source_text::SourceId,
    ) -> Option<(
        usize,
        &'source build_consent::build_output::PackageGeneratedSource,
    )> {
        let position = match &self.positions {
            Some(positions) => first_sorted_index_by(positions, |position| {
                self.sources[*position].0.0 < source_id.0
            }),
            None => first_sorted_index_by(self.sources, |(candidate, _)| candidate.0 < source_id.0),
        };
        (position < self.sources.len() && self.at(position).0 == source_id)
            .then(|| (position, &self.at(position).1))
    }
}

fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

fn validate_generated_source_join(
    source: &SourceFile,
    generated: &build_consent::build_output::PackageGeneratedSource,
) -> Result<(), Vec<Diagnostic>> {
    if source.origin != SourceOrigin::User || source.source.as_bytes() != generated.bytes() {
        return Err(vec![
            Diagnostic::error(format!(
                "generated-source custody does not match final checked source `{}`",
                source.path.display()
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]);
    }
    let relative = source
        .path
        .strip_prefix(&source.package_root)
        .map_err(|_| {
            vec![
                Diagnostic::error(format!(
                    "generated source `{}` is outside its reconciled package root",
                    source.path.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        })?;
    let components =
        source_admission::source_identity::canonical_path_components(relative, &source.path)
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
    if !components_match_prefixed_relative(
        &components,
        b".omega/generated/",
        generated.relative_path(),
    ) {
        return Err(vec![
            Diagnostic::error(format!(
                "generated-source custody path does not match final checked source `{}`",
                source.path.display()
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]);
    }
    Ok(())
}

fn components_match_prefixed_relative(components: &[String], prefix: &[u8], suffix: &[u8]) -> bool {
    let joined_len =
        components.iter().map(String::len).sum::<usize>() + components.len().saturating_sub(1);
    if joined_len != prefix.len().saturating_add(suffix.len()) {
        return false;
    }
    let mut expected = prefix.iter().chain(suffix.iter()).copied();
    for (index, component) in components.iter().enumerate() {
        if index > 0 && expected.next() != Some(b'/') {
            return false;
        }
        for byte in component.bytes() {
            if expected.next() != Some(byte) {
                return false;
            }
        }
    }
    expected.next().is_none()
}

#[doc(hidden)]
pub fn derive_package_compilation_subject<'source>(
    sources: impl IntoIterator<Item = &'source SourceFile>,
    inputs: &crate::PackageCompilationInputs,
    generated_sources: &[(
        source_text::SourceId,
        build_consent::build_output::PackageGeneratedSource,
    )],
) -> Result<PackageCompilationSubject, Vec<Diagnostic>> {
    let consumed_units = derive_consumed_source_units(sources, generated_sources)?;
    let source_consumption_commitment =
        derive_source_consumption_commitment(&consumed_units, inputs)?;
    Ok(PackageCompilationSubject {
        root: inputs.root(),
        dependency_closure: inputs.dependency_closure(),
        source_consumption_commitment,
        consumed_units,
    })
}

/// Derive a package compilation subject while reusing the BLAKE3 content digests
/// already computed when each source entered `source_map`.
#[doc(hidden)]
pub fn derive_package_compilation_subject_from_map<'source>(
    sources: impl IntoIterator<Item = &'source SourceFile>,
    source_map: &source_compiler::representations::source_inputs::SourceMap,
    inputs: &crate::PackageCompilationInputs,
    generated_sources: &[(
        source_text::SourceId,
        build_consent::build_output::PackageGeneratedSource,
    )],
) -> Result<PackageCompilationSubject, Vec<Diagnostic>> {
    let consumed_units =
        derive_consumed_source_units_with(sources, Some(source_map), generated_sources)?;
    let source_consumption_commitment =
        derive_source_consumption_commitment(&consumed_units, inputs)?;
    Ok(PackageCompilationSubject {
        root: inputs.root(),
        dependency_closure: inputs.dependency_closure(),
        source_consumption_commitment,
        consumed_units,
    })
}

fn consumed_source_unit(
    source: &SourceFile,
    generated: bool,
) -> Result<ConsumedSourceUnit, Vec<Diagnostic>> {
    source_admission::source_identity::consumed_source_unit(source, generated).map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]
    })
}

fn consumed_source_unit_with_digest(
    source: &SourceFile,
    generated: bool,
    content_digest: [u8; 32],
) -> Result<ConsumedSourceUnit, Vec<Diagnostic>> {
    source_admission::source_identity::consumed_source_unit_with_digest(
        source,
        generated,
        content_digest,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]
    })
}

fn same_source_coordinate(left: &ConsumedSourceUnit, right: &ConsumedSourceUnit) -> bool {
    left.kind() == right.kind()
        && left.package() == right.package()
        && left.toolchain_namespace() == right.toolchain_namespace()
        && left.relative_path() == right.relative_path()
}

pub fn toolchain_source_identities<'source>(
    sources: impl IntoIterator<Item = &'source SourceFile>,
) -> Result<Vec<(source_text::SourceId, [u8; 32])>, Vec<Diagnostic>> {
    source_admission::source_identity::toolchain_source_identities(sources).map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]
    })
}

#[doc(hidden)]
pub fn toolchain_source_identity_digest(source: &SourceFile) -> Result<[u8; 32], Vec<Diagnostic>> {
    source_admission::source_identity::toolchain_source_identity_digest(source).map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]
    })
}

#[cfg(test)]
mod tests {
    use super::components_match_prefixed_relative;

    #[test]
    fn components_match_prefixed_relative_agrees_with_joined_bytes() {
        let components = vec![
            ".omega".to_owned(),
            "generated".to_owned(),
            "sub".to_owned(),
            "gen.omg".to_owned(),
        ];
        assert!(components_match_prefixed_relative(
            &components,
            b".omega/generated/",
            b"sub/gen.omg"
        ));
        assert!(!components_match_prefixed_relative(
            &components,
            b".omega/generated/",
            b"sub/other.omg"
        ));
        assert!(!components_match_prefixed_relative(
            &components,
            b".omega/generated/",
            b"sub//gen.omg"
        ));
        assert!(!components_match_prefixed_relative(
            &components,
            b".omega/generated/",
            b""
        ));
        assert!(!components_match_prefixed_relative(
            &[".omega".to_owned(), "generated".to_owned()],
            b".omega/generated/",
            b""
        ));
    }
}
