// Canonical Omega statement rendering and source digesting for `build.omg` dependency rows.
// Caller-controlled strings remain escaped bytes inside string literals so they cannot inject syntax, lines, comments, or review prose.
// An unaliased row is one bound registration statement; an aliased row is the three-statement description journey, joined by `\n` so the inserter can indent its continuation lines.

use crate::declarations::dependencies::read::{DependencySourceRequest, PackageSelection};
use crate::declarations::editable_build::{
    DEPENDENCY_DESCRIPTION_TYPE_NAME, DEPENDENCY_REGISTRATION_NAME, FROM_SOURCE_HELPER_NAME,
    REGISTRATION_TYPE_NAME, WITH_ALIAS_HELPER_NAME,
};
use package_compilation::build_declarations::BUILD_MODULE_NAME;

// `build_source` is the build file the statement joins; the registration and
// description locals take names it does not already use.
pub(crate) fn canonical_dependency_statement(
    request: &DependencySourceRequest,
    build_source: &str,
    import: &str,
    receiver: &str,
) -> String {
    let base = match request.explicit_alias() {
        Some(alias) => alias.as_str().to_owned(),
        None => local_base(match request {
            DependencySourceRequest::Bundled { name, .. } => name.as_str(),
            DependencySourceRequest::Path { location, .. } => location,
            DependencySourceRequest::Git { repository, .. } => repository,
        }),
    };
    let registration = fresh_local(build_source, &format!("{base}_registration"));
    let source = match request {
        DependencySourceRequest::Bundled { name, .. } => format!(
            "Source::Bundled {{ name: {} }}",
            source_text::display_literal_bytes(name.as_str().as_bytes())
        ),
        DependencySourceRequest::Path { location, .. } => format!(
            "Source::Path {{ location: {} }}",
            source_text::display_literal_bytes(location.as_bytes())
        ),
        DependencySourceRequest::Git {
            repository,
            revision,
            selection,
            ..
        } => {
            let selection = match selection {
                PackageSelection::Root => String::new(),
                PackageSelection::Named(package) => format!(
                    ", selection: PackageSelection::Named {{ package: {} }}",
                    source_text::display_literal_bytes(package.as_str().as_bytes())
                ),
            };
            format!(
                "Source::Git {{ repository: {}, revision: {}{selection} }}",
                source_text::display_literal_bytes(repository.as_bytes()),
                source_text::display_literal_bytes(revision.as_bytes())
            )
        }
    };
    let description = if request.explicit_alias().is_none() {
        source
    } else {
        format!("|{import}|::{FROM_SOURCE_HELPER_NAME}({source})")
    };
    let Some(alias) = request.explicit_alias() else {
        return format!(
            "let {registration}: {REGISTRATION_TYPE_NAME} = {BUILD_MODULE_NAME}::{DEPENDENCY_REGISTRATION_NAME}({receiver}, {description});"
        );
    };
    let local = fresh_local(build_source, &format!("{base}_dependency"));
    format!(
        "mutable {local}: {DEPENDENCY_DESCRIPTION_TYPE_NAME} = {description};\n\
         |{import}|::{WITH_ALIAS_HELPER_NAME}(@mutable {local}, {});\n\
         let {registration}: {REGISTRATION_TYPE_NAME} = {BUILD_MODULE_NAME}::{DEPENDENCY_REGISTRATION_NAME}({receiver}, {local});",
        source_text::display_literal_bytes(alias.as_str().as_bytes())
    )
}

// A snake_case identifier from a location's last path segment, so an
// unaliased `../library/system` registration reads `system_registration`.
fn local_base(location: &str) -> String {
    let segment = location
        .trim_end_matches('/')
        .rsplit('/')
        .next()
        .unwrap_or_default()
        .trim_end_matches(".git");
    let mut base = String::with_capacity(segment.len());
    for character in segment.chars() {
        let character = character.to_ascii_lowercase();
        if character.is_ascii_lowercase() || character.is_ascii_digit() {
            base.push(character);
        } else if !base.is_empty() && !base.ends_with('_') {
            base.push('_');
        }
    }
    while base.ends_with('_') {
        base.pop();
    }
    if base.as_bytes().first().is_some_and(u8::is_ascii_lowercase) {
        base
    } else {
        "package".to_owned()
    }
}

// The first of `name`, `name_2`, ... that no identifier in `source` spells.
fn fresh_local(source: &str, name: &str) -> String {
    let mut base_taken = false;
    let mut used_suffixes = Vec::new();
    for word in
        source.split(|character: char| !(character.is_ascii_alphanumeric() || character == '_'))
    {
        if word == name {
            base_taken = true;
        } else if let Some(rest) = word
            .strip_prefix(name)
            .and_then(|rest| rest.strip_prefix('_'))
            && !rest.is_empty()
            && !rest.starts_with('0')
            && rest.bytes().all(|byte| byte.is_ascii_digit())
            && let Ok(suffix) = rest.parse::<u32>()
            && suffix >= 2
        {
            used_suffixes.push(suffix);
        }
    }
    if !base_taken {
        return name.to_owned();
    }
    used_suffixes.sort_unstable();
    used_suffixes.dedup();
    let mut next = 2u32;
    for suffix in used_suffixes {
        if suffix == next {
            next = next
                .checked_add(1)
                .expect("an unbounded suffix sequence has an unused name");
        } else if suffix > next {
            break;
        }
    }
    format!("{name}_{next}")
}

pub(super) fn source_digest(source: &str) -> [u8; 32] {
    crate::digest_encoder::content_identity(source.as_bytes())
}
