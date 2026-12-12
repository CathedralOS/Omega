//! A package may ask for a restricted operation before it has declared its
//! package name or dependencies. Review that checked Build first. The normal
//! graph and Product review publishes the resulting named policy later.
use super::{PackageCommandError, failure};
use package_compilation::build_execution::{
    RestrictedBuildGrants, RestrictedBuildRequest, RestrictedBuildSite,
};
use std::fmt::Write;
use target::TargetProfile;

pub(super) const DOCUMENT: &str = "review-build.txt";
pub(super) const MAX_REQUESTS: usize = 4096;

type Key = [u8; 32];
pub(super) type Requests = Vec<(Key, String)>;

fn find_sorted_request(rows: &Requests, key: &Key) -> Result<usize, usize> {
    let Some((first, _)) = rows.first() else {
        return Err(0);
    };
    match first.cmp(key) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = rows.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match rows[last_index].0.cmp(key) {
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Less => return Err(rows.len()),
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match rows[1..last_index].binary_search_by_key(key, |(existing, _)| *existing) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

fn contains_sorted_key(keys: &[Key], key: &Key) -> bool {
    let Some(first) = keys.first() else {
        return false;
    };
    match first.cmp(key) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = keys.len() - 1;
    if last_index == 0 {
        return false;
    }
    match keys[last_index].cmp(key) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return false;
    }
    keys[1..last_index].binary_search(key).is_ok()
}

fn upsert_request(rows: &mut Requests, key: Key, text: String) {
    match rows.last_mut() {
        None => {
            rows.push((key, text));
            return;
        }
        Some((last_key, last_text)) => match (*last_key).cmp(&key) {
            std::cmp::Ordering::Less => {
                rows.push((key, text));
                return;
            }
            std::cmp::Ordering::Equal => {
                *last_text = text;
                return;
            }
            std::cmp::Ordering::Greater => {}
        },
    }
    match find_sorted_request(rows, &key) {
        Ok(position) => rows[position].1 = text,
        Err(position) => rows.insert(position, (key, text)),
    }
}

pub(super) fn merge_requests(rows: &mut Requests, incoming: Requests) {
    if incoming.is_empty() {
        return;
    }
    if rows.is_empty() {
        *rows = incoming;
        return;
    }
    if rows
        .last()
        .is_some_and(|(last_key, _)| *last_key < incoming[0].0)
    {
        rows.extend(incoming);
        return;
    }
    let existing = std::mem::take(rows);
    let mut merged = Requests::with_capacity(existing.len() + incoming.len());
    let mut existing_iter = existing.into_iter().peekable();
    let mut incoming_iter = incoming.into_iter().peekable();
    while let (Some((existing_key, _)), Some((incoming_key, _))) =
        (existing_iter.peek(), incoming_iter.peek())
    {
        match existing_key.cmp(incoming_key) {
            std::cmp::Ordering::Less => merged.push(existing_iter.next().unwrap()),
            std::cmp::Ordering::Greater => merged.push(incoming_iter.next().unwrap()),
            std::cmp::Ordering::Equal => {
                let _ = existing_iter.next();
                merged.push(incoming_iter.next().unwrap());
            }
        }
    }
    merged.extend(existing_iter);
    merged.extend(incoming_iter);
    *rows = merged;
}

/// These decisions belong to a transaction's exact staged root. Install this
/// gate only on that root's Build, including its selected successor entries.
#[derive(Clone)]
pub(crate) struct BuildPhaseGrants {
    context: Key,
    targets: Vec<TargetProfile>,
    accepted: Requests,
}

/// Use the same immutable occurrence for pre-action acceptance and later review.
pub(crate) fn dependency_subject(
    acquired: &crate::resolution::source::AcquiredBuildSource,
    purpose: package_compilation::build_declarations::DependencyPurpose,
) -> Result<package_compilation::RestrictedBuildSubject, PackageCommandError> {
    let origin = acquired.acquisition_origin();
    let mut digest = wire::crypto::blake3::Hasher::new();
    frame(&mut digest, b"omega-dependency-build-occurrence-v1");
    origin.lineage.hash_canonical(&mut digest);
    frame(&mut digest, &origin.resolution.identity_digest());
    frame(&mut digest, &[purpose.canonical_tag()]);
    let lineage =
        crate::review::render_build_lineage(origin.lineage, super::state::LIMITS.maximum_bytes)
            .map_err(|why| failure(why.to_string()))?;
    let description = match origin.navigation {
        crate::resolution::source::PackageSourceNavigation::Root => {
            frame(&mut digest, b"root");
            format!("{} dependency {}", purpose.name(), lineage.trim_end())
        }
        crate::resolution::source::PackageSourceNavigation::Member(path) => {
            frame(&mut digest, b"member");
            frame(&mut digest, path.as_str().as_bytes());
            format!(
                "{} dependency {} member {:?}",
                purpose.name(),
                lineage.trim_end(),
                path.as_str()
            )
        }
    };
    Ok(package_compilation::RestrictedBuildSubject::Dependency {
        digest: digest.finalize().into(),
        description,
    })
}

impl BuildPhaseGrants {
    pub(super) fn new(
        root: &std::path::Path,
        candidate: &[u8],
        targets: &[TargetProfile],
        accepted: Requests,
    ) -> Result<Self, PackageCommandError> {
        let mut scope = wire::crypto::blake3::Hasher::new();
        frame(&mut scope, b"omega-package-root-build-review-v1");
        frame(&mut scope, root.as_os_str().as_encoded_bytes());
        frame(&mut scope, candidate);
        frame(
            &mut scope,
            &crate::dependencies::compiler_input_identity().map_err(failure)?,
        );
        for target in targets {
            frame(&mut scope, target.identity().as_str().as_bytes());
        }
        Ok(Self {
            context: scope.finalize().into(),
            targets: targets.to_vec(),
            accepted,
        })
    }

    pub(super) fn findings(
        &self,
        site: &RestrictedBuildSite,
        requests: &[RestrictedBuildRequest],
    ) -> Result<Requests, PackageCommandError> {
        let mut rows = Requests::with_capacity(
            requests
                .len()
                .saturating_mul(self.targets.len())
                .min(MAX_REQUESTS),
        );
        let mut bytes = 0usize;
        for request in requests {
            for &target in &self.targets {
                let request = request.clone().for_target(Some(target));
                let key = self.key(site, &request).map_err(failure)?;
                let text = describe(site, &request).map_err(failure)?;
                bytes = bytes
                    .checked_add(text.len())
                    .filter(|&n| n <= super::state::LIMITS.maximum_bytes)
                    .ok_or_else(|| failure("Build review exceeds its byte limit"))?;
                upsert_request(&mut rows, key, text);
                if rows.len() > MAX_REQUESTS {
                    return Err(failure("too many restricted Build requests"));
                }
            }
        }
        Ok(rows)
    }

    fn key(
        &self,
        site: &RestrictedBuildSite,
        request: &RestrictedBuildRequest,
    ) -> Result<Key, String> {
        let meaning = review_evidence::encoding::restricted_build_request_payload(request)
            .map_err(|error| error.to_string())?;
        let mut hash = wire::crypto::blake3::Hasher::new();
        frame(&mut hash, &self.context);
        if let Some(package_compilation::RestrictedBuildSubject::Dependency { digest, .. }) =
            &site.subject
        {
            frame(&mut hash, b"dependency");
            frame(&mut hash, digest);
        }
        frame(&mut hash, site.entry.as_bytes());
        frame(&mut hash, &site.program);
        frame(&mut hash, meaning.as_bytes());
        Ok(hash.finalize().into())
    }
}

impl RestrictedBuildGrants for BuildPhaseGrants {
    fn admits(
        &mut self,
        site: &RestrictedBuildSite,
        request: &RestrictedBuildRequest,
    ) -> Result<bool, Vec<diagnostics::Diagnostic>> {
        for &target in &self.targets {
            let request = request.clone().for_target(Some(target));
            let error =
                |why| {
                    vec![diagnostics::Diagnostic::error(why).with_refusal_kind(
                        diagnostics::PackageRefusalKind::TransactionGrantInvalid,
                    )]
                };
            let key = self.key(site, &request).map_err(error)?;
            let description = describe(site, &request).map_err(error)?;
            let matched = find_sorted_request(&self.accepted, &key)
                .ok()
                .is_some_and(|position| self.accepted[position].1 == description);
            if !matched {
                return Ok(false);
            }
        }
        Ok(!self.targets.is_empty())
    }
}

fn describe(
    site: &RestrictedBuildSite,
    request: &RestrictedBuildRequest,
) -> Result<String, String> {
    let operation =
        crate::review::render_build_request(request, super::state::LIMITS.maximum_bytes)
            .map_err(|why| why.to_string())?;
    Ok(format!(
        "{} Build entry {:?}\nchecked program {}\n{operation}",
        match &site.subject {
            Some(package_compilation::RestrictedBuildSubject::Dependency {
                description, ..
            }) => description.as_str(),
            _ => "root",
        },
        site.entry,
        crate::Hex(&site.program)
    ))
}

fn frame(digest: &mut wire::crypto::blake3::Hasher, bytes: &[u8]) {
    digest.update(&(bytes.len() as u64).to_le_bytes());
    digest.update(bytes);
}

pub(super) fn render(rows: &Requests, accepted: &[Key]) -> Result<String, PackageCommandError> {
    let mut text = String::from(
        "Restricted Build review. Generated-source and final Product review are incomplete.\n",
    );
    for (key, row) in rows {
        let extra = row
            .len()
            .checked_add(row.lines().count().saturating_mul(3))
            .and_then(|n| n.checked_add(120))
            .ok_or_else(|| failure("Build review length overflow"))?;
        if text.len().saturating_add(extra) > super::state::LIMITS.maximum_bytes {
            return Err(failure("Build review exceeds its byte limit"));
        }
        text.try_reserve(extra).map_err(failure)?;
        for line in row.lines() {
            writeln!(text, "  {line}").map_err(failure)?;
        }
        let decision = if contains_sorted_key(accepted, key) {
            "accept"
        } else {
            "pending"
        };
        writeln!(text, "decision build {} {decision}", crate::Hex(key)).map_err(failure)?;
    }
    Ok(text)
}

pub(super) fn decisions(rows: &Requests, edited: &str) -> Result<Vec<Key>, PackageCommandError> {
    let expected = render(rows, &[])?;
    let changed = || failure("Build findings changed; edit only the decision words");
    if !edited.ends_with('\n') || edited.contains('\r') {
        return Err(changed());
    }
    let mut lines = edited.lines();
    let mut accepted = Vec::new();
    let mut keys = rows.iter().map(|(key, _)| key);
    for expected in expected.lines() {
        let line = lines.next().ok_or_else(changed)?;
        if expected.starts_with("decision build ") {
            let prefix = expected.strip_suffix("pending").ok_or_else(changed)?;
            let key = *keys.next().ok_or_else(changed)?;
            match line.strip_prefix(prefix) {
                Some("accept") => {
                    accepted.push(key);
                }
                Some("pending" | "reject") => {}
                _ => return Err(changed()),
            }
        } else if line != expected {
            return Err(changed());
        }
    }
    if lines.next().is_some() || keys.next().is_some() {
        return Err(changed());
    }
    Ok(accepted)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(tag: u8) -> Key {
        [tag; 32]
    }

    #[test]
    fn upsert_request_preserves_sorted_keys_and_last_wins_overwrite() {
        let mut rows = Requests::new();
        upsert_request(&mut rows, key(2), "two".to_owned());
        upsert_request(&mut rows, key(5), "five".to_owned());
        upsert_request(&mut rows, key(1), "one".to_owned());
        upsert_request(&mut rows, key(3), "three".to_owned());
        upsert_request(&mut rows, key(2), "two-updated".to_owned());
        assert_eq!(
            rows,
            vec![
                (key(1), "one".to_owned()),
                (key(2), "two-updated".to_owned()),
                (key(3), "three".to_owned()),
                (key(5), "five".to_owned()),
            ]
        );
    }
}
