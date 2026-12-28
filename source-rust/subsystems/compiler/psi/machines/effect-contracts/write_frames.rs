// Support module implementing write-frame dependency normalization, composition, evaluation, and portable hashing.

//! Write-frame contract dependencies and portable write-frame commitments.
//!
//! A checked body's write frame is a normalized set of static paths: a formal
//! ordinal followed by zero or more field steps (`None` is the conservative
//! ceiling; `Some([])` is a complete empty frame). For a generic machine, its
//! frame is a `ContractDependency` combining its own fixed paths with
//! projections of its static callback binders applied to the argument places
//! passed at each call site.

use super::ContractDependency;

/// How a static callback call maps one of the callback's write formals into the
/// enclosing machine's own write-frame namespace.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WriteFrameTarget<Field> {
    /// Exact parameter/field prefix: append the callback's written field suffix.
    Exact { formal: u32, fields: Vec<Field> },
    /// Coarse prefix (indexed collection, sum, or native address): any write by
    /// the callback to its formal covers `(formal, fields)` whole.
    Whole { formal: u32, fields: Vec<Field> },
    /// Unlocated or indirect argument origin: any write by the callback to its
    /// formal widens the enclosing write frame to the ceiling.
    Opaque,
}

/// One static callback dependency of an enclosing generic machine's write frame.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WriteFrameBinderMapping<Field> {
    /// The binder is invoked: if the selected machine has an opaque (`None`)
    /// write frame, the enclosing machine's write frame becomes opaque.
    Invoked { binder: u32 },
    /// When the selected machine for `binder` writes `callee_formal` at
    /// `suffix`, the enclosing machine writes `target` extended by `suffix`
    /// (or widens to opaque).
    Formal {
        binder: u32,
        callee_formal: u32,
        target: WriteFrameTarget<Field>,
    },
}

impl<Field> WriteFrameBinderMapping<Field> {
    pub const fn binder(&self) -> u32 {
        match self {
            Self::Invoked { binder } | Self::Formal { binder, .. } => *binder,
        }
    }
}

/// A generic machine's write-frame dependency term.
/// `None` is the opaque ceiling (absorbs every term).
/// `Some(term)` combines fixed paths (`term.concrete`) with static callback
/// projections (`term.parameters`).
pub type WriteFrameDependency<Field> =
    Option<ContractDependency<Vec<(u32, Vec<Field>)>, Vec<WriteFrameBinderMapping<Field>>>>;

/// Portable identity of one written storage path, independent of module-local
/// field or type coordinates.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortableWriteEntry {
    Structural {
        authored_parameter: u32,
        /// Each step is `(owner_type_identity, field_identity)`.
        fields: Vec<(std::sync::Arc<str>, std::sync::Arc<str>)>,
    },
    NativeAddress {
        authored_parameter: u32,
    },
}

/// Portable target of a static callback write-frame projection.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortableWriteFrameTarget {
    Exact(PortableWriteEntry),
    Whole(PortableWriteEntry),
    Opaque,
}

/// Portable static callback write-frame projection.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortableWriteFrameMapping {
    Invoked {
        binder: u32,
    },
    Formal {
        binder: u32,
        callee_formal: u32,
        target: PortableWriteFrameTarget,
    },
}

impl PortableWriteFrameMapping {
    pub const fn binder(&self) -> u32 {
        match self {
            Self::Invoked { binder } | Self::Formal { binder, .. } => *binder,
        }
    }
}

/// Portable write-frame dependency term committed into template identity.
pub type PortableWriteFrameDependency =
    Option<ContractDependency<Vec<PortableWriteEntry>, Vec<PortableWriteFrameMapping>>>;

fn path_covers<Field: Eq>(prefix: &(u32, Vec<Field>), candidate: &(u32, Vec<Field>)) -> bool {
    prefix.0 == candidate.0 && candidate.1.starts_with(&prefix.1)
}

/// Sort, deduplicate, and prefix-minimize a set of `(formal, fields)` paths in place.
pub fn normalize_write_frame_paths<Field: Ord>(paths: &mut Vec<(u32, Vec<Field>)>) {
    if paths.len() <= 1 || is_normalized_write_frame_paths(paths) {
        return;
    }
    // Lexicographic sort places every `(formal, prefix)` immediately before all
    // of its descendants, so a single linear compaction pass drops every
    // subsumed path in place.
    paths.sort_unstable();
    let mut write = 1usize;
    for read in 1..paths.len() {
        if !path_covers(&paths[write - 1], &paths[read]) {
            if write != read {
                paths.swap(write, read);
            }
            write += 1;
        }
    }
    paths.truncate(write);
}

pub fn is_normalized_write_frame_paths<Field: Ord>(paths: &[(u32, Vec<Field>)]) -> bool {
    paths
        .windows(2)
        .all(|pair| pair[0] < pair[1] && !path_covers(&pair[0], &pair[1]))
}

pub fn normalize_write_frame_dependency<Field: Ord>(dependency: &mut WriteFrameDependency<Field>) {
    let Some(term) = dependency.as_mut() else {
        return;
    };
    normalize_write_frame_paths(&mut term.concrete);
    super::sort_and_dedup(&mut term.parameters);
}

// Return the minimum parameter count, or None for a noncanonical dependency.
// Mappings sort by kind before binder, so the final binder need not be the
// largest. Count in u64 so even u32::MAX has a representable successor.
fn required_write_frame_parameters<Field: Ord>(
    dependency: &WriteFrameDependency<Field>,
) -> Option<u64> {
    let Some(term) = dependency else {
        return Some(0);
    };
    if !is_normalized_write_frame_paths(&term.concrete) {
        return None;
    }
    let mut required = 0;
    for (position, mapping) in term.parameters.iter().enumerate() {
        if position > 0 && term.parameters[position - 1] >= *mapping {
            return None;
        }
        required = required.max(u64::from(mapping.binder()) + 1);
    }
    Some(required)
}

#[cfg(test)]
pub(crate) fn is_normalized_write_frame_dependency<Field: Ord>(
    dependency: &WriteFrameDependency<Field>,
) -> bool {
    required_write_frame_parameters(dependency).is_some()
}

pub fn validate_published_write_frame_dependency<Field: Ord>(
    dependency: &WriteFrameDependency<Field>,
    parameter_count: usize,
) -> Result<(), &'static str> {
    let required = required_write_frame_parameters(dependency)
        .ok_or("published write-frame dependency is not normalized")?;
    if required > parameter_count as u64 {
        return Err("published write-frame dependency is outside its exact machine telescope");
    }
    Ok(())
}

/// Join `other` into `target`. Opaque (`None`) absorbs every term.
pub fn join_write_frame_dependency<Field: Ord + Clone>(
    target: &mut WriteFrameDependency<Field>,
    other: &WriteFrameDependency<Field>,
) {
    let Some(source) = other.as_ref() else {
        *target = None;
        return;
    };
    normalize_write_frame_dependency(target);
    let Some(destination) = target.as_mut() else {
        return;
    };

    let mut paths = std::borrow::Cow::Borrowed(source.concrete.as_slice());
    if !is_normalized_write_frame_paths(&paths) {
        normalize_write_frame_paths(paths.to_mut());
    }

    // A prefix precedes all of its descendants. Remove covered paths
    // before sizing the union, even when new entries sort before the prefix.
    if !paths.is_empty() {
        let mut position = 0;
        destination.concrete.retain(|path| {
            while position < paths.len() && &paths[position] < path {
                position += 1;
            }
            position == 0 || !path_covers(&paths[position - 1], path)
        });
        super::union_sorted_rows(&mut destination.concrete, &paths, path_covers, || {
            (0, Vec::new())
        });
    }

    let mut mappings = std::borrow::Cow::Borrowed(source.parameters.as_slice());
    if !super::is_strictly_increasing(&mappings) {
        super::sort_and_dedup(mappings.to_mut());
    }
    super::union_sorted_rows(
        &mut destination.parameters,
        &mappings,
        WriteFrameBinderMapping::eq,
        || WriteFrameBinderMapping::Invoked { binder: 0 },
    );
}

fn extend_path<Field: Clone>(
    formal: u32,
    prefix: &[Field],
    suffix: &[Field],
    max_depth: usize,
) -> Option<(u32, Vec<Field>)> {
    let total = prefix.len().checked_add(suffix.len())?;
    if total > max_depth {
        return None;
    }
    let mut fields = Vec::with_capacity(total);
    fields.extend_from_slice(prefix);
    fields.extend_from_slice(suffix);
    Some((formal, fields))
}

// Compare a projected write against the canonical output before allocating
// its joined field list. Only the preceding path can cover a new entry.
fn record_evaluated_write<Field: Ord + Clone>(
    paths: &mut Vec<(u32, Vec<Field>)>,
    formal: u32,
    prefix: &[Field],
    suffix: &[Field],
) {
    let fields = || prefix.iter().chain(suffix);
    let position = paths.partition_point(|(owner, existing)| {
        *owner < formal || (*owner == formal && existing.iter().cmp(fields()).is_le())
    });
    if let Some((owner, existing)) = paths[..position].last()
        && *owner == formal
        && fields().take(existing.len()).eq(existing)
    {
        return;
    }

    // Descendants form a contiguous run. A shorter write can reuse the
    // first descendant's field buffer and release the rest of the run.
    let descendants = paths[position..].partition_point(|(owner, existing)| {
        *owner == formal
            && existing.starts_with(prefix)
            && existing[prefix.len()..].starts_with(suffix)
    });
    if descendants > 0 {
        paths[position].1.truncate(prefix.len() + suffix.len());
        paths.drain(position + 1..position + descendants);
    } else {
        let mut combined = Vec::with_capacity(prefix.len() + suffix.len());
        combined.extend_from_slice(prefix);
        combined.extend_from_slice(suffix);
        paths.insert(position, (formal, combined));
    }
}

/// Evaluate a write-frame dependency term by substituting each static callback
/// binder's selected published write frame.
pub fn evaluate_write_frame_dependency<'a, Field: Ord + Clone + 'a, E>(
    dependency: &WriteFrameDependency<Field>,
    mut selected: impl FnMut(u32) -> Result<Option<&'a [(u32, Vec<Field>)]>, E>,
) -> Result<Option<Vec<(u32, Vec<Field>)>>, E> {
    let Some(term) = dependency.as_ref() else {
        return Ok(None);
    };
    let mut paths = term.concrete.clone();
    normalize_write_frame_paths(&mut paths);
    for projection in &term.parameters {
        let Some(callee_paths) = selected(projection.binder())? else {
            return Ok(None);
        };
        let WriteFrameBinderMapping::Formal {
            callee_formal,
            target,
            ..
        } = projection
        else {
            continue;
        };
        for (formal, suffix) in callee_paths {
            if formal != callee_formal {
                continue;
            }
            match target {
                WriteFrameTarget::Opaque => return Ok(None),
                WriteFrameTarget::Whole { formal, fields } => {
                    record_evaluated_write(&mut paths, *formal, fields, &[]);
                    break;
                }
                WriteFrameTarget::Exact { formal, fields } => {
                    record_evaluated_write(&mut paths, *formal, fields, suffix);
                }
            }
        }
    }
    Ok(Some(paths))
}

// Keep the two field runs borrowed until we know whether the binder is
// forwarded, selected, or unused. A whole caller suppresses the inner fields.
enum ComposedTarget<'a, Field> {
    Opaque,
    Located {
        formal: u32,
        outer: &'a [Field],
        inner: &'a [Field],
        whole: bool,
    },
}

fn compose_target<'a, Field>(
    caller: &'a WriteFrameTarget<Field>,
    callee: &'a WriteFrameTarget<Field>,
) -> ComposedTarget<'a, Field> {
    match (caller, callee) {
        (WriteFrameTarget::Opaque, _) | (_, WriteFrameTarget::Opaque) => ComposedTarget::Opaque,
        (WriteFrameTarget::Whole { formal, fields }, _) => ComposedTarget::Located {
            formal: *formal,
            outer: fields,
            inner: &[],
            whole: true,
        },
        (
            WriteFrameTarget::Exact {
                formal,
                fields: outer,
            },
            WriteFrameTarget::Exact { fields: inner, .. }
            | WriteFrameTarget::Whole { fields: inner, .. },
        ) => ComposedTarget::Located {
            formal: *formal,
            outer,
            inner,
            whole: matches!(callee, WriteFrameTarget::Whole { .. }),
        },
    }
}

impl<Field: Clone> ComposedTarget<'_, Field> {
    fn into_owned(self) -> WriteFrameTarget<Field> {
        match self {
            Self::Opaque => WriteFrameTarget::Opaque,
            Self::Located {
                formal,
                outer,
                inner,
                whole,
            } => {
                let fields = [outer, inner].concat();
                if whole {
                    WriteFrameTarget::Whole { formal, fields }
                } else {
                    WriteFrameTarget::Exact { formal, fields }
                }
            }
        }
    }
}

// Check all prefix depths before resolving the binder. An overlong
// composition must widen the frame even if binder lookup would fail.
fn composed_targets<'callee, 'caller: 'callee, Field: 'caller>(
    callee: &'callee WriteFrameTarget<Field>,
    arg_targets: &impl Fn(u32) -> &'caller [WriteFrameTarget<Field>],
    max_depth: usize,
) -> Option<impl Iterator<Item = ComposedTarget<'callee, Field>> + Clone> {
    let callers = match callee {
        WriteFrameTarget::Opaque => std::slice::from_ref(callee),
        WriteFrameTarget::Exact { formal, fields } | WriteFrameTarget::Whole { formal, fields } => {
            let callers = arg_targets(*formal);
            for caller in callers {
                if let WriteFrameTarget::Exact { fields: outer, .. } = caller
                    && outer.len().checked_add(fields.len())? > max_depth
                {
                    return None;
                }
            }
            callers
        }
    };
    Some(
        callers
            .iter()
            .map(move |caller| compose_target(caller, callee)),
    )
}

// Scan the selection once even when a formal has many caller origins.
// Cloning the iterator copies its slice cursor and the borrowed callee.
fn apply_selected_writes<'a, Field: Clone + 'a>(
    targets: impl Iterator<Item = ComposedTarget<'a, Field>> + Clone,
    callee_formal: u32,
    selected: &[(u32, Vec<Field>)],
    max_depth: usize,
    concrete: &mut Vec<(u32, Vec<Field>)>,
) -> Option<()> {
    let mut first_match = true;
    for (owner, suffix) in selected {
        if *owner != callee_formal {
            continue;
        }
        let mut needs_suffix = false;
        for target in targets.clone() {
            let ComposedTarget::Located {
                formal,
                outer,
                inner,
                whole,
            } = target
            else {
                return None;
            };
            if whole {
                if first_match {
                    concrete.push((formal, [outer, inner].concat()));
                }
            } else {
                needs_suffix = true;
                let remaining = max_depth
                    .checked_sub(outer.len())?
                    .checked_sub(inner.len())?;
                if suffix.len() > remaining {
                    return None;
                }
                concrete.push((formal, [outer, inner, suffix].concat()));
            }
        }
        if !needs_suffix {
            break;
        }
        first_match = false;
    }
    Some(())
}

/// Substitute a forwarded generic callee's write-frame dependency term into its
/// caller's formal and binder namespaces.
///
/// - `arg_targets(callee_formal)` returns the caller's target origins for that
///   callee formal (empty means fresh/private local storage in the caller).
/// - `binder_map(callee_binder)` returns `Ok(caller_binder)` when forwarded, or
///   `Err(selected_writes)` when bound to a fixed selection in the callee.
pub fn substitute_write_frame_dependency<'a, Field: Ord + Clone + 'a, E>(
    callee: &WriteFrameDependency<Field>,
    argument_targets: impl Fn(u32) -> &'a [WriteFrameTarget<Field>],
    mut binder_map: impl FnMut(u32) -> Result<Result<u32, Option<&'a [(u32, Vec<Field>)]>>, E>,
    max_depth: usize,
) -> Result<WriteFrameDependency<Field>, E> {
    let Some(term) = callee.as_ref() else {
        return Ok(None);
    };
    let mut concrete = Vec::new();
    let mut parameters = Vec::new();
    for (callee_formal, suffix) in &term.concrete {
        for caller_target in argument_targets(*callee_formal) {
            match caller_target {
                WriteFrameTarget::Opaque => return Ok(None),
                WriteFrameTarget::Whole { formal, fields } => {
                    concrete.push((*formal, fields.clone()));
                }
                WriteFrameTarget::Exact { formal, fields } => {
                    let Some(path) = extend_path(*formal, fields, suffix, max_depth) else {
                        return Ok(None);
                    };
                    concrete.push(path);
                }
            }
        }
    }
    for projection in &term.parameters {
        match projection {
            WriteFrameBinderMapping::Invoked { binder } => match binder_map(*binder)? {
                Ok(caller_binder) => {
                    parameters.push(WriteFrameBinderMapping::Invoked {
                        binder: caller_binder,
                    });
                }
                Err(None) => return Ok(None),
                Err(Some(_)) => {}
            },
            WriteFrameBinderMapping::Formal {
                binder,
                callee_formal,
                target,
            } => {
                let Some(composed) = composed_targets(target, &argument_targets, max_depth) else {
                    return Ok(None);
                };
                match binder_map(*binder)? {
                    Ok(caller_binder) => {
                        parameters.extend(composed.map(|target| WriteFrameBinderMapping::Formal {
                            binder: caller_binder,
                            callee_formal: *callee_formal,
                            target: target.into_owned(),
                        }));
                    }
                    Err(None) => return Ok(None),
                    Err(Some(selected)) => {
                        if apply_selected_writes(
                            composed,
                            *callee_formal,
                            selected,
                            max_depth,
                            &mut concrete,
                        )
                        .is_none()
                        {
                            return Ok(None);
                        }
                    }
                }
            }
        }
    }
    let mut result = Some(ContractDependency {
        concrete,
        parameters,
    });
    normalize_write_frame_dependency(&mut result);
    Ok(result)
}

pub(crate) fn hash_portable_write_path(
    digest: &mut ::wire::digest_encoder::DomainDigestEncoder,
    path: &PortableWriteEntry,
) {
    match path {
        PortableWriteEntry::Structural {
            authored_parameter,
            fields,
        } => {
            digest.byte(0);
            digest.u64(u64::from(*authored_parameter));
            digest.len(fields.len());
            for (owner, field) in fields {
                digest.bytes(owner.as_bytes());
                digest.bytes(field.as_bytes());
            }
        }
        PortableWriteEntry::NativeAddress { authored_parameter } => {
            digest.byte(1);
            digest.u64(u64::from(*authored_parameter));
        }
    }
}

pub fn commit_published_write_frame(
    base: [u8; 32],
    frame: Option<&[PortableWriteEntry]>,
) -> [u8; 32] {
    // @Volatile: domain tag and tag bytes are part of the published write-frame
    // commitment; keep aligned with portable write-frame consumers.
    let mut digest = ::wire::digest_encoder::DomainDigestEncoder::new(
        b"omega.machine-published-write-frame.v1\0",
    );
    digest.raw(&base);
    match frame {
        None => digest.byte(0),
        Some(paths) => {
            digest.byte(1);
            digest.len(paths.len());
            for path in paths {
                hash_portable_write_path(&mut digest, path);
            }
        }
    }
    digest.finish()
}

pub fn hash_portable_write_frame_dependency(
    digest: &mut ::wire::digest_encoder::DomainDigestEncoder,
    dependency: &PortableWriteFrameDependency,
) {
    match dependency {
        None => digest.byte(0),
        Some(term) => {
            digest.byte(1);
            digest.len(term.concrete.len());
            for path in &term.concrete {
                hash_portable_write_path(digest, path);
            }
            digest.len(term.parameters.len());
            for projection in &term.parameters {
                match projection {
                    PortableWriteFrameMapping::Invoked { binder } => {
                        digest.byte(0);
                        digest.u64(u64::from(*binder));
                    }
                    PortableWriteFrameMapping::Formal {
                        binder,
                        callee_formal,
                        target,
                    } => {
                        digest.byte(1);
                        digest.u64(u64::from(*binder));
                        digest.u64(u64::from(*callee_formal));
                        match target {
                            PortableWriteFrameTarget::Opaque => digest.byte(0),
                            PortableWriteFrameTarget::Exact(path) => {
                                digest.byte(1);
                                hash_portable_write_path(digest, path);
                            }
                            PortableWriteFrameTarget::Whole(path) => {
                                digest.byte(2);
                                hash_portable_write_path(digest, path);
                            }
                        }
                    }
                }
            }
        }
    }
}
