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
        fields: Vec<(String, String)>,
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
    if term.parameters.len() > 1 && !term.parameters.windows(2).all(|pair| pair[0] < pair[1]) {
        term.parameters.sort_unstable();
        term.parameters.dedup();
    }
}

pub fn is_normalized_write_frame_dependency<Field: Ord>(
    dependency: &WriteFrameDependency<Field>,
) -> bool {
    let Some(term) = dependency.as_ref() else {
        return true;
    };
    is_normalized_write_frame_paths(&term.concrete)
        && term.parameters.windows(2).all(|pair| pair[0] < pair[1])
}

pub fn validate_published_write_frame_dependency<Field: Ord>(
    dependency: &WriteFrameDependency<Field>,
    parameter_count: usize,
) -> Result<(), &'static str> {
    if !is_normalized_write_frame_dependency(dependency) {
        return Err("published write-frame dependency is not normalized");
    }
    if let Some(term) = dependency
        && term
            .parameters
            .iter()
            .any(|projection| projection.binder() as usize >= parameter_count)
    {
        return Err("published write-frame dependency is outside its exact machine telescope");
    }
    Ok(())
}

/// Join `other` into `target`. Opaque (`None`) absorbs every term.
pub fn join_write_frame_dependency<Field: Ord + Clone>(
    target: &mut WriteFrameDependency<Field>,
    other: &WriteFrameDependency<Field>,
) {
    let (Some(dst), Some(src)) = (target.as_mut(), other.as_ref()) else {
        *target = None;
        return;
    };
    if !src.concrete.is_empty() {
        if dst.concrete.is_empty() {
            dst.concrete.extend_from_slice(&src.concrete);
            normalize_write_frame_paths(&mut dst.concrete);
        } else {
            let already_covered = is_normalized_write_frame_paths(&dst.concrete)
                && src.concrete.iter().all(|candidate| {
                    dst.concrete
                        .iter()
                        .any(|prefix| path_covers(prefix, candidate))
                });
            if !already_covered {
                dst.concrete.extend_from_slice(&src.concrete);
                normalize_write_frame_paths(&mut dst.concrete);
            }
        }
    } else {
        normalize_write_frame_paths(&mut dst.concrete);
    }
    if !src.parameters.is_empty() {
        if dst.parameters.is_empty() {
            dst.parameters.extend_from_slice(&src.parameters);
            if dst.parameters.len() > 1 && !dst.parameters.windows(2).all(|pair| pair[0] < pair[1])
            {
                if !dst.parameters.is_sorted() {
                    dst.parameters.sort_unstable();
                }
                dst.parameters.dedup();
            }
        } else if dst.parameters.windows(2).all(|pair| pair[0] < pair[1]) {
            if src.parameters.len() == 1 {
                let single = &src.parameters[0];
                let last_index = dst.parameters.len() - 1;
                match dst.parameters[last_index].cmp(single) {
                    std::cmp::Ordering::Less => dst.parameters.push(single.clone()),
                    std::cmp::Ordering::Equal => {}
                    std::cmp::Ordering::Greater => match dst.parameters[0].cmp(single) {
                        std::cmp::Ordering::Greater => dst.parameters.insert(0, single.clone()),
                        std::cmp::Ordering::Equal => {}
                        std::cmp::Ordering::Less => {
                            if last_index == 1 {
                                dst.parameters.insert(1, single.clone());
                            } else if let Err(insert_index) =
                                dst.parameters[1..last_index].binary_search(single)
                            {
                                dst.parameters.insert(1 + insert_index, single.clone());
                            }
                        }
                    },
                }
            } else if dst.parameters[dst.parameters.len() - 1] < src.parameters[0]
                && src.parameters.windows(2).all(|pair| pair[0] < pair[1])
            {
                dst.parameters.extend_from_slice(&src.parameters);
            } else if !src
                .parameters
                .iter()
                .all(|item| super::sorted_contains(&dst.parameters, item))
            {
                dst.parameters.extend_from_slice(&src.parameters);
                if !dst.parameters.is_sorted() {
                    dst.parameters.sort_unstable();
                }
                dst.parameters.dedup();
            }
        } else {
            dst.parameters.extend_from_slice(&src.parameters);
            if !dst.parameters.is_sorted() {
                dst.parameters.sort_unstable();
            }
            dst.parameters.dedup();
        }
    } else if dst.parameters.len() > 1 && !dst.parameters.windows(2).all(|pair| pair[0] < pair[1]) {
        if !dst.parameters.is_sorted() {
            dst.parameters.sort_unstable();
        }
        dst.parameters.dedup();
    }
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

/// Evaluate a write-frame dependency term by substituting each static callback
/// binder's selected published write frame.
pub fn evaluate_write_frame_dependency<'a, Field: Ord + Clone + 'a, E>(
    dependency: &WriteFrameDependency<Field>,
    mut selected: impl FnMut(u32) -> Result<Option<&'a [(u32, Vec<Field>)]>, E>,
) -> Result<Option<Vec<(u32, Vec<Field>)>>, E> {
    let Some(term) = dependency.as_ref() else {
        return Ok(None);
    };
    let mut out = term.concrete.clone();
    for projection in &term.parameters {
        match projection {
            WriteFrameBinderMapping::Invoked { binder } => {
                if selected(*binder)?.is_none() {
                    return Ok(None);
                }
            }
            WriteFrameBinderMapping::Formal {
                binder,
                callee_formal,
                target,
            } => {
                let Some(callee_paths) = selected(*binder)? else {
                    return Ok(None);
                };
                for (formal, suffix) in callee_paths {
                    if *formal != *callee_formal {
                        continue;
                    }
                    match target {
                        WriteFrameTarget::Opaque => return Ok(None),
                        WriteFrameTarget::Whole { formal, fields } => {
                            out.push((*formal, fields.clone()));
                        }
                        WriteFrameTarget::Exact { formal, fields } => {
                            let mut combined = Vec::with_capacity(fields.len() + suffix.len());
                            combined.extend_from_slice(fields);
                            combined.extend_from_slice(suffix);
                            out.push((*formal, combined));
                        }
                    }
                }
            }
        }
    }
    normalize_write_frame_paths(&mut out);
    Ok(Some(out))
}

fn compose_target<Field: Clone>(
    caller_target: &WriteFrameTarget<Field>,
    callee_target: &WriteFrameTarget<Field>,
    max_depth: usize,
) -> Option<WriteFrameTarget<Field>> {
    match (caller_target, callee_target) {
        (WriteFrameTarget::Opaque, _) | (_, WriteFrameTarget::Opaque) => {
            Some(WriteFrameTarget::Opaque)
        }
        (WriteFrameTarget::Whole { formal, fields }, _) => Some(WriteFrameTarget::Whole {
            formal: *formal,
            fields: fields.clone(),
        }),
        (
            WriteFrameTarget::Exact {
                formal,
                fields: outer,
            },
            WriteFrameTarget::Whole { fields: inner, .. },
        ) => {
            let (formal, fields) = extend_path(*formal, outer, inner, max_depth)?;
            Some(WriteFrameTarget::Whole { formal, fields })
        }
        (
            WriteFrameTarget::Exact {
                formal,
                fields: outer,
            },
            WriteFrameTarget::Exact { fields: inner, .. },
        ) => {
            let (formal, fields) = extend_path(*formal, outer, inner, max_depth)?;
            Some(WriteFrameTarget::Exact { formal, fields })
        }
    }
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
    arg_targets: impl Fn(u32) -> &'a [WriteFrameTarget<Field>],
    mut binder_map: impl FnMut(u32) -> Result<Result<u32, Option<&'a [(u32, Vec<Field>)]>>, E>,
    max_depth: usize,
) -> Result<WriteFrameDependency<Field>, E> {
    let Some(term) = callee.as_ref() else {
        return Ok(None);
    };
    let mut concrete = Vec::new();
    let mut parameters = Vec::new();
    for (callee_formal, suffix) in &term.concrete {
        for caller_target in arg_targets(*callee_formal) {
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
                let composed: Vec<WriteFrameTarget<Field>> = match target {
                    WriteFrameTarget::Opaque => vec![WriteFrameTarget::Opaque],
                    WriteFrameTarget::Exact { formal, .. }
                    | WriteFrameTarget::Whole { formal, .. } => {
                        let mut out = Vec::new();
                        for caller_target in arg_targets(*formal) {
                            let Some(next) = compose_target(caller_target, target, max_depth)
                            else {
                                return Ok(None);
                            };
                            out.push(next);
                        }
                        out
                    }
                };
                match binder_map(*binder)? {
                    Ok(caller_binder) => {
                        for target in composed {
                            parameters.push(WriteFrameBinderMapping::Formal {
                                binder: caller_binder,
                                callee_formal: *callee_formal,
                                target,
                            });
                        }
                    }
                    Err(None) => return Ok(None),
                    Err(Some(selected_paths)) => {
                        for (formal, suffix) in selected_paths {
                            if *formal != *callee_formal {
                                continue;
                            }
                            for target in &composed {
                                match target {
                                    WriteFrameTarget::Opaque => return Ok(None),
                                    WriteFrameTarget::Whole { formal, fields } => {
                                        concrete.push((*formal, fields.clone()));
                                    }
                                    WriteFrameTarget::Exact { formal, fields } => {
                                        let Some(path) =
                                            extend_path(*formal, fields, suffix, max_depth)
                                        else {
                                            return Ok(None);
                                        };
                                        concrete.push(path);
                                    }
                                }
                            }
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
