// A Build still admits its full toolchain capture. Only the compiler's
// implicit float catalog can be disconnected from the remaining roots.
// Derive the private part of that catalog from this capture's file bindings.
use super::BuildStageSource;
use language_core::bundled_files::BundledFile;
use source_admission::SourceFile;
use source_text::SourceId;

// Traverse the seed's imports in binding order, then propagate outside
// references through the same edges. Only seed-exclusive files may be removed.
fn private_imports(
    count: usize,
    seed: SourceId,
    imports: impl DoubleEndedIterator<Item = (SourceId, SourceId)>,
) -> Option<(Vec<SourceId>, Vec<bool>)> {
    let mut heads = vec![None; count];
    let mut edges = Vec::with_capacity(imports.size_hint().1.unwrap_or(0));
    for (source, target) in imports.rev() {
        if target.0 >= count {
            return None;
        }
        let head = heads.get_mut(source.0)?;
        edges.push((target, *head));
        *head = Some(edges.len() - 1);
    }
    let mut private = vec![false; count];
    *private.get_mut(seed.0)? = true;
    let mut order = vec![seed];
    let mut cursor = 0;
    while cursor < order.len() {
        let mut edge = heads[order[cursor].0];
        while let Some(position) = edge {
            let (target, next) = edges[position];
            if !private[target.0] {
                private[target.0] = true;
                order.push(target);
            }
            edge = next;
        }
        cursor += 1;
    }
    let mut shared = Vec::new();
    for (index, head) in heads.iter().enumerate() {
        if !private[index] && head.is_some() {
            shared.push(index);
        }
    }
    while let Some(index) = shared.pop() {
        let mut edge = heads[index];
        while let Some(position) = edge {
            let (target, next) = edges[position];
            if private[target.0] {
                private[target.0] = false;
                shared.push(target.0);
            }
            edge = next;
        }
    }
    if !private[seed.0] {
        return None;
    }
    order.retain(|id| private[id.0]);
    Some((order, private))
}

impl BuildStageSource {
    /// External operands do not extend the installed prelude. A missing
    /// binding used by executable code still fails append resolution and
    /// is diagnosed by the ordinary deferred-import reach check.
    pub fn can_share_build_prelude(&self) -> bool {
        self.pending_imports.iter().all(|import| {
            import.target.root.is_some()
                && !import.declarations.is_empty()
                && self
                    .parsed
                    .files
                    .get(import.source)
                    .is_some_and(|file| file.origin == source_admission::SourceOrigin::User)
        })
    }

    fn private_catalog(&self) -> Option<(Vec<SourceId>, Vec<bool>)> {
        let files = &self.parsed.files;
        let seed = files.selected_files().find(|file| {
            files.bundled_core_file(file.source_id) == Some(BundledFile::CoreFloatOperations)
        })?;
        let (private, membership) = private_imports(
            files.len(),
            seed.source_id,
            self.parsed.imports.iter().filter_map(|binding| {
                Some((binding.reference_source(), binding.file_alias_target()?.1))
            }),
        )?;
        if self
            .parsed
            .roots
            .iter()
            .any(|id| membership.get(id.0) != Some(&false))
        {
            return None;
        }
        // Only the seed has to be a compiler intrinsic. Its private proof
        // modules can be ordinary files in the same captured core.
        for id in &private {
            let file = files.get(*id)?;
            if file.origin != source_admission::SourceOrigin::Toolchain
                || file.package_root != seed.package_root
                || file.package_identity.is_some()
                || file.dependency_scope != seed.dependency_scope
                || !files.source_is_selected(*id)
            {
                return None;
            }
        }
        Some((private, membership))
    }

    pub fn implicit_build_catalog(&self) -> Option<Vec<SourceFile>> {
        self.private_catalog()?
            .0
            .into_iter()
            .map(|id| {
                let file = self.parsed.files.get(id)?;
                Some(file.clone())
            })
            .collect()
    }

    pub fn reuse_build_catalog(&mut self, checked: &[SourceFile]) {
        let Some((private, membership)) = self.private_catalog() else {
            return;
        };
        if checked.len() != private.len() || !self.can_share_build_prelude() {
            return;
        }
        if crate::driver::parse_source_batch::syntax_uses_floats(&self.parsed.syntax.trees) {
            return;
        }
        let mut deferred = vec![false; membership.len()];
        for unit in &self.parsed.syntax.deferred {
            let Some(slot) = deferred.get_mut(unit.id.0) else {
                return;
            };
            *slot = true;
            if !membership[unit.id.0] && unit.unit.uses_floats() {
                return;
            }
        }
        use std::hash::BuildHasher;
        let mut captures = arena::InlineProbeTable::with_capacity(checked.len());
        for file in checked {
            captures.push_unchecked(arena::BuildIndexHasher.hash_one(&file.path), file);
        }
        for id in private {
            let Some(file) = self.parsed.files.get(id) else {
                return;
            };
            if !deferred[id.0]
                || !captures.contains(arena::BuildIndexHasher.hash_one(&file.path), |previous| {
                    file.continues_capture_of(previous)
                })
            {
                return;
            }
        }
        self.parsed
            .syntax
            .deferred
            .retain(|unit| !membership[unit.id.0]);
        self.parsed
            .imports
            .retain(|binding| membership.get(binding.reference_source().0) != Some(&true));
    }
}

#[test]
fn catalog_excludes_shared_cycles_and_preserves_binding_order() {
    let imports = [(0, 3), (0, 2), (0, 1), (2, 4), (4, 2), (5, 4), (1, 3)];
    let edges = || {
        imports
            .into_iter()
            .map(|(source, target)| (SourceId(source), SourceId(target)))
    };
    let (order, private) = private_imports(6, SourceId(0), edges()).unwrap();
    assert_eq!(order, [SourceId(0), SourceId(3), SourceId(1)]);
    assert_eq!(private, [true, true, false, true, false, false]);
    assert!(private_imports(6, SourceId(0), edges().chain([(SourceId(4), SourceId(0))])).is_none());
    assert!(private_imports(6, SourceId(0), edges().chain([(SourceId(0), SourceId(6))])).is_none());
}
