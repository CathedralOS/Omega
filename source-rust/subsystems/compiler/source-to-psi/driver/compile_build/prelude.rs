// A Build still admits its full toolchain capture. Only the compiler's
// implicit float catalog can be disconnected from the remaining roots.
// Derive the private part of that catalog from this capture's file bindings.
use super::BuildStageSource;
use language_core::bundled_files::BundledFile;
use source_admission::SourceFile;
use source_text::SourceId;
use syntax_trees::SyntaxTrees;

fn needs_float_operations(syntax: &SyntaxTrees) -> bool {
    syntax
        .type_references
        .iter_type_references()
        .any(|(_, node)| {
            node.as_named()
                .is_some_and(|name| matches!(name.as_str(syntax), "f32" | "f64"))
        })
        || syntax
            .expressions
            .iter_expressions()
            .any(|(_, node)| matches!(node, syntax_trees::expression::ExpressionNode::Float(_)))
}

impl BuildStageSource {
    fn private_catalog(&self) -> Option<Vec<SourceId>> {
        let files = &self.parsed.files;
        let seed = files.selected_files().find(|file| {
            files.bundled_core_file(file.source_id) == Some(BundledFile::CoreFloatOperations)
        })?;
        let mut private = vec![seed.source_id];
        let edges = self
            .parsed
            .imports
            .iter()
            .filter_map(|binding| {
                Some((binding.reference_source(), binding.file_alias_target()?.1))
            })
            .collect::<Vec<_>>();
        let mut cursor = 0;
        while cursor < private.len() {
            for &(source, target) in &edges {
                if source == private[cursor] && !private.contains(&target) {
                    private.push(target);
                }
            }
            cursor += 1;
        }
        // Keep every shared dependency, including its own imports.
        loop {
            let previous = private.len();
            for &(source, target) in &edges {
                if !private.contains(&source) {
                    private.retain(|id| *id != target);
                }
            }
            if previous == private.len() {
                break;
            }
        }
        if !private.contains(&seed.source_id)
            || self.parsed.roots.iter().any(|id| private.contains(id))
        {
            return None;
        }
        Some(private)
    }

    pub fn implicit_build_catalog(&self) -> Option<Vec<SourceFile>> {
        self.private_catalog()?
            .into_iter()
            .map(|id| {
                let file = self.parsed.files.get(id)?;
                self.parsed.files.bundled_core_file(id)?;
                Some(file.clone())
            })
            .collect()
    }

    pub fn reuse_build_catalog(&mut self, checked: &[SourceFile]) {
        let Some(private) = self.private_catalog() else {
            return;
        };
        if checked.len() != private.len() || !self.pending_imports.is_empty() {
            return;
        }
        for id in &private {
            let Some(file) = self.parsed.files.get(*id) else {
                return;
            };
            if !checked
                .iter()
                .any(|previous| file.continues_capture_of(previous))
                || !self
                    .parsed
                    .syntax
                    .deferred
                    .iter()
                    .any(|unit| unit.id == *id)
            {
                return;
            }
        }
        if needs_float_operations(&self.parsed.syntax.trees)
            || self.parsed.syntax.deferred.iter().any(|unit| {
                !private.contains(&unit.id)
                    && match unit.unit.parsed_unit() {
                        Ok(parsed) => needs_float_operations(&parsed.syntax),
                        Err(_) => true,
                    }
            })
        {
            return;
        }
        self.parsed
            .syntax
            .deferred
            .retain(|unit| !private.contains(&unit.id));
        self.parsed
            .imports
            .retain(|binding| !private.contains(&binding.reference_source()));
    }
}
