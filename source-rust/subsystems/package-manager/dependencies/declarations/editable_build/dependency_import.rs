// Resolves `{omega}/build/dependency.omg` helper imports and picks non-colliding aliases for `build.omg` edits.

use syntax_trees::SyntaxTrees;
use syntax_trees::item::{Item, UseItem};

fn file_aliases(trees: &SyntaxTrees) -> impl Iterator<Item = (&str, bool)> {
    trees.root_items().filter_map(|item| {
        let Item::Use(UseItem {
            root,
            components,
            alias,
            ..
        }) = item
        else {
            return None;
        };
        let is_dependency = root
            .as_ref()
            .is_some_and(|root| root.as_str(trees) == "omega")
            && matches!(trees.items.identifier_path_members(*components), [dir, file]
                if dir.as_str(trees) == "build" && file.as_str(trees) == "dependency");
        Some((alias.as_str(trees), is_dependency))
    })
}

pub(crate) fn helper<'a>(trees: &SyntaxTrees, target: &'a str) -> Option<&'a str> {
    let (alias, member) = target.strip_prefix('|')?.split_once("|::")?;
    file_aliases(trees)
        .any(|(name, installed)| name == alias && installed)
        .then_some(member)
}

pub(crate) struct DependencyImport {
    pub alias: String, // Existing import alias for `{omega}/build/dependency.omg`, or first unused `dependency`/`dependency_<N>`.
    insert: bool, // True only when no `{omega}/build/dependency.omg` import exists yet and the edit needs one.
}

impl DependencyImport {
    pub fn for_edit(trees: &SyntaxTrees, required: bool) -> Self {
        let mut base_taken = false;
        let mut used_suffixes = Vec::new();
        for (taken, installed) in file_aliases(trees) {
            if installed {
                return Self {
                    alias: taken.to_owned(),
                    insert: false,
                };
            }
            if taken == "dependency" {
                base_taken = true;
            } else if let Some(rest) = taken.strip_prefix("dependency_")
                && !rest.is_empty()
                && !rest.starts_with('0')
                && rest.bytes().all(|byte| byte.is_ascii_digit())
                && let Ok(suffix) = rest.parse::<u32>()
                && suffix >= 2
            {
                used_suffixes.push(suffix);
            }
        }
        let alias = if !base_taken {
            "dependency".to_owned()
        } else {
            used_suffixes.sort_unstable();
            used_suffixes.dedup();
            let mut next = 2u32;
            for suffix in used_suffixes {
                if suffix == next {
                    next = next
                        .checked_add(1)
                        .expect("a finite file uses finitely many aliases");
                } else if suffix > next {
                    break;
                }
            }
            format!("dependency_{next}")
        };
        Self {
            alias,
            insert: required,
        }
    }

    fn required_declaration(&self) -> Option<String> {
        self.insert.then(|| {
            let suffix = if self.alias == "dependency" {
                String::new()
            } else {
                format!(" as {}", self.alias)
            };
            format!("use {{omega}}/build/dependency.omg{suffix};")
        })
    }

    pub fn include_in(&self, source: String) -> String {
        let Some(declaration) = self.required_declaration() else {
            return source;
        };
        let newline = if source.contains("\r\n") {
            "\r\n"
        } else {
            "\n"
        };
        format!("{declaration}{newline}{newline}{source}")
    }

    pub fn manual_proposal(&self, statement: String) -> String {
        match self.required_declaration() {
            Some(declaration) => format!(
                "Add at file scope\n{declaration}\n\nAdd inside the Build machine\n{statement}"
            ),
            None => statement,
        }
    }
}
