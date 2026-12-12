//! The lexical parameters of a data declaration stay part of its nested types.

use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{StaticMachineArgument, StaticSymbolApplication};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{GenericConformanceBound, TypeParameter};

/// Only a shadowed ancestor needs a new spelling in the hoisted declaration.
/// Its source span still identifies the original binder.
#[derive(Default)]
pub(super) struct HiddenParameters {
    pub(super) names: Vec<Identifier>,
}

impl HiddenParameters {
    fn selected<'a>(&'a self, declaration: &'a Identifier) -> &'a Identifier {
        self.names
            .iter()
            .find(|name| name.source_span() == declaration.source_span())
            .unwrap_or(declaration)
    }
}

/// One lexical data header. A selected nested name takes the ordinary static
/// arguments from every enclosing declaration, even when none occur in its fields.
pub(super) struct DataOwner<'a> {
    pub(super) leaf: Identifier,
    pub(super) qualified: String,
    pub(super) parent: Option<&'a DataOwner<'a>>,
    pub(super) lifetimes: &'a [Identifier],
    pub(super) parameters: HandleSpan<TypeParameter>,
    pub(super) bounds: &'a [GenericConformanceBound],
}

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum Namespace {
    Static,
    Lifetime,
}

impl DataOwner<'_> {
    fn scopes(&self) -> impl Iterator<Item = &DataOwner<'_>> {
        std::iter::successors(Some(self), |owner| owner.parent)
    }

    /// Walk original declarations from the innermost scope out. A lifetime and a
    /// static parameter may have the same spelling.
    fn binders<'scope>(
        &'scope self,
        syntax: &'scope SyntaxTrees,
    ) -> impl Iterator<Item = (&'scope str, &'scope Identifier, Namespace)> {
        self.scopes().flat_map(|scope| {
            scope
                .lifetimes
                .iter()
                .map(|binder| (scope.qualified.as_str(), binder, Namespace::Lifetime))
                .chain(
                    syntax
                        .items
                        .type_parameters(scope.parameters)
                        .iter()
                        .map(|parameter| {
                            (scope.qualified.as_str(), &parameter.name, Namespace::Static)
                        }),
                )
        })
    }

    pub(super) fn hidden_parameters(&self, syntax: &SyntaxTrees) -> HiddenParameters {
        if self.parent.is_none() && self.lifetimes.len() <= 1 && self.parameters.len() <= 1 {
            return HiddenParameters::default();
        }
        let mut seen = FlatNamespaceNameSet::new();
        let mut names = Vec::new();
        for (scope, binder, namespace) in self.binders(syntax) {
            let spelling = binder.as_str(syntax);
            if !seen.insert(namespace, spelling) {
                names.push(Identifier::new(
                    format!("{}.{spelling}", scope.replace("::", ".")),
                    binder.source_span(),
                ));
            }
        }
        HiddenParameters { names }
    }

    pub(super) fn header(
        &self,
        syntax: &mut SyntaxTrees,
        hidden: &HiddenParameters,
    ) -> (
        Vec<Identifier>,
        HandleSpan<TypeParameter>,
        Vec<GenericConformanceBound>,
    ) {
        if self.parent.is_none() {
            return (
                self.lifetimes.to_vec(),
                self.parameters,
                self.bounds.to_vec(),
            );
        }
        let mut captures = Vec::new();
        let mut lifetimes = Vec::new();
        let mut bounds = Vec::new();
        let ancestors = self.scopes().skip(1).collect::<Vec<_>>();
        for owner in ancestors.into_iter().rev() {
            lifetimes.extend(
                owner
                    .lifetimes
                    .iter()
                    .map(|name| hidden.selected(name).clone()),
            );
            let mut visible = Vec::new();
            let mut visible_lifetimes = Vec::new();
            // Bind a dependent header in its own lexical scope. The nearest
            // original declaration of a name supplies that spelling.
            if !hidden.names.is_empty() {
                let mut seen = FlatNamespaceNameSet::new();
                for (_, binder, namespace) in owner.binders(syntax) {
                    let spelling = binder.as_str(syntax);
                    if !seen.insert(namespace, spelling) {
                        continue;
                    }
                    let selected = hidden.selected(binder);
                    if selected.as_str(syntax) == spelling {
                        continue;
                    }
                    let substitutions = match namespace {
                        Namespace::Static => &mut visible,
                        Namespace::Lifetime => &mut visible_lifetimes,
                    };
                    substitutions.push((spelling.to_owned(), selected.clone()));
                }
            }
            let (parameters, requirements) = if visible.is_empty() && visible_lifetimes.is_empty() {
                (
                    syntax.items.type_parameters(owner.parameters).to_vec(),
                    owner.bounds.to_vec(),
                )
            } else {
                syntax.copy_nested_data_header(
                    owner.parameters,
                    owner.bounds,
                    &visible,
                    &visible_lifetimes,
                )
            };
            for mut parameter in parameters
                .into_iter()
                .filter(|parameter| parameter.kind.is_inherited_by_nested_data())
            {
                parameter.name = hidden.selected(&parameter.name).clone();
                captures.push(parameter);
            }
            bounds.extend(requirements);
        }
        lifetimes.extend_from_slice(self.lifetimes);
        bounds.extend_from_slice(self.bounds);
        let parameters = if captures.is_empty() {
            self.parameters
        } else {
            captures.extend_from_slice(syntax.items.type_parameters(self.parameters));
            let mut span = HandleSpan::empty();
            for parameter in captures {
                span.push_contiguous(syntax.items.append_type_parameter(parameter));
            }
            span
        };
        (lifetimes, parameters, bounds)
    }

    pub(super) fn applied_member(
        &self,
        syntax: &mut SyntaxTrees,
        mut member: StaticMachineArgument,
        site: source_text::SourceSpan,
        hidden: Option<&HiddenParameters>,
    ) -> StaticMachineArgument {
        for owner in self.scopes() {
            let name = Identifier::new(owner.leaf.as_str(syntax), site);
            let arguments: Vec<_> = syntax
                .items
                .type_parameters(owner.parameters)
                .iter()
                .filter(|parameter| parameter.kind.is_inherited_by_nested_data())
                .map(|parameter| StaticMachineArgument {
                    path: vec![
                        hidden
                            .map_or(&parameter.name, |hidden| hidden.selected(&parameter.name))
                            .clone(),
                    ]
                    .into_boxed_slice(),
                    ..Default::default()
                })
                .collect();
            if arguments.is_empty() && owner.lifetimes.is_empty() {
                let mut path = vec![name];
                path.extend(member.path);
                member.path = path.into_boxed_slice();
            } else {
                member = StaticMachineArgument {
                    path: vec![name].into_boxed_slice(),
                    application: Some(Box::new(StaticSymbolApplication {
                        member: syntax.expressions.insert_static_member(member),
                        arguments: arguments.into_boxed_slice(),
                        lifetime_arguments: owner
                            .lifetimes
                            .iter()
                            .map(|name| hidden.map_or(name, |hidden| hidden.selected(name)).clone())
                            .collect(),
                    })),
                    ..Default::default()
                };
            }
        }
        member
    }

    pub(super) fn requires_arguments(&self, syntax: &SyntaxTrees) -> bool {
        self.scopes().any(|owner| {
            !owner.lifetimes.is_empty()
                || syntax
                    .items
                    .type_parameters(owner.parameters)
                    .iter()
                    .any(|parameter| parameter.kind.is_inherited_by_nested_data())
        })
    }
}

const FLAT_BINDER_HASH_THRESHOLD: usize = 16;

struct FlatNamespaceNameSet<'a> {
    entries: Vec<(Namespace, &'a str)>,
    buckets: Vec<usize>,
}

impl<'a> FlatNamespaceNameSet<'a> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    fn hash_key(namespace: Namespace, spelling: &str) -> usize {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        let tag = match namespace {
            Namespace::Static => 1u64,
            Namespace::Lifetime => 2u64,
        };
        hash ^= tag;
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        for &byte in spelling.as_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        (hash ^ (hash >> 32)) as usize
    }

    fn rebuild_buckets(&mut self, min_entries: usize) {
        let bucket_count = (min_entries.saturating_mul(2)).max(32).next_power_of_two();
        self.buckets.clear();
        self.buckets.resize(bucket_count, usize::MAX);
        let mask = bucket_count - 1;
        for (entry_index, &(namespace, spelling)) in self.entries.iter().enumerate() {
            let mut bucket_index = Self::hash_key(namespace, spelling) & mask;
            while self.buckets[bucket_index] != usize::MAX {
                bucket_index = (bucket_index + 1) & mask;
            }
            self.buckets[bucket_index] = entry_index;
        }
    }

    fn insert(&mut self, namespace: Namespace, spelling: &'a str) -> bool {
        let key = (namespace, spelling);
        if self.buckets.is_empty() {
            match self.entries.last().copied() {
                None => {
                    self.entries.push(key);
                    return true;
                }
                Some(last) if key > last => {
                    self.entries.push(key);
                    return true;
                }
                Some(last) if key == last => return false,
                Some(_) => {}
            }
            if self.entries.len() < FLAT_BINDER_HASH_THRESHOLD {
                match self.entries.binary_search(&key) {
                    Ok(_) => return false,
                    Err(slot) => {
                        self.entries.insert(slot, key);
                        return true;
                    }
                }
            }
            self.rebuild_buckets(self.entries.len() + 1);
        } else if (self.entries.len() + 1) * 2 > self.buckets.len() {
            self.rebuild_buckets(self.entries.len() + 1);
        }

        let mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_key(namespace, spelling) & mask;
        loop {
            let entry_index = self.buckets[bucket_index];
            if entry_index == usize::MAX {
                let new_index = self.entries.len();
                self.entries.push(key);
                self.buckets[bucket_index] = new_index;
                return true;
            }
            if self.entries[entry_index] == key {
                return false;
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }
}
