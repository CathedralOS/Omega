// Tracks enclosing `data` headers so hoisted nested types inherit ancestor
// static and lifetime parameters and disambiguate shadowed binders.

use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{StaticMachineArgument, StaticSymbolApplication};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{GenericConformanceBound, TypeParameter};

/// Only a shadowed ancestor needs a new spelling in the hoisted declaration.
/// Its source span still identifies the original binder.
#[derive(Default)]
pub(super) struct HiddenParameters {
    pub(super) names: Vec<Identifier>, // Disambiguated `Owner.Param` spellings keyed by the original binder's source span.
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
    pub(super) leaf: Identifier, // Unqualified name of this `data` declaration.
    pub(super) qualified: Identifier, // Full hoisted `Outer::Inner` name.
    pub(super) parent: Option<&'a DataOwner<'a>>, // Enclosing `data` scope, if nested.
    pub(super) lifetimes: &'a [Identifier], // This declaration's own raw lifetime parameters (before ancestor inheritance).
    pub(super) parameters: HandleSpan<TypeParameter>, // This declaration's own raw static parameters (before ancestor inheritance).
    pub(super) bounds: &'a [GenericConformanceBound], // This declaration's own conformance bounds.
}

#[derive(Clone, Copy, Eq, PartialEq)]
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
            let qualified = scope.qualified.as_str(syntax);
            scope
                .lifetimes
                .iter()
                .map(move |binder| (qualified, binder, Namespace::Lifetime))
                .chain(
                    syntax
                        .items
                        .type_parameters(scope.parameters)
                        .iter()
                        .map(move |parameter| (qualified, &parameter.name, Namespace::Static)),
                )
        })
    }

    pub(super) fn hidden_parameters(&self, syntax: &SyntaxTrees) -> HiddenParameters {
        if self.parent.is_none() && self.lifetimes.len() <= 1 && self.parameters.len() <= 1 {
            return HiddenParameters::default();
        }
        let mut seen = BinderNames::for_scope(self);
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
                let mut seen = BinderNames::for_scope(owner);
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
                    substitutions.push((Box::from(spelling), selected.clone()));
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

const INLINE_BINDERS: usize = 8;
type BinderSlot<'a> = Option<(Namespace, &'a str)>;

enum BinderNames<'a> {
    Inline([BinderSlot<'a>; INLINE_BINDERS]), // Linear scan for scopes with <= 8 total binders; zero heap allocation.
    Hashed(std::sync::Arc<[BinderSlot<'a>]>), // Power-of-two FNV-1a open-addressed table sized for <= 2/3 load factor.
}

impl<'a> BinderNames<'a> {
    // Each declaration contributes at most one spelling. Size the table once
    // for that upper bound and keep the load factor at or below two thirds.
    fn for_scope(owner: &DataOwner<'_>) -> Self {
        let count: usize = owner
            .scopes()
            .map(|scope| scope.lifetimes.len() + scope.parameters.len())
            .sum();
        if count <= INLINE_BINDERS {
            Self::Inline([None; INLINE_BINDERS])
        } else {
            let capacity = (count + count.div_ceil(2)).next_power_of_two();
            Self::Hashed(std::sync::Arc::from(vec![None; capacity]))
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

    fn insert(&mut self, namespace: Namespace, spelling: &'a str) -> bool {
        let key = (namespace, spelling);
        let (slots, start) = match self {
            Self::Inline(slots) => (slots.as_mut_slice(), 0),
            Self::Hashed(slots) => {
                let start = Self::hash_key(namespace, spelling) & (slots.len() - 1);
                let slots = std::sync::Arc::get_mut(slots).expect("unique BinderNames table");
                (slots, start)
            }
        };
        let (before, after) = slots.split_at_mut(start);
        for slot in after.iter_mut().chain(before) {
            match slot {
                Some(existing) if *existing == key => return false,
                Some(_) => {}
                None => {
                    *slot = Some(key);
                    return true;
                }
            }
        }
        unreachable!("each binder has a reserved slot")
    }
}
