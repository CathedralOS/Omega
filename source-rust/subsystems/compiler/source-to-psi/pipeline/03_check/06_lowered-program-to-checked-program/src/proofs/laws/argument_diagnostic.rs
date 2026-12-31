// Render the kernel's substituted types in the named definition's source scope.
// This path runs only after a refusal and does no inference or conversion.
use super::{CoreError, SignatureEntry, TermArena, TermHandle};
use mathematical_kernel::{KernelSort, KernelTerm};
use terminal_check_tables::mathematics::{ArgumentSite, ArgumentSources};

pub(super) fn describe(
    error: &CoreError,
    declaration: usize,
    sources: &ArgumentSources,
    entries: &[SignatureEntry],
    arena: &TermArena,
) -> Option<(source_text::SourceSpan, String)> {
    let CoreError::ArgumentTypeMismatch {
        application,
        ref bindings,
        expected,
        actual,
    } = *error
    else {
        return None;
    };
    // The arena interns terms across declarations. A handle alone cannot
    // identify a binder or an occurrence of a call in the source.
    let site = sources.sites.iter().find(|site| {
        site.declaration == declaration
            && site.application == application
            && matches_scope(sources, site.scope, bindings)
    })?;
    let printer = Printer {
        arena,
        entries,
        sources,
        site,
    };
    let callee = printer.callee(application);
    let expected = printer.render(expected);
    let actual = printer.render(actual);
    Some((
        site.span,
        format!(
            "ArgumentTypeMismatch: argument {} of {callee} has the wrong type. Expected {expected}, found {actual}",
            site.position
        ),
    ))
}

// The same open term (for example, the innermost variable applied to
// its neighbor) can occur under different binders even in one declaration.
fn matches_scope(
    sources: &ArgumentSources,
    mut scope: Option<usize>,
    bindings: &[TermHandle],
) -> bool {
    for &domain in bindings.iter().rev() {
        let Some(binder) = scope.and_then(|slot| sources.binders.get(slot)) else {
            return false;
        };
        if binder.domain != domain {
            return false;
        }
        scope = binder.parent;
    }
    scope.is_none()
}

struct Printer<'a> {
    arena: &'a TermArena,
    entries: &'a [SignatureEntry],
    sources: &'a ArgumentSources,
    site: &'a ArgumentSite,
}

impl Printer<'_> {
    fn name(&self, index: u32) -> &str {
        let mut scope = self.site.scope;
        for distance in 0..=index.min(255) {
            let Some(binder) = scope.and_then(|slot| self.sources.binders.get(slot)) else {
                break;
            };
            if distance == index {
                return binder.name.as_deref().unwrap_or("_");
            }
            scope = binder.parent;
        }
        "…"
    }

    fn callee(&self, mut handle: TermHandle) -> String {
        for _ in 0..64 {
            let KernelTerm::Apply { function, .. } = self.arena.node(handle) else {
                return self.render(handle);
            };
            handle = function.handle();
        }
        "…".into()
    }

    fn render(&self, handle: TermHandle) -> String {
        // Bound both work on shared subterms and diagnostic text.
        let mut remaining = 48;
        self.term(handle, 0, &mut remaining)
    }

    fn term(&self, handle: TermHandle, depth: u32, remaining: &mut usize) -> String {
        if *remaining == 0 || depth >= 12 {
            return "…".into();
        }
        *remaining -= 1;
        match self.arena.node(handle) {
            KernelTerm::Variable(index) if index < depth => format!("_{}", depth - index),
            KernelTerm::Variable(index) => short_name(self.name(index - depth)),
            KernelTerm::Constant { declaration, .. } => self
                .entries
                .get(declaration as usize)
                .map_or_else(|| "…".into(), |entry| short_name(&entry.name)),
            KernelTerm::Apply { .. } => {
                let mut head = handle;
                let mut arguments = Vec::new();
                while let KernelTerm::Apply { function, argument } = self.arena.node(head) {
                    if *remaining == 0 {
                        return "…".into();
                    }
                    *remaining -= 1;
                    arguments.push(argument.handle());
                    head = function.handle();
                }
                let name = self.term(head, depth, remaining);
                let values = arguments
                    .into_iter()
                    .rev()
                    .map(|arg| self.term(arg, depth, remaining))
                    .collect::<Vec<_>>();
                format!("{name}({})", values.join(", "))
            }
            KernelTerm::Pi { domain, codomain } => {
                let input = self.term(domain.handle(), depth, remaining);
                let output = self.term(codomain.handle(), depth + 1, remaining);
                format!("(_{}: {input}) -> {output}", depth + 1)
            }
            KernelTerm::Sort(sort) => match sort {
                KernelSort::StrictConst(level) => format!("Strict<{level}>"),
                KernelSort::TypeConst(level) => format!("Type<{level}>"),
                KernelSort::TypeParam(_) | KernelSort::TypeComplex(_) => "Type<…>".into(),
                KernelSort::StrictParam(_) | KernelSort::StrictComplex(_) => "Strict<…>".into(),
            },
            KernelTerm::Dummy
            | KernelTerm::Lambda { .. }
            | KernelTerm::Sigma { .. }
            | KernelTerm::Pair { .. }
            | KernelTerm::Fst { .. }
            | KernelTerm::Snd { .. }
            | KernelTerm::Two
            | KernelTerm::TwoZero
            | KernelTerm::TwoOne
            | KernelTerm::CaseTwo { .. }
            | KernelTerm::Id { .. }
            | KernelTerm::Refl { .. }
            | KernelTerm::IdEliminate { .. }
            | KernelTerm::Empty
            | KernelTerm::EmptyEliminate { .. }
            | KernelTerm::Squash { .. }
            | KernelTerm::SquashIntro { .. }
            | KernelTerm::SquashEliminate { .. }
            | KernelTerm::Box { .. }
            | KernelTerm::BoxIntro { .. }
            | KernelTerm::BoxEliminate { .. } => "…".into(),
        }
    }
}

fn short_name(name: &str) -> String {
    let mut chars = name.chars();
    let mut short: String = chars.by_ref().take(64).collect();
    if chars.next().is_some() {
        short.push('…');
    }
    short
}
