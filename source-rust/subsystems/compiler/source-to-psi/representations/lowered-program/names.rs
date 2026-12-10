/*
What a diagnostic may call the constructs of one machine: its name, its
state's name, the authored text of its contract clauses, the binder each
evaluated value lands in, the text of each call's arguments, and the statement
position of each exit.

The lowered form carries identities and spans but no binder names, so a
rejection on the lowered route could say "requires clause 1 of the called
machine" but not "requires contract for call halve from run: count > 1". The
reader has the typed trees, where every name is an `Identifier` and every
expression renders through `ExpressionTable::display_name`, the same
rendering the deleted checker's messages use. So the reader records the
names here as it reads, and the checker renders its messages from this table
and the lowered form together. Nothing here is read back from source text
(`tools/ratchets/source_text_reads.txt`), and nothing here decides anything: no
identity, verdict or obligation depends on it.

Bindings and calls are keyed by the source span the lowered form already
gives each construct (`MachineSources`), because that is the one
correspondence an obligation carries back to the source: an operation's site
is its operator, which lies inside exactly one binding's expression tree.
*/

use source_text::SourceSpan;

/// Byte slice inside `MachineNames::text`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct NameSpan {
    start: u32,
    len: u32,
}

/// Compact handle stored per binding span inside `MachineNames::bindings`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinderRef {
    Local(NameSpan),
    ReturnValue,
}

/// One machine's names, for diagnostics only.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MachineNames {
    /// Flat contiguous text slab holding binding names, call argument texts,
    /// callee names, loan lender names, and arm labels for this machine.
    pub text: String,
    /// The declaration's name as authored; for a machine stage 04 generated
    /// to close a static application, its template's.
    pub machine: String,
    /// Where that declaration is written, so a refusal of a construct with
    /// no position of its own still names the file, line and column of the
    /// machine it is in (a machine of a dependency such as `system` included).
    pub declared: Option<SourceSpan>,
    /// The name of the machine's one state.
    pub state: String,
    /// The formals' names in position order.
    pub formals: Vec<String>,
    /// Checked-to-authored parameter positions when a reference contributes
    /// several erased scalar formals. Empty for the one-to-one layout.
    pub formal_sources: Vec<usize>,
    /// The authored text of each `requires` clause, in the canonical order
    /// `Signature::requires` holds them: a `CallRequirement`'s `clause`
    /// indexes this.
    pub requires: Vec<ClauseText>,
    /// The authored text of each `ensures` clause, in authored order, as
    /// `Signature::ensures`.
    pub ensures: Vec<ClauseText>,
    /// The span of every node of a value expression whose result a binder
    /// receives: a local's initializer or an assignment of a whole value,
    /// and the value an arm completes the machine with.
    pub bindings: Vec<(SourceSpan, BinderRef)>,
    /// Flat slab of call argument text spans referenced by `calls`.
    pub call_args: Vec<NameSpan>,
    /// The span of each call this machine makes and its slice `(start, len)`
    /// into `call_args`.
    pub calls: Vec<(SourceSpan, u32, u32)>,
    /// The span of each call to a named machine or boundary requirement and
    /// that callee's authored name, so a diagnostic can name a callee that
    /// has no `MachineNames` of its own, such as `SelectedForward::forward`.
    /// A call through a callable value names no declaration and has none.
    pub callees: Vec<(SourceSpan, NameSpan)>,
    /// The span of each call to a boundary requirement and that
    /// requirement's formals and `requires` texts, in the canonical order of
    /// its signature, so a refused requirement can be stated over the call's
    /// actuals like an ordinary callee's.
    pub callee_requires: Vec<(SourceSpan, Vec<String>, Vec<ClauseText>)>,
    /// The span of each call that lends storage, the position among the
    /// call's runtime actuals of each argument that is a loan, and the
    /// binding at the root of the lent place as authored.
    pub loans: Vec<(SourceSpan, usize, NameSpan)>,
    /// The span of each exit, an arm's transition or the final value
    /// expression, and the position of its statement in the state's body,
    /// counted from 0 as the deleted checker counted "at statement N".
    pub exits: Vec<(SourceSpan, usize)>,
    /// The statement position of the exit that falls off the end of a unit
    /// body: the last statement when it is an expression, else one past it.
    pub fall_off: usize,
    /// How a warning about an authored arm names it: the pattern as authored
    /// (`true`, `7`, `Shape::Dot`), or `_` for an arm that takes whatever the
    /// arms before it did not, and its construct, as in "the `true` arm of a
    /// match". A transition arm is keyed by its span; a value `match` arm by
    /// the span of its value, which is how lowering knows the arm
    /// (`MachineSources::branches`).
    pub arms: Vec<(SourceSpan, NameSpan)>,
    /// Checked pattern arms omitted because an earlier unconditional case
    /// or wildcard already matches them: (later arm, earlier covering arm).
    /// These source coordinates grant no proof or execution authority.
    pub shadowed_patterns: Vec<(SourceSpan, SourceSpan)>,
}

/// What receives the value an operation computes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Binder<'a> {
    /// A formal or local, by its authored name.
    Local(&'a str),
    /// The value the machine completes with.
    ReturnValue,
}

/// A clause's authored text with each formal left open, so it can be stated
/// over a call's actuals.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ClauseText {
    pub pieces: Vec<Piece>,
    pub source: Option<SourceSpan>,
}

impl From<Vec<Piece>> for ClauseText {
    fn from(pieces: Vec<Piece>) -> Self {
        Self {
            pieces,
            source: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Piece {
    Text(String),
    /// The formal at this position.
    Formal(usize),
}

impl ClauseText {
    pub fn push_text(&mut self, text: &str) {
        match self.pieces.last_mut() {
            Some(Piece::Text(last)) => last.push_str(text),
            _ => self.pieces.push(Piece::Text(text.to_owned())),
        }
    }

    /// The text with each formal replaced by `formal(position)`.
    pub fn render(&self, formal: &dyn Fn(usize) -> String) -> String {
        let mut rendered = String::with_capacity(self.estimated_rendered_len());
        for piece in &self.pieces {
            match piece {
                Piece::Text(text) => rendered.push_str(text),
                Piece::Formal(position) => rendered.push_str(&formal(*position)),
            }
        }
        rendered
    }

    /// Renders the clause by borrowing each formal's spelling directly without
    /// allocating a temporary `String` per formal occurrence.
    pub fn render_str<'a>(&self, formal: impl Fn(usize) -> &'a str) -> String {
        let mut rendered = String::with_capacity(self.estimated_rendered_len());
        for piece in &self.pieces {
            match piece {
                Piece::Text(text) => rendered.push_str(text),
                Piece::Formal(position) => rendered.push_str(formal(*position)),
            }
        }
        rendered
    }

    fn estimated_rendered_len(&self) -> usize {
        self.pieces
            .iter()
            .map(|piece| match piece {
                Piece::Text(text) => text.len(),
                Piece::Formal(_) => 4,
            })
            .sum()
    }
}

impl MachineNames {
    fn intern_text(&mut self, value: &str) -> NameSpan {
        if value.is_empty() {
            return NameSpan { start: 0, len: 0 };
        }
        let start = u32::try_from(self.text.len()).expect("machine diagnostic text fits in u32");
        let len = u32::try_from(value.len()).expect("diagnostic name fits in u32");
        self.text.push_str(value);
        NameSpan { start, len }
    }

    fn text_slice(&self, span: NameSpan) -> &str {
        let start = span.start as usize;
        let end = start + span.len as usize;
        &self.text[start..end]
    }

    pub fn intern_local_binder(&mut self, name: &str) -> BinderRef {
        BinderRef::Local(self.intern_text(name))
    }

    pub fn push_binding(&mut self, site: SourceSpan, binder: BinderRef) {
        self.bindings.push((site, binder));
    }

    pub fn push_call(
        &mut self,
        site: SourceSpan,
        arguments: impl IntoIterator<Item = impl AsRef<str>>,
    ) {
        let iter = arguments.into_iter();
        self.call_args.reserve(iter.size_hint().0);
        let start = u32::try_from(self.call_args.len()).expect("call arg slab fits in u32");
        for arg in iter {
            let span = self.intern_text(arg.as_ref());
            self.call_args.push(span);
        }
        let len = u32::try_from(self.call_args.len()).expect("call arg slab fits in u32") - start;
        self.calls.push((site, start, len));
    }

    pub fn push_callee(&mut self, site: SourceSpan, name: &str) {
        let span = self.intern_text(name);
        self.callees.push((site, span));
    }

    pub fn push_loan(&mut self, site: SourceSpan, position: usize, lender: &str) {
        let span = self.intern_text(lender);
        self.loans.push((site, position, span));
    }

    pub fn push_arm(&mut self, site: SourceSpan, label: &str) {
        let span = self.intern_text(label);
        self.arms.push((site, span));
    }

    pub fn arm(&self, site: SourceSpan) -> Option<&str> {
        self.arms
            .iter()
            .find(|(at, _)| *at == site)
            .map(|(_, label)| self.text_slice(*label))
    }

    pub fn compact(&mut self) {
        fn shrink<T>(vec: &mut Vec<T>) {
            let len = vec.len();
            let cap = vec.capacity();
            if cap >= 16 && cap > len + len / 8 {
                vec.shrink_to_fit();
            }
        }
        if self.text.capacity() >= 32
            && self.text.capacity() > self.text.len() + self.text.len() / 8
        {
            self.text.shrink_to_fit();
        }
        shrink(&mut self.bindings);
        shrink(&mut self.call_args);
        shrink(&mut self.calls);
        shrink(&mut self.callees);
        shrink(&mut self.callee_requires);
        shrink(&mut self.loans);
        shrink(&mut self.exits);
        shrink(&mut self.arms);
        shrink(&mut self.shadowed_patterns);
        shrink(&mut self.formals);
        shrink(&mut self.formal_sources);
        shrink(&mut self.requires);
        shrink(&mut self.ensures);
    }

    pub fn formal_name(&self, checked_position: usize) -> Option<&String> {
        let position = if self.formal_sources.is_empty() {
            checked_position
        } else {
            *self.formal_sources.get(checked_position)?
        };
        self.formals.get(position)
    }

    /// The clause as authored, over this machine's own formals.
    pub fn authored(&self, clause: &ClauseText) -> String {
        clause.render_str(|position| self.formals.get(position).map_or("?", String::as_str))
    }

    /// What receives the value computed at `site`.
    pub fn binder(&self, site: SourceSpan) -> Option<Binder<'_>> {
        self.bindings
            .iter()
            .find(|(span, _)| *span == site)
            .map(|(_, binder)| match *binder {
                BinderRef::Local(name) => Binder::Local(self.text_slice(name)),
                BinderRef::ReturnValue => Binder::ReturnValue,
            })
    }

    /// The statement position of the exit at `site`.
    pub fn exit_statement(&self, site: crate::program::SourceOrigin) -> Option<usize> {
        match site {
            crate::program::SourceOrigin::Authored(site) => self
                .exits
                .iter()
                .find(|(span, _)| *span == site)
                .map(|(_, position)| *position),
            crate::program::SourceOrigin::Unpositioned(
                crate::program::Unpositioned::ImplicitReturn,
            ) => Some(self.fall_off),
            crate::program::SourceOrigin::Unpositioned(_) => None,
        }
    }

    /// The binding at the root of the place the call at `site` lends at
    /// argument `position`.
    pub fn lender(&self, site: SourceSpan, position: usize) -> Option<&str> {
        self.loans
            .iter()
            .find(|(span, at, _)| *span == site && *at == position)
            .map(|(_, _, name)| self.text_slice(*name))
    }

    /// The authored name of the machine or boundary requirement the call at
    /// `site` names.
    pub fn callee(&self, site: SourceSpan) -> Option<&str> {
        self.callees
            .iter()
            .find(|(span, _)| *span == site)
            .map(|(_, name)| self.text_slice(*name))
    }

    /// The formals and `requires` texts of the boundary requirement called
    /// at `site`.
    pub fn callee_requires(&self, site: SourceSpan) -> Option<(&[String], &[ClauseText])> {
        self.callee_requires
            .iter()
            .find(|(span, _, _)| *span == site)
            .map(|(_, formals, requires)| (formals.as_slice(), requires.as_slice()))
    }

    /// The argument texts of the call at `site`.
    pub fn arguments(&self, site: SourceSpan) -> Option<Vec<&str>> {
        self.calls
            .iter()
            .find(|(span, _, _)| *span == site)
            .map(|(_, start, len)| {
                let start = *start as usize;
                let end = start + *len as usize;
                self.call_args[start..end]
                    .iter()
                    .map(|span| self.text_slice(*span))
                    .collect()
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use source_text::{SourceId, Span};

    fn span(start: usize, end: usize) -> SourceSpan {
        SourceSpan::new(SourceId(1), Span::new(start, end))
    }

    #[test]
    fn machine_names_intern_lookups_formal_projection_and_authored_rendering() {
        let mut names = MachineNames {
            formals: vec![String::from("count"), String::from("limit")],
            fall_off: 5,
            ..Default::default()
        };

        assert_eq!(names.formal_name(0).map(String::as_str), Some("count"));
        assert_eq!(names.formal_name(1).map(String::as_str), Some("limit"));
        assert_eq!(names.formal_name(2), None);

        names.formal_sources.push(1);
        assert_eq!(names.formal_name(0).map(String::as_str), Some("limit"));
        assert_eq!(names.formal_name(1), None);

        let site_a = span(10, 20);
        let site_b = span(30, 40);
        let local = names.intern_local_binder("total");
        names.push_binding(site_a, local);
        names.push_binding(site_b, BinderRef::ReturnValue);
        assert_eq!(names.binder(site_a), Some(Binder::Local("total")));
        assert_eq!(names.binder(site_b), Some(Binder::ReturnValue));

        names.push_call(site_a, ["x", "y"]);
        assert_eq!(names.arguments(site_a), Some(vec!["x", "y"]));
        names.push_callee(site_a, "halve");
        names.push_loan(site_a, 1, "buf");
        names.push_arm(site_b, "true");
        names.exits.push((site_a, 3));
        assert_eq!(names.callee(site_a), Some("halve"));
        assert_eq!(names.lender(site_a, 1), Some("buf"));
        assert_eq!(names.lender(site_a, 0), None);
        assert_eq!(names.arm(site_b), Some("true"));
        assert_eq!(
            names.exit_statement(crate::program::SourceOrigin::Authored(site_a)),
            Some(3)
        );
        assert_eq!(
            names.exit_statement(crate::program::SourceOrigin::Unpositioned(
                crate::program::Unpositioned::ImplicitReturn,
            )),
            Some(5)
        );

        let mut clause = ClauseText::default();
        clause.pieces.push(Piece::Formal(0));
        clause.push_text(" >");
        clause.push_text(" ");
        assert_eq!(clause.pieces.len(), 2);
        clause.pieces.push(Piece::Formal(99));
        assert_eq!(names.authored(&clause), "count > ?");
        assert_eq!(
            clause.render(&|pos| if pos == 0 {
                String::from("n")
            } else {
                String::from("?")
            }),
            "n > ?"
        );

        names.formal_sources.reserve(64);
        names.compact();
        assert!(names.formal_sources.capacity() < 64);
    }
}
