//! Hot expression dispatch and page-local payload coordinates.
use super::{ExpressionHandle, ExpressionNode, ExpressionTable, TableCallExpression, coordinate};
use arena::Handle;
use std::sync::{Arc, OnceLock, Weak};

#[derive(
    Debug,
    Default,
    Clone,
    Copy,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
#[repr(u8)]
pub enum ExpressionKind {
    #[default]
    Match,
    Block,
    SavedSubject,
    ArrayLiteral,
    Atomic,
    Binary,
    Cast,
    Call,
    Float,
    UndeterminedNaN,
    Indexed,
    Integer,
    Membership,
    Member,
    Borrow,
    Name,
    Range,
    RequirementBinding,
    StructLiteral,
    String,
    Unary,
    TypeExpression,
    ZeroValue,
    True,
    False,
}
impl ExpressionKind {
    pub(super) fn is_constant(self) -> bool {
        matches!(self, Self::True | Self::False)
    }

    pub(super) fn constant(self) -> &'static ExpressionNode {
        match self {
            Self::True => &ExpressionNode::Boolean(true),
            Self::False => &ExpressionNode::Boolean(false),
            Self::Match
            | Self::Block
            | Self::SavedSubject
            | Self::ArrayLiteral
            | Self::Atomic
            | Self::Binary
            | Self::Cast
            | Self::Call
            | Self::Float
            | Self::UndeterminedNaN
            | Self::Indexed
            | Self::Integer
            | Self::Membership
            | Self::Member
            | Self::Borrow
            | Self::Name
            | Self::Range
            | Self::RequirementBinding
            | Self::StructLiteral
            | Self::String
            | Self::Unary
            | Self::TypeExpression
            | Self::ZeroValue => panic!("missing expression payload for {self:?}"),
        }
    }
}

impl ExpressionNode {
    pub(super) fn kind(&self) -> ExpressionKind {
        match self {
            Self::Boolean(true) => ExpressionKind::True,
            Self::Boolean(false) => ExpressionKind::False,
            Self::Match(_) => ExpressionKind::Match,
            Self::Block(_) => ExpressionKind::Block,
            Self::SavedSubject(_) => ExpressionKind::SavedSubject,
            Self::ArrayLiteral(_) => ExpressionKind::ArrayLiteral,
            Self::Atomic(_) => ExpressionKind::Atomic,
            Self::Binary(_) => ExpressionKind::Binary,
            Self::Cast(_) => ExpressionKind::Cast,
            Self::Call(_) => ExpressionKind::Call,
            Self::Float(_) => ExpressionKind::Float,
            Self::UndeterminedNaN(_) => ExpressionKind::UndeterminedNaN,
            Self::Indexed(_) => ExpressionKind::Indexed,
            Self::Integer(_) => ExpressionKind::Integer,
            Self::Membership(_) => ExpressionKind::Membership,
            Self::Member(_) => ExpressionKind::Member,
            Self::Borrow(_) => ExpressionKind::Borrow,
            Self::Name { .. } => ExpressionKind::Name,
            Self::Range(_) => ExpressionKind::Range,
            Self::RequirementBinding(_) => ExpressionKind::RequirementBinding,
            Self::StructLiteral(_) => ExpressionKind::StructLiteral,
            Self::String(_) => ExpressionKind::String,
            Self::Unary(_) => ExpressionKind::Unary,
            Self::TypeExpression(_) => ExpressionKind::TypeExpression,
            Self::ZeroValue(_) => ExpressionKind::ZeroValue,
        }
    }
}

impl ExpressionNode<Arc<TableCallExpression>> {
    pub(super) fn into_stored(self) -> ExpressionNode {
        match self {
            Self::Name {
                members,
                application,
            } => ExpressionNode::Name {
                members,
                application,
            },
            Self::Call(call) => ExpressionNode::Call(CallRow::new(Arc::unwrap_or_clone(call))),
            Self::Match(value) => ExpressionNode::Match(value),
            Self::Block(value) => ExpressionNode::Block(value),
            Self::SavedSubject(value) => ExpressionNode::SavedSubject(value),
            Self::ArrayLiteral(value) => ExpressionNode::ArrayLiteral(value),
            Self::Atomic(value) => ExpressionNode::Atomic(value),
            Self::Binary(value) => ExpressionNode::Binary(value),
            Self::Boolean(value) => ExpressionNode::Boolean(value),
            Self::Cast(value) => ExpressionNode::Cast(value),
            Self::Float(value) => ExpressionNode::Float(value),
            Self::UndeterminedNaN(value) => ExpressionNode::UndeterminedNaN(value),
            Self::Indexed(value) => ExpressionNode::Indexed(value),
            Self::Integer(value) => ExpressionNode::Integer(value),
            Self::Membership(value) => ExpressionNode::Membership(value),
            Self::Member(value) => ExpressionNode::Member(value),
            Self::Borrow(value) => ExpressionNode::Borrow(value),
            Self::Range(value) => ExpressionNode::Range(value),
            Self::RequirementBinding(value) => ExpressionNode::RequirementBinding(value),
            Self::StructLiteral(value) => ExpressionNode::StructLiteral(value),
            Self::String(value) => ExpressionNode::String(value),
            Self::Unary(value) => ExpressionNode::Unary(value),
            Self::TypeExpression(value) => ExpressionNode::TypeExpression(value),
            Self::ZeroValue(value) => ExpressionNode::ZeroValue(value),
        }
    }
}

impl ExpressionTable {
    #[inline]
    pub fn kind(&self, handle: ExpressionHandle) -> ExpressionKind {
        *self.kinds.get(coordinate(handle))
    }

    pub fn calls(&self) -> impl Iterator<Item = (ExpressionHandle, &TableCallExpression)> {
        self.kinds
            .iter()
            .filter(|(_, kind)| **kind == ExpressionKind::Call)
            .map(|(slot, _)| {
                let handle = Handle::from_parts(slot.arena_index(), slot.generation());
                (handle, self.call(handle))
            })
    }

    pub fn call_if_present(&self, handle: ExpressionHandle) -> Option<&TableCallExpression> {
        (self.kind(handle) == ExpressionKind::Call).then(|| self.call(handle))
    }

    pub(super) fn store_payload(&mut self, kind: ExpressionKind, node: ExpressionNode) -> u32 {
        if kind.is_constant() {
            0
        } else {
            self.expressions.append(node).arena_index()
        }
    }

    pub(super) fn payload_mut(&mut self, handle: ExpressionHandle) -> &mut ExpressionNode {
        let index = *self.payload_indices.get(coordinate(handle));
        self.expressions
            .get_mut(Handle::from_parts(index, handle.generation()))
    }
}

// Lowering borrows calls through &ExpressionNode, including after a page
// snapshot. Each row pins its slab, and the writer owns only a weak cursor.
// Once published, a slot is immutable. Rewrites detach just the affected call.
type CallSlab = [OnceLock<TableCallExpression>; 32];
thread_local! {
    static CURSOR: std::cell::Cell<(Weak<CallSlab>,usize)> =
        const { std::cell::Cell::new((Weak::new(),0)) };
}
#[derive(Clone)]
pub struct CallRow {
    slab: Arc<CallSlab>,
    index: usize,
}

impl CallRow {
    pub fn new(call: TableCallExpression) -> Self {
        CURSOR.with(|cursor| {
            let (previous, position) = cursor.take();
            let (slab, index) = match previous.upgrade() {
                Some(slab) if position < slab.len() => (slab, position),
                Some(_) | None => (Arc::new(std::array::from_fn(|_| OnceLock::new())), 0),
            };
            slab[index].set(call).expect("call cursor only advances");
            cursor.set((Arc::downgrade(&slab), index + 1));
            Self { slab, index }
        })
    }

    pub fn update(&mut self, edit: impl FnOnce(&mut TableCallExpression)) {
        let mut value = (**self).clone();
        edit(&mut value);
        *self = Self::new(value);
    }
}

impl std::ops::Deref for CallRow {
    type Target = TableCallExpression;
    fn deref(&self) -> &Self::Target {
        self.slab[self.index].get().expect("published call")
    }
}
impl AsRef<TableCallExpression> for CallRow {
    fn as_ref(&self) -> &TableCallExpression {
        self
    }
}
impl std::fmt::Debug for CallRow {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (**self).fmt(formatter)
    }
}
impl crate::SyntaxEquivalent for CallRow {
    fn same_syntax(
        &self,
        other: &Self,
        left: &crate::SyntaxTextOwner,
        right: &crate::SyntaxTextOwner,
    ) -> bool {
        (**self).same_syntax(other, left, right)
    }
}
impl crate::SyntaxRelocate for CallRow {
    fn relocate(&mut self, relocation: &crate::PageRelocation) {
        self.update(|call| call.relocate(relocation));
    }
}
impl record_storage::Record for CallRow {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        (**self).write(output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        TableCallExpression::read(input).map(Self::new)
    }
}

#[test]
fn dispatch_and_span_layout() {
    use std::mem::size_of;
    assert_eq!(size_of::<ExpressionKind>(), 1);
    assert_eq!(size_of::<super::CompactSourceSpan>(), 8);
    eprintln!(
        "legacy={} node={} call={} call_slot={} group={}",
        size_of::<ExpressionNode<Arc<TableCallExpression>>>(),
        size_of::<ExpressionNode>(),
        size_of::<TableCallExpression>(),
        size_of::<OnceLock<TableCallExpression>>(),
        size_of::<super::SpanSources>()
    );
    let mut table = ExpressionTable::new();
    let checkpoint = table.append_checkpoint();
    for offset in 0..130 {
        let span = source_text::SourceSpan::new(
            source_text::SourceId(usize::MAX - offset % 3),
            source_text::Span::new(offset, offset + 1),
        );
        let handle = table.insert_spanned(ExpressionNode::Boolean(offset % 2 == 0), span);
        assert_eq!(table.source_span(handle), span);
    }
    assert_eq!(table.expressions.len(), 0);
    assert_eq!(table.span_sources.len(), 3);
    table.rewind_appended(checkpoint);
    assert_eq!(table.expression_count(), 0);
    let first = table.insert(ExpressionNode::Boolean(true));
    let checkpoint = table.append_checkpoint();
    let second = table.insert_spanned(
        ExpressionNode::Boolean(false),
        source_text::SourceSpan::new(source_text::SourceId(1), source_text::Span::new(1, 2)),
    );
    table.rewind_appended(checkpoint);
    assert_eq!(table.insert(ExpressionNode::Boolean(true)), second);
    assert_eq!(table.source_span(first), table.source_span(second));
}

#[test]
fn calls_share_slabs_and_rewrites_preserve_published_arguments() {
    let mut table = ExpressionTable::new();
    let argument = table.insert(ExpressionNode::Boolean(false));
    let arguments = table.insert_expression_handles([argument, argument]);
    let mut calls = Vec::new();
    for index in 0..65 {
        let row = CallRow::new(TableCallExpression {
            callee: ExpressionHandle::invalid(),
            receiver: ExpressionHandle::invalid(),
            target: crate::identifier::Identifier::generated("test"),
            target_is_static: true,
            is_runtime_invoke: false,
            lifetime_arguments: Default::default(),
            machine_arguments: Default::default(),
            arguments,
            evidence_arguments: Default::default(),
            operational_acknowledgement: Default::default(),
        });
        let call = table.insert_spanned(ExpressionNode::Call(row), Default::default());
        assert_eq!(
            table.dense_expression_index().slot_index(call),
            Some(index + 1)
        );
        calls.push(call);
    }
    assert_eq!(table.calls().count(), calls.len());
    let mut starts = 0;
    for handle in &calls {
        let ExpressionNode::Call(row) = table.expression(*handle) else {
            panic!("call changed kind")
        };
        starts += usize::from(row.index == 0);
        assert_eq!(
            table.expression_handles(row.arguments),
            &[argument, argument]
        );
    }
    assert_eq!(starts, 3);
    let snapshot = table.clone();
    table.set_call_runtime_invoke(calls[32]);
    assert!(!snapshot.call(calls[32]).is_runtime_invoke);
    assert!(table.call(calls[32]).is_runtime_invoke);
    assert!(!table.call(calls[31]).is_runtime_invoke);
}
