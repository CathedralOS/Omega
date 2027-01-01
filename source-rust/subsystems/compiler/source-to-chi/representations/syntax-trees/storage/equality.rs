// Support module implementing context-aware `SyntaxEquivalent` and `PartialEq` for `SyntaxTrees`.

use crate::{SyntaxTextOwner, SyntaxTrees};
use arena::{Arena, Handle, HandleSpan, PagedArenaSet};
use std::sync::Arc;

pub trait SyntaxEquivalent {
    fn same_syntax(
        &self,
        other: &Self,
        left_text: &SyntaxTextOwner,
        right_text: &SyntaxTextOwner,
    ) -> bool;
}

// Compare resolved identifier spelling rather than `RetainedSource` handles so
// independently parsed or synthesized trees with identical text compare equal.
impl SyntaxEquivalent for crate::identifier::Identifier {
    fn same_syntax(
        &self,
        other: &Self,
        left_text: &SyntaxTextOwner,
        right_text: &SyntaxTextOwner,
    ) -> bool {
        self.as_str(left_text) == other.as_str(right_text)
    }
}
impl PartialEq for SyntaxTrees {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            source_id,
            roots,
            tables,
        } = self;
        let crate::SyntaxTreeTables {
            text,
            items,
            expressions,
            statements,
            type_references,
        } = tables;
        *source_id == other.source_id
            && *roots == other.roots
            && items.same_syntax(&other.tables.items, text, &other.text)
            && expressions.same_syntax(&other.tables.expressions, text, &other.text)
            && statements.same_syntax(&other.tables.statements, text, &other.text)
            && type_references.same_syntax(&other.tables.type_references, text, &other.text)
    }
}
impl Eq for SyntaxTrees {}

impl<T> SyntaxEquivalent for Handle<T> {
    fn same_syntax(&self, other: &Self, _: &SyntaxTextOwner, _: &SyntaxTextOwner) -> bool {
        self == other
    }
}
impl<T> SyntaxEquivalent for HandleSpan<T> {
    fn same_syntax(&self, other: &Self, _: &SyntaxTextOwner, _: &SyntaxTextOwner) -> bool {
        self == other
    }
}
impl<T: SyntaxEquivalent> SyntaxEquivalent for Vec<T> {
    fn same_syntax(&self, other: &Self, left: &SyntaxTextOwner, right: &SyntaxTextOwner) -> bool {
        self.len() == other.len()
            && self
                .iter()
                .zip(other)
                .all(|(left_value, right_value)| left_value.same_syntax(right_value, left, right))
    }
}
impl<T: SyntaxEquivalent> SyntaxEquivalent for Option<T> {
    fn same_syntax(&self, other: &Self, left: &SyntaxTextOwner, right: &SyntaxTextOwner) -> bool {
        match (self, other) {
            (Some(left_value), Some(right_value)) => {
                left_value.same_syntax(right_value, left, right)
            }
            (None, None) => true,
            _ => false,
        }
    }
}
impl<T: SyntaxEquivalent + ?Sized> SyntaxEquivalent for Box<T> {
    fn same_syntax(&self, other: &Self, left: &SyntaxTextOwner, right: &SyntaxTextOwner) -> bool {
        (**self).same_syntax(&**other, left, right)
    }
}
impl<T: SyntaxEquivalent + ?Sized> SyntaxEquivalent for Arc<T> {
    fn same_syntax(&self, other: &Self, left: &SyntaxTextOwner, right: &SyntaxTextOwner) -> bool {
        // Pointer equality is only sound when both sides interpret any nested
        // `RetainedSource` handles against the exact same `SyntaxTextOwner`.
        (std::ptr::eq(left, right) && Arc::ptr_eq(self, other))
            || (**self).same_syntax(&**other, left, right)
    }
}
impl<A: SyntaxEquivalent, B: SyntaxEquivalent> SyntaxEquivalent for (A, B) {
    fn same_syntax(&self, other: &Self, left: &SyntaxTextOwner, right: &SyntaxTextOwner) -> bool {
        self.0.same_syntax(&other.0, left, right) && self.1.same_syntax(&other.1, left, right)
    }
}
macro_rules! arena_equality {
    ($($arena:ident),*) => { $(impl<T: Default + SyntaxEquivalent> SyntaxEquivalent for $arena<T> {
        fn same_syntax(&self, other: &Self, left: &SyntaxTextOwner, right: &SyntaxTextOwner) -> bool {
            self.equal_by(other, |left_value,right_value| left_value.same_syntax(right_value,left,right))
        }
    })* };
}
arena_equality!(Arena, PagedArenaSet);
macro_rules! plain {
    ($($kind:ty),* $(,)?) => { $(impl SyntaxEquivalent for $kind {
        fn same_syntax(&self, other: &Self, _: &SyntaxTextOwner, _: &SyntaxTextOwner) -> bool { self == other }
    })* };
}
plain!(
    bool,
    language_core::inline_assembly::AsmTargetApplicability,
    language_core::PatternComponent,
    language_core::PatternSelector,
    usize,
    u8,
    u16,
    u32,
    u64,
    i64,
    String,
    source_text::SourceSpan,
    source_text::Span,
    source_text::SourceId,
    source_text::SourceBytes
);

impl<T: SyntaxEquivalent> SyntaxEquivalent for [T] {
    fn same_syntax(&self, other: &Self, left: &SyntaxTextOwner, right: &SyntaxTextOwner) -> bool {
        self.len() == other.len()
            && self
                .iter()
                .zip(other)
                .all(|(left_value, right_value)| left_value.same_syntax(right_value, left, right))
    }
}
plain!(
    language_core::OperatorSpelling,
    numeric_literals::FloatFormat,
    numeric_literals::IntegerLiteral
);
plain!(
    language_core::LocalBindingRole,
    language_core::BindingRelevance,
    language_core::DataSupplyMode,
    language_core::CallOperationalAcknowledgement,
    language_core::OperationalModality,
    language_core::DomainPredicatePresence,
    language_core::ReferenceAccess,
    language_core::DomainClassification,
    language_core::Multiplicity,
    language_core::CallableContractAxes,
    numerics::arithmetic::ArithmeticDomain
);
