// Support module defining `PageRelocation` and `SyntaxRelocate` for rebasing standalone unit pages onto admitted coordinates.

use arena::{Handle, HandleSpan};
use source_text::{SourceId, SourceSpan};
use std::sync::Arc;

/// The private coordinates of a standalone unit page and the admitted
/// coordinates it moves to.
#[derive(Debug, Clone, Copy)]
pub struct PageRelocation {
    pub(crate) from_generation: u32, // Private generation originally assigned to the standalone page.
    pub(crate) generation: u32,      // Admitted nonzero generation in the receiving forest.
    pub(crate) from_source: SourceId, // Private `SourceId` used during standalone parsing.
    pub(crate) source: SourceId,     // Admitted `SourceId` in the receiving forest.
}

pub trait SyntaxRelocate {
    fn relocate(&mut self, relocation: &PageRelocation);
}

impl<T> SyntaxRelocate for Handle<T> {
    #[inline(always)]
    fn relocate(&mut self, relocation: &PageRelocation) {
        // Leave `Handle::invalid()` (generation 0) and handles pointing into
        // other generations untouched.
        if self.generation() == relocation.from_generation {
            *self = Handle::from_parts(self.arena_index(), relocation.generation);
        }
    }
}
impl<T> SyntaxRelocate for HandleSpan<T> {
    #[inline(always)]
    fn relocate(&mut self, relocation: &PageRelocation) {
        // Canonicalize zero-length spans so stale private generation bits are
        // not left behind on empty spans.
        if self.is_empty() {
            *self = Self::empty();
            return;
        }
        let mut start = self.start();
        start.relocate(relocation);
        *self = Self::from_parts(start, self.count());
    }
}
impl SyntaxRelocate for SourceId {
    #[inline(always)]
    fn relocate(&mut self, relocation: &PageRelocation) {
        if *self == relocation.from_source {
            *self = relocation.source;
        }
    }
}
impl SyntaxRelocate for SourceSpan {
    #[inline(always)]
    fn relocate(&mut self, relocation: &PageRelocation) {
        self.source_id.relocate(relocation);
    }
}
impl<T: SyntaxRelocate> SyntaxRelocate for Vec<T> {
    #[inline]
    fn relocate(&mut self, relocation: &PageRelocation) {
        self.as_mut_slice().relocate(relocation);
    }
}
impl<T: SyntaxRelocate> SyntaxRelocate for [T] {
    #[inline]
    fn relocate(&mut self, relocation: &PageRelocation) {
        self.iter_mut().for_each(|value| value.relocate(relocation));
    }
}
impl<T: SyntaxRelocate, const N: usize> SyntaxRelocate for [T; N] {
    #[inline]
    fn relocate(&mut self, relocation: &PageRelocation) {
        self.as_mut_slice().relocate(relocation);
    }
}
impl<T: SyntaxRelocate> SyntaxRelocate for Option<T> {
    #[inline]
    fn relocate(&mut self, relocation: &PageRelocation) {
        if let Some(value) = self {
            value.relocate(relocation);
        }
    }
}
impl<T: SyntaxRelocate + ?Sized> SyntaxRelocate for Box<T> {
    #[inline]
    fn relocate(&mut self, relocation: &PageRelocation) {
        (**self).relocate(relocation);
    }
}
impl<T: SyntaxRelocate + Clone> SyntaxRelocate for Arc<T> {
    #[inline]
    fn relocate(&mut self, relocation: &PageRelocation) {
        Arc::make_mut(self).relocate(relocation);
    }
}
impl<T: SyntaxRelocate + Clone> SyntaxRelocate for Arc<[T]> {
    #[inline]
    fn relocate(&mut self, relocation: &PageRelocation) {
        if self.is_empty() {
            return;
        }
        if let Some(slice) = Arc::get_mut(self) {
            slice.relocate(relocation);
        } else {
            let mut items: Vec<T> = self.iter().cloned().collect();
            items.relocate(relocation);
            *self = Arc::from(items);
        }
    }
}
impl<A: SyntaxRelocate, B: SyntaxRelocate> SyntaxRelocate for (A, B) {
    #[inline]
    fn relocate(&mut self, relocation: &PageRelocation) {
        self.0.relocate(relocation);
        self.1.relocate(relocation);
    }
}
macro_rules! coordinate_free {
        ($($kind:ty),* $(,)?) => { $(impl SyntaxRelocate for $kind {
            #[inline(always)]
            fn relocate(&mut self, _: &PageRelocation) {}
        })* };
    }
coordinate_free!(
    bool,
    usize,
    u8,
    u16,
    u32,
    u64,
    i64,
    str,
    String,
    Arc<str>,
    source_files::SlabStr,
    source_text::Span,
    source_text::SourceBytes,
    language_core::PatternComponent,
    language_core::PatternSelector,
    language_core::OperatorSpelling,
    numeric_literals::FloatFormat,
    numeric_literals::IntegerLiteral,
    language_core::LocalBindingRole,
    language_core::BindingRelevance,
    language_core::DataSupplyMode,
    language_core::CallOperationalAcknowledgement,
    language_core::OperationalModality,
    language_core::DomainPredicatePresence,
    language_core::ReferenceAccess,
    language_core::DomainClassification,
    numerics::arithmetic::ArithmeticDomain,
    language_core::inline_assembly::AsmTargetApplicability,
    language_core::atomic::AtomicExpressionResultCustody,
    language_core::atomic::AtomicOrderingPlan,
    language_core::CarryPolicy,
    language_core::CastForm,
    numeric_literals::EvaluatedConstant,
    language_core::Multiplicity,
    language_core::CallableContractAxes,
    semantic_vocabulary::CrashCause,
);

#[cfg(test)]
mod tests {
    use super::{HandleSpan, PageRelocation, SourceId, SyntaxRelocate};
    use crate::expression::ExpressionHandle;

    #[test]
    fn relocation_moves_only_the_admitted_page_and_clears_empty_spans() {
        let relocation = PageRelocation {
            from_generation: 7,
            generation: 42,
            from_source: SourceId(1),
            source: SourceId(9),
        };
        let start = ExpressionHandle::from_parts(5, 7);
        let mut local = HandleSpan::from_parts(start, 3);
        let mut empty = HandleSpan::from_parts(start, 0);
        let mut other_page = ExpressionHandle::from_parts(5, 8);
        let mut missing = ExpressionHandle::invalid();

        local.relocate(&relocation);
        empty.relocate(&relocation);
        other_page.relocate(&relocation);
        missing.relocate(&relocation);

        assert_eq!(local.start(), ExpressionHandle::from_parts(5, 42));
        assert_eq!(local.count(), 3);
        assert_eq!(empty, HandleSpan::empty());
        assert_eq!(other_page, ExpressionHandle::from_parts(5, 8));
        assert_eq!(missing, ExpressionHandle::invalid());
    }
}
