//! A domain predicate can contain scalar, integer and content terms.
//! The artifact writer and native program identities use these same term encodings.

// Mechanism:
// Recursive term families (`scalar`, `integer`, `proposition`) all serialize
// through `table`, which lays out each tree as a flat postorder entry array
// with `u32` child handles so deeply nested predicates never recurse on the
// host stack. Non-recursive leaf families (`scalar_types`, `content`,
// `float_meaning`) write directly into `crate::wire::Writer`, and `order`
// verifies canonical operand and clause ordering using `Writer::checking_identity`
// keys so symbolic integer widths remain comparable during checking.

// Scope boundary:
// This module owns only term/proposition wire layouts and local well-formedness
// (canonical postorder handles, valid tags, strict operand ordering, and
// publication-vs-checking gates). Proof validity and semantic equivalence are
// checked elsewhere.

pub mod content;
pub mod content_projections;
pub mod float_meaning;
pub mod integer;
pub(crate) mod integer_types;
pub mod order;
pub mod proposition;
pub mod quotients;
pub mod scalar;
pub mod scalar_types;
pub mod table;

use semantic_vocabulary::{IntegerMathTerm, Proposition, ScalarTerm};
use table::TermTableScratch;

pub(crate) struct TermDecodeScratch {
    pub(crate) proposition: TermTableScratch<Proposition>,
    pub(crate) scalar: TermTableScratch<ScalarTerm>,
    pub(crate) integer: TermTableScratch<IntegerMathTerm>,
}

impl TermDecodeScratch {
    fn new() -> Self {
        Self {
            proposition: TermTableScratch::new(),
            scalar: TermTableScratch::new(),
            integer: TermTableScratch::new(),
        }
    }
}

thread_local! {
    static TERM_DECODE_SCRATCH: std::cell::RefCell<TermDecodeScratch> =
        std::cell::RefCell::new(TermDecodeScratch::new());
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = TERM_DECODE_SCRATCH.try_with(|cell| {
        if let Ok(mut scratch) = cell.try_borrow_mut() {
            *scratch = TermDecodeScratch::new();
        }
    });
}

#[inline]
pub(crate) fn with_term_decode_scratch<ResultValue>(
    run: impl FnOnce(&mut TermDecodeScratch) -> ResultValue,
) -> ResultValue {
    TERM_DECODE_SCRATCH.with(|cell| {
        if let Ok(mut guard) = cell.try_borrow_mut() {
            run(&mut guard)
        } else {
            let mut fallback = TermDecodeScratch::new();
            run(&mut fallback)
        }
    })
}
