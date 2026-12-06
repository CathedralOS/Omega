//! Order and comparison search over integer, mathematical, and premise-order relations.

pub(super) mod comparison;
pub(super) mod order;
#[path = "premise_order/premise_order.rs"]
pub(super) mod premise_order;

pub(crate) use premise_order::{CounterexampleSubject, OrderCounterexample};
