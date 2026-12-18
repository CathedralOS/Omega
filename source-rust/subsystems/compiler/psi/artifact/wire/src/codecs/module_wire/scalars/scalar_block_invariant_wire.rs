// Wire record codecs for `ScalarBlockInvariant` and its `ScalarBlockInvariantArrival` edges.

use super::super::super::super::wire_fields::{Id, List, Proposition, wire_record};
use terminal_psi::{ScalarBlockInvariant, ScalarBlockInvariantArrival};

wire_record! {
    Invariant: ScalarBlockInvariant {
        machine: Id,
        header: Id,
        predicate: Proposition,
        arrivals: List<Arrival>,
    }
    Arrival: ScalarBlockInvariantArrival { edge: Id, obligation: Id }
}
