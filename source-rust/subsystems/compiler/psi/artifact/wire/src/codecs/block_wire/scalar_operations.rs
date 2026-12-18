// Wire tag tables for trapping integer operations and float result policies inside block operations.

use super::super::super::wire_fields::{Id, wire_enum};
use terminal_psi::{FloatResultPolicy, TrappingIntegerOperation};

// @Volatile: discriminants are part of the published Psi wire format and must stay in sync with
// `encoding.md` and `spec_tag_tables`.
wire_enum! {
    TrappingInteger: TrappingIntegerOperation, "TrappingIntegerOperation" {
        1 => Add { left: Id, right: Id },
        2 => Subtract { left: Id, right: Id },
        3 => Multiply { left: Id, right: Id },
        4 => Divide { left: Id, right: Id },
        5 => Remainder { left: Id, right: Id },
        6 => ShiftLeft { value: Id, count: Id },
        7 => ShiftRight { value: Id, count: Id },
        8 => Convert { operand: Id },
    }
    FloatPolicy: FloatResultPolicy, "FloatResultPolicy" {
        1 => Trapping { raw_result: Id },
        4 => Saturating { raw_result: Id, eligible: Id },
    }
}
