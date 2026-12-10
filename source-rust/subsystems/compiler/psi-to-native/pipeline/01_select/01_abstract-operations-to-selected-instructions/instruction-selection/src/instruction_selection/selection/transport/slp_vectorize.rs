//! Store-rooted superword packs. Match a lane against the first lane all the
//! way to its loads before accepting a commutative operand orientation.
use selected_instructions::{SelectedInstructionKind as Kind, VirtualRegisterId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op {
    Add,
    Sub,
    Mul,
    Xor,
    FloatAdd,
    FloatSub,
    FloatMul,
}

impl Op {
    fn commutative(self) -> bool {
        // Preserve IEEE operand order, including NaN selection.
        matches!(self, Self::Add | Self::Mul | Self::Xor)
    }
}

#[derive(Clone, Debug)]
enum Tree {
    Load { base: VirtualRegisterId, offset: u32 },
    Binary { op: Op, left: Box<Tree>, right: Box<Tree> },
}

impl Tree {
    fn matches_lane(&self, other: &Self, displacement: u32) -> bool {
        match (self, other) {
            (Self::Load { base, offset }, Self::Load { base: b, offset: o }) =>
                base == b && offset.checked_add(displacement) == Some(*o),
            (Self::Binary { op, left, right }, Self::Binary { op: other_op, left: a, right: b }) =>
                op == other_op && ((left.matches_lane(a, displacement) && right.matches_lane(b, displacement))
                    || (op.commutative() && left.matches_lane(b, displacement) && right.matches_lane(a, displacement))),
            _ => false,
        }
    }
}
