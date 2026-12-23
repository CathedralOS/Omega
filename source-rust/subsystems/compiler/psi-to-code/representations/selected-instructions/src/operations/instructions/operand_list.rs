// Inline-2 operand storage (`SelectedOperands`) for `SelectedInstruction`.
//
// Across real builds, 88.2% of selected instructions carry 0, 1, or 2 operands
// (`0`: 9.6%, `1`: 38.6%, `2`: 40.0%). Storing up to 2 `SelectedOperand` values
// inline eliminates ~87% of per-instruction operand heap allocations, frees, and
// pointer chases while keeping `Deref<Target = [SelectedOperand]>` + `DerefMut`
// source-compatible with read/in-place mutation sites.

use crate::SelectedOperand;
use std::fmt;
use std::ops::{Deref, DerefMut};

#[derive(Clone, Default)]
pub enum SelectedOperands {
    #[default]
    Empty,
    One(SelectedOperand),
    Two([SelectedOperand; 2]),
    Heap(Box<[SelectedOperand]>),
}

const _: () = assert!(std::mem::size_of::<SelectedOperands>() <= 48);

impl SelectedOperands {
    #[inline]
    pub const fn new() -> Self {
        Self::Empty
    }

    #[inline]
    pub fn with_capacity(_capacity: usize) -> Self {
        Self::Empty
    }

    #[inline]
    pub fn from_vec(mut operands: Vec<SelectedOperand>) -> Self {
        match operands.len() {
            0 => Self::Empty,
            1 => Self::One(operands.pop().expect("length 1")),
            2 => {
                let second = operands.pop().expect("length 2");
                let first = operands.pop().expect("length 2");
                Self::Two([first, second])
            }
            _ => Self::Heap(operands.into_boxed_slice()),
        }
    }

    #[inline]
    pub fn from_slice(operands: &[SelectedOperand]) -> Self {
        match operands {
            [] => Self::Empty,
            [only] => Self::One(*only),
            [first, second] => Self::Two([*first, *second]),
            many => Self::Heap(many.to_vec().into_boxed_slice()),
        }
    }

    #[inline]
    pub fn from_row_and_registers(
        constraints: &[register_model::RegisterOperandConstraint],
        registers: &[crate::VirtualRegisterId],
    ) -> Self {
        debug_assert_eq!(constraints.len(), registers.len());
        let build = |constraint: &register_model::RegisterOperandConstraint,
                     register: crate::VirtualRegisterId| SelectedOperand {
            operand: constraint.operand,
            virtual_register: register,
            access: constraint.access,
            class: constraint.class,
            fixed_view: constraint.fixed_view,
            tied_to: constraint.tied_to,
            early_clobber: constraint.early_clobber,
        };
        match (constraints, registers) {
            ([], []) => Self::Empty,
            ([c0], [r0]) => Self::One(build(c0, *r0)),
            ([c0, c1], [r0, r1]) => Self::Two([build(c0, *r0), build(c1, *r1)]),
            _ => {
                let boxed: Box<[SelectedOperand]> = constraints
                    .iter()
                    .zip(registers)
                    .map(|(constraint, register)| build(constraint, *register))
                    .collect();
                Self::Heap(boxed)
            }
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[SelectedOperand] {
        match self {
            Self::Empty => &[],
            Self::One(only) => std::slice::from_ref(only),
            Self::Two(pair) => pair.as_slice(),
            Self::Heap(boxed) => boxed.as_ref(),
        }
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [SelectedOperand] {
        match self {
            Self::Empty => &mut [],
            Self::One(only) => std::slice::from_mut(only),
            Self::Two(pair) => pair.as_mut_slice(),
            Self::Heap(boxed) => boxed.as_mut(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    #[inline]
    pub fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::One(_) => 1,
            Self::Two(_) => 2,
            Self::Heap(boxed) => boxed.len(),
        }
    }

    #[inline]
    pub fn to_vec(&self) -> Vec<SelectedOperand> {
        self.as_slice().to_vec()
    }

    #[inline]
    pub fn clear(&mut self) {
        *self = Self::Empty;
    }

    pub fn push(&mut self, operand: SelectedOperand) {
        match std::mem::replace(self, Self::Empty) {
            Self::Empty => *self = Self::One(operand),
            Self::One(first) => *self = Self::Two([first, operand]),
            Self::Two([first, second]) => {
                *self = Self::Heap(Box::new([first, second, operand]));
            }
            Self::Heap(boxed) => {
                let mut vec = boxed.into_vec();
                vec.push(operand);
                *self = Self::Heap(vec.into_boxed_slice());
            }
        }
    }

    pub fn pop(&mut self) -> Option<SelectedOperand> {
        match std::mem::replace(self, Self::Empty) {
            Self::Empty => None,
            Self::One(only) => Some(only),
            Self::Two([first, second]) => {
                *self = Self::One(first);
                Some(second)
            }
            Self::Heap(boxed) => {
                let mut vec = boxed.into_vec();
                let popped = vec.pop();
                *self = Self::from_vec(vec);
                popped
            }
        }
    }

    pub fn truncate(&mut self, new_len: usize) {
        if new_len >= self.len() {
            return;
        }
        match std::mem::replace(self, Self::Empty) {
            Self::Empty => {}
            Self::One(_) => {}
            Self::Two([first, _]) => {
                if new_len == 1 {
                    *self = Self::One(first);
                }
            }
            Self::Heap(boxed) => {
                let mut vec = boxed.into_vec();
                vec.truncate(new_len);
                *self = Self::from_vec(vec);
            }
        }
    }

    pub fn retain(&mut self, mut predicate: impl FnMut(&SelectedOperand) -> bool) {
        match std::mem::replace(self, Self::Empty) {
            Self::Empty => {}
            Self::One(only) => {
                if predicate(&only) {
                    *self = Self::One(only);
                }
            }
            Self::Two([first, second]) => {
                let keep_first = predicate(&first);
                let keep_second = predicate(&second);
                match (keep_first, keep_second) {
                    (false, false) => {}
                    (true, false) => *self = Self::One(first),
                    (false, true) => *self = Self::One(second),
                    (true, true) => *self = Self::Two([first, second]),
                }
            }
            Self::Heap(boxed) => {
                let mut vec = boxed.into_vec();
                vec.retain(|operand| predicate(operand));
                *self = Self::from_vec(vec);
            }
        }
    }

    pub fn extend(&mut self, extra: impl IntoIterator<Item = SelectedOperand>) {
        let mut iter = extra.into_iter().peekable();
        if iter.peek().is_none() {
            return;
        }
        let mut vec = std::mem::replace(self, Self::Empty).into_vec();
        vec.extend(iter);
        *self = Self::from_vec(vec);
    }

    pub fn extend_from_slice(&mut self, extra: &[SelectedOperand]) {
        if extra.is_empty() {
            return;
        }
        for operand in extra {
            self.push(*operand);
        }
    }

    pub fn insert(&mut self, index: usize, operand: SelectedOperand) {
        let mut vec = std::mem::replace(self, Self::Empty).into_vec();
        vec.insert(index, operand);
        *self = Self::from_vec(vec);
    }

    pub fn remove(&mut self, index: usize) -> SelectedOperand {
        let mut vec = std::mem::replace(self, Self::Empty).into_vec();
        let removed = vec.remove(index);
        *self = Self::from_vec(vec);
        removed
    }

    pub fn swap_remove(&mut self, index: usize) -> SelectedOperand {
        let mut vec = std::mem::replace(self, Self::Empty).into_vec();
        let removed = vec.swap_remove(index);
        *self = Self::from_vec(vec);
        removed
    }

    #[inline]
    pub fn into_vec(self) -> Vec<SelectedOperand> {
        match self {
            Self::Empty => Vec::new(),
            Self::One(only) => vec![only],
            Self::Two([first, second]) => vec![first, second],
            Self::Heap(boxed) => boxed.into_vec(),
        }
    }
}

impl Deref for SelectedOperands {
    type Target = [SelectedOperand];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl DerefMut for SelectedOperands {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.as_mut_slice()
    }
}

impl AsRef<[SelectedOperand]> for SelectedOperands {
    #[inline]
    fn as_ref(&self) -> &[SelectedOperand] {
        self.as_slice()
    }
}

impl AsMut<[SelectedOperand]> for SelectedOperands {
    #[inline]
    fn as_mut(&mut self) -> &mut [SelectedOperand] {
        self.as_mut_slice()
    }
}

impl PartialEq for SelectedOperands {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for SelectedOperands {}

impl PartialEq<Vec<SelectedOperand>> for SelectedOperands {
    #[inline]
    fn eq(&self, other: &Vec<SelectedOperand>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl PartialEq<[SelectedOperand]> for SelectedOperands {
    #[inline]
    fn eq(&self, other: &[SelectedOperand]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[SelectedOperand]> for SelectedOperands {
    #[inline]
    fn eq(&self, other: &&[SelectedOperand]) -> bool {
        self.as_slice() == *other
    }
}

impl fmt::Debug for SelectedOperands {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_slice().fmt(formatter)
    }
}

impl From<Vec<SelectedOperand>> for SelectedOperands {
    #[inline]
    fn from(operands: Vec<SelectedOperand>) -> Self {
        Self::from_vec(operands)
    }
}

impl From<&[SelectedOperand]> for SelectedOperands {
    #[inline]
    fn from(operands: &[SelectedOperand]) -> Self {
        Self::from_slice(operands)
    }
}

impl<const COUNT: usize> From<[SelectedOperand; COUNT]> for SelectedOperands {
    #[inline]
    fn from(operands: [SelectedOperand; COUNT]) -> Self {
        Self::from_slice(&operands)
    }
}

impl FromIterator<SelectedOperand> for SelectedOperands {
    fn from_iter<I: IntoIterator<Item = SelectedOperand>>(iter: I) -> Self {
        let mut iter = iter.into_iter();
        let Some(first) = iter.next() else {
            return Self::Empty;
        };
        let Some(second) = iter.next() else {
            return Self::One(first);
        };
        let Some(third) = iter.next() else {
            return Self::Two([first, second]);
        };
        let (lower, _) = iter.size_hint();
        let mut vec = Vec::with_capacity(3 + lower);
        vec.push(first);
        vec.push(second);
        vec.push(third);
        vec.extend(iter);
        Self::Heap(vec.into_boxed_slice())
    }
}

impl IntoIterator for SelectedOperands {
    type Item = SelectedOperand;
    type IntoIter = std::vec::IntoIter<SelectedOperand>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.into_vec().into_iter()
    }
}

impl<'a> IntoIterator for &'a SelectedOperands {
    type Item = &'a SelectedOperand;
    type IntoIter = std::slice::Iter<'a, SelectedOperand>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl<'a> IntoIterator for &'a mut SelectedOperands {
    type Item = &'a mut SelectedOperand;
    type IntoIter = std::slice::IterMut<'a, SelectedOperand>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_mut_slice().iter_mut()
    }
}

impl PartialEq<SelectedOperands> for Vec<SelectedOperand> {
    #[inline]
    fn eq(&self, other: &SelectedOperands) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl PartialEq<SelectedOperands> for &[SelectedOperand] {
    #[inline]
    fn eq(&self, other: &SelectedOperands) -> bool {
        *self == other.as_slice()
    }
}

impl PartialEq<SelectedOperands> for [SelectedOperand] {
    #[inline]
    fn eq(&self, other: &SelectedOperands) -> bool {
        self == other.as_slice()
    }
}
