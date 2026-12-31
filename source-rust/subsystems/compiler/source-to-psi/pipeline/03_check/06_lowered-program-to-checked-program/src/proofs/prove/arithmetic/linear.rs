// Integer Gaussian-elimination linear solver and order-chain proof builder over mathematical and scalar equations.
//
// The floor leaves out general linear combinations
// (`wiki/drafts/designs/required_automatic_discharge.md`, "Left out"), and a
// checker may prove more than the floor. These proofs use only existing proof
// evidence rules, so the kernel re-checks every step. Each equation `a == b`
// used with coefficient `+1` rewrites the current endpoint `T` of an order
// chain to `b + (T - a)`: the closed-relation primitive orders `T` and
// `a + (T - a)`, whose ring normal forms agree, and
// `IntegerMathOrderTranslation` carries `a <= b` to `a + t <= b + t`.
// Antisymmetry joins the two directions of the goal.

use super::super::*;
use semantic_vocabulary::IntegerMathLiteral;

/// Each chain may cite this many equations, each scaled and translated once.
const MAX_CHAIN_EQUATIONS: usize = 32;
const MAX_EQUATIONS: usize = 1024;

#[derive(Clone, Copy)]
enum Substitution {
    All,
    Linear,
    LiftedOrder,
}

impl Substitution {
    fn admits(self, definition: &ScalarTerm) -> bool {
        match self {
            Self::All => true,
            Self::Linear => Form::is_linear_scalar(definition),
            // Order premises are lifted before substitution. A saved integer
            // read is then one opaque Embed atom, with its exact projected
            // path (including the normalized selector) in the atom key.
            Self::LiftedOrder => {
                matches!(definition, ScalarTerm::StructuralRead { .. })
                    || Form::is_linear_scalar(definition)
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct AtomId(u32);

const EMPTY_ATOM_SLOT: u32 = u32::MAX;

/// Interner mapping mathematical integer atoms to dense `Copy` handles so
/// `Form` arithmetic and Gaussian elimination never clone `IntegerMathTerm`s.
#[derive(Default)]
struct AtomInterner {
    atoms: Vec<IntegerMathTerm>, // Dense table indexed by `AtomId.0`.
    slots: Vec<u32>, // Power-of-two open-addressing table; `EMPTY_ATOM_SLOT` marks empty.
}

impl AtomInterner {
    fn hash_term(term: &IntegerMathTerm) -> usize {
        CandidateHash::default().hash_one(term) as usize
    }

    fn grow(&mut self) {
        let new_len = (self.slots.len() * 2).max(16);
        self.slots.clear();
        self.slots.resize(new_len, EMPTY_ATOM_SLOT);
        let mask = new_len - 1;
        for (index, atom) in self.atoms.iter().enumerate() {
            let mut slot = Self::hash_term(atom) & mask;
            while self.slots[slot] != EMPTY_ATOM_SLOT {
                slot = (slot + 1) & mask;
            }
            self.slots[slot] = index as u32;
        }
    }

    fn insert_slot(&mut self, id: AtomId) {
        debug_assert_ne!(id.0, EMPTY_ATOM_SLOT);
        // Keep load factor <= 70% using integer multiplication instead of float division.
        if self.slots.is_empty() || self.atoms.len() * 10 >= self.slots.len() * 7 {
            self.grow();
            return;
        }
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_term(&self.atoms[id.0 as usize]) & mask;
        while self.slots[slot] != EMPTY_ATOM_SLOT {
            slot = (slot + 1) & mask;
        }
        self.slots[slot] = id.0;
    }

    fn intern(&mut self, term: &IntegerMathTerm) -> AtomId {
        if let Some(id) = self.lookup(term) {
            return id;
        }
        assert!(
            self.atoms.len() < EMPTY_ATOM_SLOT as usize,
            "linear atom interner exceeded u32 capacity"
        );
        let id = AtomId(self.atoms.len() as u32);
        self.atoms.push(term.clone());
        self.insert_slot(id);
        id
    }

    fn intern_owned(&mut self, term: IntegerMathTerm) -> AtomId {
        if let Some(id) = self.lookup(&term) {
            return id;
        }
        assert!(
            self.atoms.len() < EMPTY_ATOM_SLOT as usize,
            "linear atom interner exceeded u32 capacity"
        );
        let id = AtomId(self.atoms.len() as u32);
        self.atoms.push(term);
        self.insert_slot(id);
        id
    }

    fn lookup(&self, term: &IntegerMathTerm) -> Option<AtomId> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_term(term) & mask;
        loop {
            let raw = self.slots[slot];
            if raw == EMPTY_ATOM_SLOT {
                return None;
            }
            if &self.atoms[raw as usize] == term {
                return Some(AtomId(raw));
            }
            slot = (slot + 1) & mask;
        }
    }

    fn term(&self, id: AtomId) -> &IntegerMathTerm {
        &self.atoms[id.0 as usize]
    }
}

/// Overlay interner over a cached `AtomInterner` so per-goal queries never
/// clone the cached interner's tables.
struct OverlayInterner<'a> {
    base: &'a AtomInterner,
    extra: Vec<IntegerMathTerm>,
}

impl<'a> OverlayInterner<'a> {
    fn new(base: &'a AtomInterner) -> Self {
        Self {
            base,
            extra: Vec::new(),
        }
    }

    fn intern(&mut self, term: &IntegerMathTerm) -> AtomId {
        if let Some(id) = self.base.lookup(term) {
            return id;
        }
        if let Some(extra_index) = self.extra.iter().position(|existing| existing == term) {
            return AtomId((self.base.atoms.len() + extra_index) as u32);
        }
        let id = AtomId((self.base.atoms.len() + self.extra.len()) as u32);
        self.extra.push(term.clone());
        id
    }

    fn intern_owned(&mut self, term: IntegerMathTerm) -> AtomId {
        if let Some(id) = self.base.lookup(&term) {
            return id;
        }
        if let Some(extra_index) = self.extra.iter().position(|existing| existing == &term) {
            return AtomId((self.base.atoms.len() + extra_index) as u32);
        }
        let id = AtomId((self.base.atoms.len() + self.extra.len()) as u32);
        self.extra.push(term);
        id
    }
}

trait AtomTable {
    fn intern(&mut self, term: &IntegerMathTerm) -> AtomId;
    fn intern_owned(&mut self, term: IntegerMathTerm) -> AtomId;
}

impl AtomTable for AtomInterner {
    fn intern(&mut self, term: &IntegerMathTerm) -> AtomId {
        AtomInterner::intern(self, term)
    }

    fn intern_owned(&mut self, term: IntegerMathTerm) -> AtomId {
        AtomInterner::intern_owned(self, term)
    }
}

impl AtomTable for OverlayInterner<'_> {
    fn intern(&mut self, term: &IntegerMathTerm) -> AtomId {
        OverlayInterner::intern(self, term)
    }

    fn intern_owned(&mut self, term: IntegerMathTerm) -> AtomId {
        OverlayInterner::intern_owned(self, term)
    }
}

/// A linear form over interned mathematical integer atoms: the sum of each
/// atom times its coefficient, plus a constant. `atoms` stays sorted by
/// `AtomId` with strictly nonzero coefficients.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Form {
    atoms: Vec<(AtomId, i128)>, // Sorted by `AtomId`; every stored coefficient is nonzero.
    constant: i128,
}

impl Form {
    fn of<T: AtomTable>(interner: &mut T, term: &IntegerMathTerm) -> Option<Self> {
        let mut form = Self::default();
        form.add_term(interner, term, 1)?;
        Some(form)
    }

    fn add_term<T: AtomTable>(
        &mut self,
        interner: &mut T,
        term: &IntegerMathTerm,
        factor: i128,
    ) -> Option<()> {
        match term {
            IntegerMathTerm::IntegerLiteral(literal) => {
                self.constant = self
                    .constant
                    .checked_add(literal_value(*literal)?.checked_mul(factor)?)?;
            }
            IntegerMathTerm::Add(left, right) => {
                self.add_term(interner, left, factor)?;
                self.add_term(interner, right, factor)?;
            }
            IntegerMathTerm::Subtract(left, right) => {
                self.add_term(interner, left, factor)?;
                self.add_term(interner, right, factor.checked_neg()?)?;
            }
            IntegerMathTerm::Multiply(left, right) => {
                let (left, right) = (Self::of(interner, left)?, Self::of(interner, right)?);
                if left.atoms.is_empty() {
                    self.add_scaled_in_place(&right, left.constant.checked_mul(factor)?)?;
                } else if right.atoms.is_empty() {
                    self.add_scaled_in_place(&left, right.constant.checked_mul(factor)?)?;
                } else {
                    let id = interner.intern(term);
                    self.add_atom(id, factor)?;
                }
            }
            IntegerMathTerm::Embed(scalar) => {
                if let Some(sub) = Self::of_scalar(interner, scalar) {
                    self.add_scaled_in_place(&sub, factor)?;
                } else {
                    let id = interner.intern(term);
                    self.add_atom(id, factor)?;
                }
            }
            IntegerMathTerm::MathValue { .. }
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => {
                let id = interner.intern(term);
                self.add_atom(id, factor)?;
            }
        }
        Some(())
    }

    fn of_scalar<T: AtomTable>(interner: &mut T, scalar: &ScalarTerm) -> Option<Self> {
        let exact_ring = |integer: &IntegerType| integer.is_computational();
        match scalar {
            ScalarTerm::IntegerWiden {
                source_type,
                target_type,
                operand,
            } if exact_ring(source_type)
                && exact_ring(target_type)
                && source_type != target_type
                && source_type.can_widen_to(*target_type) =>
            {
                Self::of_scalar(interner, operand)
            }
            // An exact cast keeps the integer between a count and an address
            // too, as the kernel's lift reads it.
            ScalarTerm::IntegerExactCast {
                source_type,
                target_type,
                operand,
            } if (exact_ring(source_type) || source_type.is_address())
                && (exact_ring(target_type) || target_type.is_address())
                && source_type != target_type
                && source_type.can_exact_cast_to(*target_type) =>
            {
                Self::of_scalar(interner, operand)
            }
            ScalarTerm::ExactIntegerAdd {
                scalar_type,
                left,
                right,
            } if exact_ring(scalar_type) => {
                let mut form = Self::of_scalar(interner, left)?;
                let right_operand = Self::of_scalar(interner, right)?;
                form.add_scaled_in_place(&right_operand, 1)?;
                Some(form)
            }
            ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            } if exact_ring(scalar_type) => {
                let mut form = Self::of_scalar(interner, left)?;
                let right_operand = Self::of_scalar(interner, right)?;
                form.add_scaled_in_place(&right_operand, -1)?;
                Some(form)
            }
            ScalarTerm::ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            } if exact_ring(scalar_type) => {
                let (mut left, mut right) = (
                    Self::of_scalar(interner, left)?,
                    Self::of_scalar(interner, right)?,
                );
                if left.atoms.is_empty() {
                    right.scale_in_place(left.constant)?;
                    Some(right)
                } else if right.atoms.is_empty() {
                    left.scale_in_place(right.constant)?;
                    Some(left)
                } else {
                    None
                }
            }
            ScalarTerm::Integer { value, .. } => {
                let constant = match *value {
                    semantic_vocabulary::IntegerValue::Signed(signed) => signed,
                    semantic_vocabulary::IntegerValue::Unsigned(unsigned) => {
                        i128::try_from(unsigned).ok()?
                    }
                };
                Some(Self {
                    atoms: Vec::new(),
                    constant,
                })
            }
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(source_type),
            } if exact_ring(source_type) || source_type.is_address() => {
                let atom = interner.intern_owned(IntegerMathTerm::MathValue {
                    source_type: *source_type,
                    value: *id,
                });
                Some(Self::atom_id(atom))
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => None,
        }
    }

    fn of_existing_scalar(interner: &AtomInterner, scalar: &ScalarTerm) -> Option<Self> {
        let exact_ring = |integer: &IntegerType| integer.is_computational();
        match scalar {
            ScalarTerm::IntegerWiden {
                source_type,
                target_type,
                operand,
            } if exact_ring(source_type)
                && exact_ring(target_type)
                && source_type != target_type
                && source_type.can_widen_to(*target_type) =>
            {
                Self::of_existing_scalar(interner, operand)
            }
            ScalarTerm::IntegerExactCast {
                source_type,
                target_type,
                operand,
            } if (exact_ring(source_type) || source_type.is_address())
                && (exact_ring(target_type) || target_type.is_address())
                && source_type != target_type
                && source_type.can_exact_cast_to(*target_type) =>
            {
                Self::of_existing_scalar(interner, operand)
            }
            ScalarTerm::ExactIntegerAdd {
                scalar_type,
                left,
                right,
            } if exact_ring(scalar_type) => {
                let mut form = Self::of_existing_scalar(interner, left)?;
                let right_operand = Self::of_existing_scalar(interner, right)?;
                form.add_scaled_in_place(&right_operand, 1)?;
                Some(form)
            }
            ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            } if exact_ring(scalar_type) => {
                let mut form = Self::of_existing_scalar(interner, left)?;
                let right_operand = Self::of_existing_scalar(interner, right)?;
                form.add_scaled_in_place(&right_operand, -1)?;
                Some(form)
            }
            ScalarTerm::ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            } if exact_ring(scalar_type) => {
                let (mut left, mut right) = (
                    Self::of_existing_scalar(interner, left)?,
                    Self::of_existing_scalar(interner, right)?,
                );
                if left.atoms.is_empty() {
                    right.scale_in_place(left.constant)?;
                    Some(right)
                } else if right.atoms.is_empty() {
                    left.scale_in_place(right.constant)?;
                    Some(left)
                } else {
                    None
                }
            }
            ScalarTerm::Integer { value, .. } => {
                let constant = match *value {
                    semantic_vocabulary::IntegerValue::Signed(signed) => signed,
                    semantic_vocabulary::IntegerValue::Unsigned(unsigned) => {
                        i128::try_from(unsigned).ok()?
                    }
                };
                Some(Self {
                    atoms: Vec::new(),
                    constant,
                })
            }
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(source_type),
            } if exact_ring(source_type) || source_type.is_address() => {
                let atom = interner.lookup(&IntegerMathTerm::MathValue {
                    source_type: *source_type,
                    value: *id,
                })?;
                Some(Self::atom_id(atom))
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => None,
        }
    }

    fn is_linear_scalar(scalar: &ScalarTerm) -> bool {
        let exact_ring = |integer: &IntegerType| integer.is_computational();
        match scalar {
            ScalarTerm::IntegerWiden {
                source_type,
                target_type,
                operand,
            } if exact_ring(source_type)
                && exact_ring(target_type)
                && source_type != target_type
                && source_type.can_widen_to(*target_type) =>
            {
                Self::is_linear_scalar(operand)
            }
            ScalarTerm::IntegerExactCast {
                source_type,
                target_type,
                operand,
            } if (exact_ring(source_type) || source_type.is_address())
                && (exact_ring(target_type) || target_type.is_address())
                && source_type != target_type
                && source_type.can_exact_cast_to(*target_type) =>
            {
                Self::is_linear_scalar(operand)
            }
            ScalarTerm::ExactIntegerAdd {
                scalar_type,
                left,
                right,
            }
            | ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            } if exact_ring(scalar_type) => {
                Self::is_linear_scalar(left) && Self::is_linear_scalar(right)
            }
            ScalarTerm::ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            } if exact_ring(scalar_type) => {
                let mut interner = AtomInterner::default();
                Self::of_scalar(&mut interner, scalar).is_some()
            }
            ScalarTerm::Integer { value, .. } => match *value {
                semantic_vocabulary::IntegerValue::Signed(_) => true,
                semantic_vocabulary::IntegerValue::Unsigned(unsigned) => {
                    i128::try_from(unsigned).is_ok()
                }
            },
            ScalarTerm::Value {
                scalar_type: ScalarType::Integer(source_type),
                ..
            } => exact_ring(source_type) || source_type.is_address(),
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => false,
        }
    }

    fn atom_id(id: AtomId) -> Self {
        Self {
            atoms: vec![(id, 1)],
            constant: 0,
        }
    }

    fn get(&self, id: AtomId) -> Option<i128> {
        self.atoms
            .binary_search_by_key(&id, |&(atom_id, _)| atom_id)
            .ok()
            .map(|index| self.atoms[index].1)
    }

    fn add_atom(&mut self, id: AtomId, coefficient: i128) -> Option<()> {
        if coefficient == 0 {
            return Some(());
        }
        match self
            .atoms
            .binary_search_by_key(&id, |&(atom_id, _)| atom_id)
        {
            Ok(index) => {
                let next = self.atoms[index].1.checked_add(coefficient)?;
                if next == 0 {
                    self.atoms.remove(index);
                } else {
                    self.atoms[index].1 = next;
                }
            }
            Err(insert_index) => self.atoms.insert(insert_index, (id, coefficient)),
        }
        Some(())
    }

    fn scale_in_place(&mut self, factor: i128) -> Option<()> {
        if factor == 1 {
            return Some(());
        }
        if factor == 0 {
            self.atoms.clear();
            self.constant = 0;
            return Some(());
        }
        self.constant = self.constant.checked_mul(factor)?;
        for (_, coefficient) in &mut self.atoms {
            *coefficient = coefficient.checked_mul(factor)?;
        }
        Some(())
    }

    /// `self += factor * other`.
    fn add_scaled_in_place(&mut self, other: &Self, factor: i128) -> Option<()> {
        if factor == 0 {
            return Some(());
        }
        self.constant = self
            .constant
            .checked_add(other.constant.checked_mul(factor)?)?;
        if other.atoms.is_empty() {
            return Some(());
        }
        if other.atoms.len() == 1 {
            let (id, coefficient) = other.atoms[0];
            return self.add_atom(id, coefficient.checked_mul(factor)?);
        }
        let mut merged = Vec::with_capacity(self.atoms.len() + other.atoms.len());
        let (mut left_index, mut right_index) = (0, 0);
        while left_index < self.atoms.len() && right_index < other.atoms.len() {
            let (a_id, a_c) = self.atoms[left_index];
            let (b_id, b_c) = other.atoms[right_index];
            match a_id.cmp(&b_id) {
                Ordering::Less => {
                    merged.push((a_id, a_c));
                    left_index += 1;
                }
                Ordering::Greater => {
                    let scaled = b_c.checked_mul(factor)?;
                    if scaled != 0 {
                        merged.push((b_id, scaled));
                    }
                    right_index += 1;
                }
                Ordering::Equal => {
                    let combined = a_c.checked_add(b_c.checked_mul(factor)?)?;
                    if combined != 0 {
                        merged.push((a_id, combined));
                    }
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        merged.extend_from_slice(&self.atoms[left_index..]);
        for &(b_id, b_c) in &other.atoms[right_index..] {
            let scaled = b_c.checked_mul(factor)?;
            if scaled != 0 {
                merged.push((b_id, scaled));
            }
        }
        self.atoms = merged;
        Some(())
    }

    fn is_zero(&self) -> bool {
        self.atoms.is_empty() && self.constant == 0
    }

    /// A term whose ring normal form is this form, resolving atoms across both
    /// the base interner and any per-goal overlay atoms.
    fn term_with_extra(
        &self,
        interner: &AtomInterner,
        extra_atoms: &[IntegerMathTerm],
    ) -> Option<IntegerMathTerm> {
        let mut term = literal_term(self.constant)?;
        for &(id, coefficient) in &self.atoms {
            let atom_index = id.0 as usize;
            let atom = if atom_index < interner.atoms.len() {
                interner.term(id)
            } else {
                extra_atoms.get(atom_index - interner.atoms.len())?
            };
            let magnitude = literal_term(coefficient.checked_abs()?)?;
            let scaled = if coefficient.unsigned_abs() == 1 {
                atom.clone()
            } else {
                IntegerMathTerm::Multiply(Box::new(magnitude), Box::new(atom.clone()))
            };
            term = if coefficient > 0 {
                IntegerMathTerm::Add(Box::new(term), Box::new(scaled))
            } else {
                IntegerMathTerm::Subtract(Box::new(term), Box::new(scaled))
            };
        }
        Some(term)
    }

    /// A term whose ring normal form is this form.
    fn term(&self, interner: &AtomInterner) -> Option<IntegerMathTerm> {
        self.term_with_extra(interner, &[])
    }
}

/// Returns true iff `left - right` has nonnegative constant, at most 16 nonzero
/// atoms, and all positive coefficients, without allocating or cloning.
fn diff_is_nonnegative(left: &Form, right: &Form) -> bool {
    let Some(constant) = left.constant.checked_sub(right.constant) else {
        return false;
    };
    if constant < 0 {
        return false;
    }
    let (mut left_index, mut right_index, mut count) = (0, 0, 0usize);
    while left_index < left.atoms.len() && right_index < right.atoms.len() {
        let (a_id, a_c) = left.atoms[left_index];
        let (b_id, b_c) = right.atoms[right_index];
        match a_id.cmp(&b_id) {
            Ordering::Less => {
                if a_c <= 0 {
                    return false;
                }
                count += 1;
                if count > 16 {
                    return false;
                }
                left_index += 1;
            }
            Ordering::Greater => {
                let Some(negated) = b_c.checked_neg() else {
                    return false;
                };
                if negated <= 0 {
                    return false;
                }
                count += 1;
                if count > 16 {
                    return false;
                }
                right_index += 1;
            }
            Ordering::Equal => {
                let Some(difference) = a_c.checked_sub(b_c) else {
                    return false;
                };
                if difference < 0 {
                    return false;
                }
                if difference > 0 {
                    count += 1;
                    if count > 16 {
                        return false;
                    }
                }
                left_index += 1;
                right_index += 1;
            }
        }
    }
    for &(_, a_c) in &left.atoms[left_index..] {
        if a_c <= 0 {
            return false;
        }
        count += 1;
        if count > 16 {
            return false;
        }
    }
    for &(_, b_c) in &right.atoms[right_index..] {
        let Some(negated) = b_c.checked_neg() else {
            return false;
        };
        if negated <= 0 {
            return false;
        }
        count += 1;
        if count > 16 {
            return false;
        }
    }
    true
}

fn literal_value(literal: IntegerMathLiteral) -> Option<i128> {
    let magnitude = i128::try_from(literal.magnitude()).ok()?;
    Some(if literal.negative() {
        -magnitude
    } else {
        magnitude
    })
}

fn literal_term(value: i128) -> Option<IntegerMathTerm> {
    IntegerMathLiteral::new(value < 0, value.unsigned_abs())
        .ok()
        .map(IntegerMathTerm::IntegerLiteral)
}

// Splitting saves and restores both caches whenever equality premises change.
#[derive(Default)]
pub(in crate::proofs::prove) struct LinearCache {
    system: std::cell::OnceCell<Option<Arc<CachedLinearSystem>>>,
    product: std::cell::OnceCell<Option<Arc<ProductInputs>>>,
}

struct ProductInputs {
    values: Box<[usize]>,
    checked: Option<OwnedCheckedValueEquations>,
    equations: std::sync::OnceLock<Box<[Equation]>>,
}

/// Each row keeps the equation it represents as a combination of the input
/// equations. Cross multiplication eliminates a pivot without fractions.
struct Row<Uses> {
    form: Form,
    uses: Uses,
}

type Multipliers = (u16, i128);

struct Basis {
    rows: Box<[(AtomId, Row<std::ops::Range<usize>>)]>,
    entries: Box<[Multipliers]>,
}

// Merge two sorted lists, checking the same products and subtraction as
// dense elimination. A cancellation removes the entry immediately.
fn combine(
    uses: &mut Vec<Multipliers>,
    scale: i128,
    other: &[Multipliers],
    subtract: i128,
    scratch: &mut Vec<Multipliers>,
) -> Option<()> {
    scratch.clear();
    let mut left = uses.iter().copied().peekable();
    let mut right = other.iter().copied().peekable();
    while let Some(index) = left
        .peek()
        .into_iter()
        .chain(right.peek())
        .map(|pair| pair.0)
        .min()
    {
        let current = left
            .next_if(|pair| pair.0 == index)
            .map_or(0, |pair| pair.1);
        let previous = right
            .next_if(|pair| pair.0 == index)
            .map_or(0, |pair| pair.1);
        let count = current
            .checked_mul(scale)?
            .checked_sub(previous.checked_mul(subtract)?)?;
        if count != 0 {
            scratch.push((index, count));
        }
    }
    std::mem::swap(uses, scratch);
    Some(())
}

impl Row<Vec<Multipliers>> {
    /// Eliminate `pivot` from `self` against `previous` by unimodular
    /// Euclidean steps so `previous` keeps `gcd(leading, value)` on `pivot`
    /// without introducing spurious scaling factors into the basis.
    fn reduce_with(
        &mut self,
        previous: &mut Row<std::ops::Range<usize>>,
        entries: &mut Vec<Multipliers>,
        pivot: AtomId,
        scratch: &mut Vec<Multipliers>,
    ) -> Option<()> {
        while let Some(value) = self.form.get(pivot) {
            let leading = previous.form.get(pivot)?;
            if value.unsigned_abs() < leading.unsigned_abs() {
                // A Euclidean swap is the only time a stored row changes.
                // Keep the displaced multipliers in the reusable work buffer.
                std::mem::swap(&mut self.form, &mut previous.form);
                scratch.clear();
                scratch.extend_from_slice(&entries[previous.uses.clone()]);
                if self.uses.len() <= previous.uses.len() {
                    previous.uses.end = previous.uses.start + self.uses.len();
                    entries[previous.uses.clone()].copy_from_slice(&self.uses);
                } else {
                    let start = entries.len();
                    entries.extend_from_slice(&self.uses);
                    previous.uses = start..entries.len();
                }
                std::mem::swap(&mut self.uses, scratch);
                continue;
            }
            let quotient = value.checked_div(leading)?;
            self.form
                .add_scaled_in_place(&previous.form, quotient.checked_neg()?)?;
            combine(
                &mut self.uses,
                1,
                &entries[previous.uses.clone()],
                quotient,
                scratch,
            )?;
        }
        Some(())
    }
}

/// Shared checked linear-only value equalities reused between `linear_only_system`
/// and `linear_order_premises`.
pub(in crate::proofs::prove) struct LinearOnlyEqualities {
    values: Box<[usize]>,
    equality_value_ids: Box<[ValueId]>,
    has_non_value_equality_subject: bool,
    checked: Option<OwnedCheckedValueEquations>,
}

impl LinearOnlyEqualities {
    fn denoted(
        &self,
        context: &PropositionContext,
        proposition: &Proposition,
    ) -> Option<Proposition> {
        let Some(checked) = &self.checked else {
            return Some(proposition.clone());
        };
        if proposition_unaffected_by_value_equalities(
            proposition,
            self.has_non_value_equality_subject,
            &self.equality_value_ids,
        ) {
            return Some(proposition.clone());
        }
        checked.denotation(context, proposition).ok()
    }
}

fn math_term_has_embed(term: &IntegerMathTerm) -> bool {
    match term {
        IntegerMathTerm::Embed(_) => true,
        IntegerMathTerm::IntegerLiteral(_) | IntegerMathTerm::MathValue { .. } => false,
        IntegerMathTerm::Add(left, right)
        | IntegerMathTerm::Subtract(left, right)
        | IntegerMathTerm::Multiply(left, right)
        | IntegerMathTerm::ShiftLeft {
            value: left,
            count: right,
        }
        | IntegerMathTerm::Quotient(left, right)
        | IntegerMathTerm::Remainder(left, right) => {
            math_term_has_embed(left) || math_term_has_embed(right)
        }
    }
}

/// True when `CheckedValueEquations::denotation` is guaranteed to return
/// `proposition.clone()` unchanged: every equality has a `ScalarTerm::Value`
/// subject, `proposition` mentions at least one value (so it cannot fold as a
/// closed literal relation) and none of its values appear in `equality_value_ids`,
/// and no `IntegerMathTerm::Embed` or unnormalized `Equal` form is present.
fn proposition_unaffected_by_value_equalities(
    proposition: &Proposition,
    has_non_value_equality_subject: bool,
    equality_value_ids: &[ValueId],
) -> bool {
    if has_non_value_equality_subject {
        return false;
    }
    match proposition {
        Proposition::LessOrEqual(..) | Proposition::LessThan(..) => {}
        Proposition::Equal(left, right) => {
            if matches!(left.scalar_type(), ScalarType::BooleanBits(_)) || left > right {
                return false;
            }
        }
        Proposition::IntegerMathLessOrEqual(left, right)
        | Proposition::IntegerMathLessThan(left, right)
        | Proposition::IntegerMathEqual(left, right) => {
            if math_term_has_embed(left) || math_term_has_embed(right) {
                return false;
            }
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => return false,
    }
    let mut has_any = false;
    let mut hits_equality = false;
    let complete = proposition.visit_value_ids(|id| {
        has_any = true;
        if !hits_equality && equality_value_ids.binary_search(&id).is_ok() {
            hits_equality = true;
        }
    });
    complete && has_any && !hits_equality
}

/// Pre-reduced linear system over a `Prover`'s fixed equation facts.
pub(in crate::proofs::prove) struct CachedLinearSystem {
    has_math: bool,
    has_opaque_value_equality: bool,
    values: Vec<usize>,
    has_equalities: bool,
    checked_equalities: Option<OwnedCheckedValueEquations>,
    has_non_value_equality_subject: bool,
    equality_value_ids: Vec<ValueId>,
    equations: Vec<Equation>,
    interner: AtomInterner,
    basis: Basis,
}

pub(in crate::proofs::prove) struct CachedLinearOrderPremises {
    equalities: Arc<LinearOnlyEqualities>,
    interner: AtomInterner,
    premises: Vec<CachedOrderPremise>,
    // Dense CSR index over 2-atom slack forms `high - low + constant >= 0` with
    // `constant <= 0`, keyed by `low: AtomId`. Replaces O(P) scans per `(low, high)`
    // pair in `delta_minimum` and `prove_atom_pair_slack` with O(out-degree(low)).
    pair_offsets: Vec<u32>,
    pair_entries: Vec<(AtomId, u32)>,
}

impl CachedLinearOrderPremises {
    #[inline]
    fn find_pair_premise(&self, low: AtomId, high: AtomId) -> Option<(usize, i128)> {
        let low_index = low.0 as usize;
        if low_index + 1 >= self.pair_offsets.len() {
            return None;
        }
        let start = self.pair_offsets[low_index] as usize;
        let end = self.pair_offsets[low_index + 1] as usize;
        for &(candidate_high, premise_index) in &self.pair_entries[start..end] {
            if candidate_high == high {
                let idx = premise_index as usize;
                return Some((idx, self.premises[idx].slack_form.constant));
            }
        }
        None
    }
}

struct CachedOrderPremise {
    index: usize,
    strict: bool,
    prem_math: Proposition,
    subtract_offset: Option<IntegerMathTerm>,
    prem_den: Proposition,
    prem_l: IntegerMathTerm,
    prem_r: IntegerMathTerm,
    prem_l_form: Form,
    prem_r_form: Form,
    slack_form: Form,
}

impl CachedLinearSystem {
    fn denoted(
        &self,
        context: &PropositionContext,
        proposition: &Proposition,
    ) -> Option<Proposition> {
        if !self.has_equalities {
            return Some(proposition.clone());
        }
        if proposition_unaffected_by_value_equalities(
            proposition,
            self.has_non_value_equality_subject,
            &self.equality_value_ids,
        ) {
            return Some(proposition.clone());
        }
        self.checked_equalities
            .as_ref()?
            .denotation(context, proposition)
            .ok()
    }

    fn reduce_target(&self, target: Form) -> Option<(Vec<Multipliers>, i128)> {
        reduce_target_with_basis(&self.basis, target)
    }

    /// When the full greedy basis expands through unrelated deep sub-equations
    /// and exceeds `MAX_CHAIN_EQUATIONS`, rebuild a small goal-centered basis
    /// expanding outward from `target`'s atoms (placing closed equations before
    /// frontier equations at each hop) so short local derivations succeed.
    fn solve_goal_local(
        &self,
        target: Form,
        accepts: impl Fn(i128) -> bool,
    ) -> Option<Vec<(Equation, i128)>> {
        let atom_count = self.interner.atoms.len();
        if atom_count == 0 || self.equations.is_empty() {
            return None;
        }
        let mut forms: Vec<Option<Form>> = Vec::with_capacity(self.equations.len());
        for equation in &self.equations {
            let mut overlay = OverlayInterner::new(&self.interner);
            let form = Form::of(&mut overlay, &equation.left).and_then(|mut form| {
                form.add_term(&mut overlay, &equation.right, -1)?;
                let known = atom_count as u32;
                (!form.atoms.iter().any(|&(id, _)| id.0 >= known)).then_some(form)
            });
            forms.push(form);
        }
        let mut active = vec![false; atom_count];
        for &(atom, _) in &target.atoms {
            let slot = atom.0 as usize;
            if slot < active.len() {
                active[slot] = true;
            }
        }
        let mut picked = vec![false; self.equations.len()];
        let mut local_indices: Vec<usize> = Vec::new();
        let mut local_forms: Vec<Form> = Vec::new();
        let mut closed_batch: Vec<usize> = Vec::new();
        let mut frontier_batch: Vec<usize> = Vec::new();
        for _hop in 0..4 {
            closed_batch.clear();
            frontier_batch.clear();
            for (equation_index, form_opt) in forms.iter().enumerate() {
                if picked[equation_index] {
                    continue;
                }
                let Some(form) = form_opt else {
                    continue;
                };
                if form.atoms.is_empty() {
                    continue;
                }
                let mut touches_active = false;
                let mut all_active = true;
                for &(atom, _) in &form.atoms {
                    if active[atom.0 as usize] {
                        touches_active = true;
                    } else {
                        all_active = false;
                    }
                }
                if touches_active {
                    if all_active {
                        closed_batch.push(equation_index);
                    } else {
                        frontier_batch.push(equation_index);
                    }
                }
            }
            if closed_batch.is_empty() && frontier_batch.is_empty() {
                break;
            }
            for &equation_index in closed_batch.iter().chain(frontier_batch.iter()) {
                picked[equation_index] = true;
                local_indices.push(equation_index);
                local_forms.push(forms[equation_index].clone().expect("validated form"));
            }
            if let Some(basis) = build_basis(local_forms.clone())
                && let Some((coefficients, residual)) =
                    reduce_target_with_basis(&basis, target.clone())
                && accepts(residual)
                && (1..=MAX_CHAIN_EQUATIONS).contains(&coefficients.len())
            {
                return Some(
                    coefficients
                        .into_iter()
                        .map(|(index, coefficient)| {
                            (
                                self.equations[local_indices[usize::from(index)]].clone(),
                                coefficient,
                            )
                        })
                        .collect(),
                );
            }
            for &equation_index in &frontier_batch {
                if let Some(form) = &forms[equation_index] {
                    for &(atom, _) in &form.atoms {
                        active[atom.0 as usize] = true;
                    }
                }
            }
        }
        None
    }

    fn constant_value(&self, context: &PropositionContext, subject: &ScalarTerm) -> Option<i128> {
        let query = Proposition::Equal(subject.clone(), subject.clone());
        let target = match self.denoted(context, &query) {
            Some(Proposition::Equal(ref denoted_subject, _)) => {
                Form::of_existing_scalar(&self.interner, denoted_subject)?
            }
            _ => Form::of_existing_scalar(&self.interner, subject)?,
        };
        if target.atoms.is_empty() {
            return Some(target.constant);
        }
        let (_, residual) = self.reduce_target(target)?;
        Some(residual)
    }

    /// Build `left - right` allowing atoms absent from `self.interner` to cancel
    /// between `left` and `right`, and reject immediately if any unknown atom survives.
    fn difference_form(&self, left: &IntegerMathTerm, right: &IntegerMathTerm) -> Option<Form> {
        let mut overlay = OverlayInterner::new(&self.interner);
        let mut target = Form::of(&mut overlay, left)?;
        target.add_term(&mut overlay, right, -1)?;
        let known_atoms = self.interner.atoms.len() as u32;
        if target.atoms.iter().any(|&(id, _)| id.0 >= known_atoms) {
            return None;
        }
        Some(target)
    }

    fn solve_equality(
        &self,
        context: &PropositionContext,
        goal: &Proposition,
    ) -> Option<(
        Proposition,
        IntegerMathTerm,
        IntegerMathTerm,
        Vec<(Equation, i128)>,
        Vec<usize>,
    )> {
        if !self.has_math {
            return None;
        }
        let transported = self.denoted(context, goal)?;
        let (left, right) = match &transported {
            Proposition::Equal(left, right)
                if left.scalar_type() == right.scalar_type()
                    && left
                        .scalar_type()
                        .as_integer()
                        .is_some_and(IntegerType::is_computational) =>
            {
                (
                    IntegerMathTerm::embed(left.clone())?,
                    IntegerMathTerm::embed(right.clone())?,
                )
            }
            Proposition::IntegerMathEqual(left, right) => (left.clone(), right.clone()),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return None,
        };
        let target = self.difference_form(&left, &right)?;
        if target.is_zero() {
            return None;
        }
        let (coefficients, residual) = self.reduce_target(target.clone())?;
        if residual != 0 {
            return None;
        }
        let selected = self
            .selected_equations(coefficients)
            .or_else(|| self.solve_goal_local(target, |local_residual| local_residual == 0))?;
        Some((transported, left, right, selected, self.values.clone()))
    }

    fn selected_equations(&self, coefficients: Vec<Multipliers>) -> Option<Vec<(Equation, i128)>> {
        if !(1..=MAX_CHAIN_EQUATIONS).contains(&coefficients.len()) {
            return None;
        }
        Some(
            coefficients
                .into_iter()
                .map(|(index, coefficient)| {
                    (self.equations[usize::from(index)].clone(), coefficient)
                })
                .collect(),
        )
    }

    fn solve_order(
        &self,
        context: &PropositionContext,
        goal: &Proposition,
        strict: bool,
    ) -> Option<(
        Proposition,
        IntegerMathTerm,
        IntegerMathTerm,
        Vec<(Equation, i128)>,
        Vec<usize>,
    )> {
        let transported = self.denoted(context, goal)?;
        let (left, right) = match &transported {
            Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right)
                if left.scalar_type() == right.scalar_type()
                    && left
                        .scalar_type()
                        .as_integer()
                        .is_some_and(IntegerType::is_computational) =>
            {
                (
                    IntegerMathTerm::embed(left.clone())?,
                    IntegerMathTerm::embed(right.clone())?,
                )
            }
            Proposition::IntegerMathLessOrEqual(left, right)
            | Proposition::IntegerMathLessThan(left, right) => (left.clone(), right.clone()),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return None,
        };
        let target = self.difference_form(&left, &right)?;
        let (coefficients, residual) = self.reduce_target(target.clone())?;
        if strict {
            if residual >= 0 {
                return None;
            }
        } else if residual > 0 {
            return None;
        }
        let selected = self.selected_equations(coefficients).or_else(|| {
            self.solve_goal_local(target, |local_residual| {
                if strict {
                    local_residual < 0
                } else {
                    local_residual <= 0
                }
            })
        })?;
        Some((transported, left, right, selected, self.values.clone()))
    }
}

fn reduce_target_with_basis(basis: &Basis, target: Form) -> Option<(Vec<Multipliers>, i128)> {
    let mut row = Row {
        form: target,
        uses: Vec::new(),
    };
    let mut target_scale: i128 = 1;
    let mut scratch = Vec::new();
    for (pivot, previous) in &basis.rows {
        let pivot = *pivot;
        let Some(value) = row.form.get(pivot) else {
            continue;
        };
        let leading = previous.form.get(pivot)?;
        let (mut gcd_left, mut gcd_right) = (leading.unsigned_abs(), value.unsigned_abs());
        while gcd_right != 0 {
            (gcd_left, gcd_right) = (gcd_right, gcd_left % gcd_right);
        }
        let divisor = i128::try_from(gcd_left).ok()?;
        let scale = leading.checked_div(divisor)?;
        let subtract = value.checked_div(divisor)?;
        row.form.scale_in_place(scale)?;
        row.form
            .add_scaled_in_place(&previous.form, subtract.checked_neg()?)?;
        target_scale = target_scale.checked_mul(scale)?;
        combine(
            &mut row.uses,
            scale,
            &basis.entries[previous.uses.clone()],
            subtract,
            &mut scratch,
        )?;
    }
    if !row.form.atoms.is_empty() {
        return None;
    }
    if target_scale == 0 || row.form.constant.checked_rem(target_scale)? != 0 {
        return None;
    }
    let residual = row.form.constant.checked_div(target_scale)?;
    let divisor = target_scale.checked_neg()?;
    for (_, count) in &mut row.uses {
        if count.checked_rem(divisor)? != 0 {
            return None;
        }
        *count = count.checked_div(divisor)?;
    }
    Some((row.uses, residual))
}

/// Build the upper-triangular row-echelon basis of `equations` once so every
/// subsequent target query only reduces one row against `basis`.
fn build_basis(equations: Vec<Form>) -> Option<Basis> {
    let mut scratch = Vec::new();
    let mut entries = Vec::with_capacity(equations.len());
    let mut rows = Vec::with_capacity(equations.len());
    let mut uses = Vec::new();
    for (index, form) in equations.into_iter().enumerate() {
        uses.clear();
        uses.push((u16::try_from(index).ok()?, 1));
        let mut row = Row { form, uses };
        for &mut (pivot, ref mut previous) in &mut rows {
            row.reduce_with(previous, &mut entries, pivot, &mut scratch)?;
        }
        uses = row.uses;
        if let Some(&(pivot, _)) = row.form.atoms.first() {
            let start = entries.len();
            entries.extend_from_slice(&uses);
            rows.push((
                pivot,
                Row {
                    form: row.form,
                    uses: start..entries.len(),
                },
            ));
        }
    }
    let rows = rows.into_boxed_slice();
    Some(Basis {
        rows,
        entries: entries.into_boxed_slice(),
    })
}

#[cfg(test)]
fn combination(interner: AtomInterner, target: Form, equations: Vec<Form>) -> Option<Vec<i128>> {
    let count = equations.len();
    let basis = build_basis(equations)?;
    let zero = literal_term(0)?;
    let system = CachedLinearSystem {
        has_math: true,
        has_opaque_value_equality: false,
        values: Vec::new(),
        has_equalities: false,
        checked_equalities: None,
        has_non_value_equality_subject: false,
        equality_value_ids: Vec::new(),
        equations: (0..count)
            .map(|fact| Equation {
                left: zero.clone(),
                right: zero.clone(),
                fact,
            })
            .collect(),
        interner,
        basis,
    };
    let (coefficients, residual) = system.reduce_target(target)?;
    let mut dense = vec![0; count];
    for (index, count) in coefficients {
        dense[usize::from(index)] = count;
    }
    (residual == 0).then_some(dense)
}

/// One mathematical equation and the fact that supplies its proof.
#[derive(Clone)]
struct Equation {
    left: IntegerMathTerm,
    right: IntegerMathTerm,
    fact: usize,
}

impl Prover<'_> {
    /// Substitute stated equations for operands and factors of a product
    /// equality (or sum/difference relating to a product). The closed integer
    /// kernel compares the expanded products as polynomials. Each substitution
    /// is replayed by congruence, even if a factor is zero.
    pub(in crate::proofs::prove) fn product_equality(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::IntegerMathEqual(raw_left, raw_right) = goal else {
            return None;
        };
        if !matches!(raw_left, IntegerMathTerm::Multiply(..))
            && !matches!(raw_right, IntegerMathTerm::Multiply(..))
        {
            return None;
        }
        let inputs = self
            .linear_system
            .product
            .get_or_init(|| {
                if self
                    .facts
                    .iter()
                    .filter(|fact| {
                        matches!(
                            fact.proposition(),
                            Proposition::IntegerMathEqual(..) | Proposition::Equal(..)
                        )
                    })
                    .nth(MAX_EQUATIONS * 4)
                    .is_some()
                {
                    return None;
                }
                let values = self.acyclic_value_equalities(Substitution::All);
                let checked = if values.is_empty() {
                    None
                } else {
                    Some(
                        OwnedCheckedValueEquations::check(
                            self.context,
                            values
                                .iter()
                                .map(|&index| self.facts[index].proposition().clone())
                                .collect(),
                        )
                        .ok()?,
                    )
                };
                Some(Arc::new(ProductInputs {
                    values: values.into_boxed_slice(),
                    checked,
                    equations: Default::default(),
                }))
            })
            .as_ref()?
            .clone();
        let values = &inputs.values;
        let denoted =
            |context: &PropositionContext, proposition: &Proposition| match &inputs.checked {
                Some(checked) => checked.denotation(context, proposition).ok(),
                None => Some(proposition.clone()),
            };
        let transported = denoted(self.context, goal)?;
        let wrap_transport = |this: &mut Self, proof: ProofNode| -> ProofNode {
            if values.is_empty() {
                return proof;
            }
            let eq_proofs = values
                .iter()
                .map(|&index| this.compound_order_fact_arc(index))
                .collect();
            node(
                goal.clone(),
                ProofRule::ValueEqualityTransport {
                    premise: Arc::new(proof),
                    equalities: eq_proofs,
                },
            )
        };
        if let Some(proof) = self.closed(transported.clone()) {
            return Some(wrap_transport(self, proof));
        }
        let Proposition::IntegerMathEqual(left, right) = &transported else {
            return None;
        };
        let equations = inputs
            .equations
            .get_or_init(|| self.linear_equations(&denoted, values).into_boxed_slice());
        if equations.len() > MAX_EQUATIONS {
            return None;
        }
        let mut terms = [left.clone(), right.clone()];
        enum ProductStep<'a, E> {
            Direct {
                original: [IntegerMathTerm; 2],
                side: usize,
                equation: &'a E,
            },
            AddOperand {
                original: [IntegerMathTerm; 2],
                side: usize,
                other: IntegerMathTerm,
                equation: &'a E,
            },
            Translate {
                original: [IntegerMathTerm; 2],
                addend: IntegerMathTerm,
            },
        }
        let mut steps = Vec::new();
        let mut translated = false;
        let mut visited: [Vec<IntegerMathTerm>; 2] =
            [vec![terms[0].clone()], vec![terms[1].clone()]];
        let find_replacement = |target: &IntegerMathTerm, seen: &[IntegerMathTerm]| {
            equations
                .iter()
                .find_map(|eq| {
                    (target == &eq.left && !seen.contains(&eq.right)).then_some((eq, &eq.right))
                })
                .or_else(|| {
                    equations.iter().find_map(|eq| {
                        (target == &eq.right
                            && (matches!(target, IntegerMathTerm::Add(..))
                                || !matches!(
                                    eq.left,
                                    IntegerMathTerm::Embed(_) | IntegerMathTerm::MathValue { .. }
                                ))
                            && !seen.contains(&eq.left))
                        .then_some((eq, &eq.left))
                    })
                })
        };
        for _round in 0..12 {
            let mut changed = false;
            for side in 0..terms.len() {
                if let Some((equation, value)) = find_replacement(&terms[side], &visited[side]) {
                    steps.push(ProductStep::Direct {
                        original: terms.clone(),
                        side,
                        equation,
                    });
                    terms[side] = value.clone();
                    visited[side].push(terms[side].clone());
                    changed = true;
                    continue;
                }
                match &terms[side] {
                    IntegerMathTerm::Multiply(first, second) => {
                        if let Some((equation, value)) = find_replacement(first, &[]) {
                            let next =
                                IntegerMathTerm::Multiply(Box::new(value.clone()), second.clone());
                            if !visited[side].contains(&next) {
                                steps.push(ProductStep::Direct {
                                    original: terms.clone(),
                                    side,
                                    equation,
                                });
                                terms[side] = next;
                                visited[side].push(terms[side].clone());
                                changed = true;
                            }
                        } else if let Some((equation, value)) = find_replacement(second, &[]) {
                            let next =
                                IntegerMathTerm::Multiply(first.clone(), Box::new(value.clone()));
                            if !visited[side].contains(&next) {
                                steps.push(ProductStep::Direct {
                                    original: terms.clone(),
                                    side,
                                    equation,
                                });
                                terms[side] = next;
                                visited[side].push(terms[side].clone());
                                changed = true;
                            }
                        }
                    }
                    IntegerMathTerm::Add(first, second) => {
                        if let Some((equation, value)) = find_replacement(first, &[]) {
                            let next =
                                IntegerMathTerm::Add(Box::new(value.clone()), second.clone());
                            if !visited[side].contains(&next) {
                                let other = second.as_ref().clone();
                                steps.push(ProductStep::AddOperand {
                                    original: terms.clone(),
                                    side,
                                    other,
                                    equation,
                                });
                                terms[side] = next;
                                visited[side].push(terms[side].clone());
                                changed = true;
                            }
                        } else if let Some((equation, value)) = find_replacement(second, &[]) {
                            let next = IntegerMathTerm::Add(first.clone(), Box::new(value.clone()));
                            if !visited[side].contains(&next) {
                                let other = first.as_ref().clone();
                                steps.push(ProductStep::AddOperand {
                                    original: terms.clone(),
                                    side,
                                    other,
                                    equation,
                                });
                                terms[side] = next;
                                visited[side].push(terms[side].clone());
                                changed = true;
                            }
                        }
                    }
                    IntegerMathTerm::IntegerLiteral(_)
                    | IntegerMathTerm::MathValue { .. }
                    | IntegerMathTerm::Embed(_)
                    | IntegerMathTerm::Subtract(..)
                    | IntegerMathTerm::ShiftLeft { .. }
                    | IntegerMathTerm::Quotient(..)
                    | IntegerMathTerm::Remainder(..) => {}
                }
            }
            if !changed && !translated {
                for side in 0..2 {
                    if matches!(
                        terms[side],
                        IntegerMathTerm::Embed(_) | IntegerMathTerm::MathValue { .. }
                    ) && let Some(addend) = equations.iter().find_map(|eq| {
                        let check = |sum: &IntegerMathTerm| match sum {
                            IntegerMathTerm::Add(left_addend, right_addend)
                                if left_addend.as_ref() == &terms[side] =>
                            {
                                Some(right_addend.as_ref().clone())
                            }
                            IntegerMathTerm::Add(left_addend, right_addend)
                                if right_addend.as_ref() == &terms[side] =>
                            {
                                Some(left_addend.as_ref().clone())
                            }
                            IntegerMathTerm::IntegerLiteral(_)
                            | IntegerMathTerm::MathValue { .. }
                            | IntegerMathTerm::Embed(_)
                            | IntegerMathTerm::Add(..)
                            | IntegerMathTerm::Subtract(..)
                            | IntegerMathTerm::Multiply(..)
                            | IntegerMathTerm::ShiftLeft { .. }
                            | IntegerMathTerm::Quotient(..)
                            | IntegerMathTerm::Remainder(..) => None,
                        };
                        check(&eq.left).or_else(|| check(&eq.right))
                    }) {
                        steps.push(ProductStep::Translate {
                            original: terms.clone(),
                            addend: addend.clone(),
                        });
                        terms[0] = IntegerMathTerm::Add(
                            Box::new(terms[0].clone()),
                            Box::new(addend.clone()),
                        );
                        terms[1] =
                            IntegerMathTerm::Add(Box::new(terms[1].clone()), Box::new(addend));
                        visited[0].push(terms[0].clone());
                        visited[1].push(terms[1].clone());
                        translated = true;
                        changed = true;
                        break;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        if steps.is_empty() {
            return None;
        }
        let order = |terms: &[IntegerMathTerm; 2], reverse: usize| {
            Proposition::IntegerMathLessOrEqual(terms[reverse].clone(), terms[1 - reverse].clone())
        };
        let zero_lit = || {
            IntegerMathTerm::IntegerLiteral(
                semantic_vocabulary::IntegerMathLiteral::from_integer_value(
                    semantic_vocabulary::IntegerValue::Unsigned(0),
                ),
            )
        };
        let mut forward = self.closed(order(&terms, 0))?;
        let mut backward = self.closed(order(&terms, 1))?;
        for step in steps.into_iter().rev() {
            match step {
                ProductStep::Direct {
                    original,
                    side,
                    equation,
                } => {
                    let equality = Arc::new(self.linear_premise(equation, values)?);
                    let substitute = |relation: ProofNode, reverse: usize| {
                        node(
                            order(&original, reverse),
                            ProofRule::IntegerOrderSubstitution {
                                relation: Arc::new(relation),
                                equality: Arc::clone(&equality),
                                endpoint: side ^ reverse,
                            },
                        )
                    };
                    forward = substitute(forward, 0);
                    backward = substitute(backward, 1);
                }
                ProductStep::AddOperand {
                    original,
                    side,
                    other,
                    equation,
                } => {
                    let equality = Arc::new(self.linear_premise(equation, values)?);
                    let neg =
                        IntegerMathTerm::Subtract(Box::new(zero_lit()), Box::new(other.clone()));
                    let rewrite_add = |relation: ProofNode, reverse: usize| -> Option<ProofNode> {
                        let endpoint = side ^ reverse;
                        let shifted = translate(relation, neg.clone())?;
                        let (s_lo, s_hi) = ends(&shifted)?;
                        let (rel_lo, rel_hi) = match endpoint {
                            0 => {
                                let new_op = match &original[side] {
                                    IntegerMathTerm::Add(left_addend, right_addend) => {
                                        if left_addend.as_ref() == &other {
                                            if right_addend.as_ref() == &equation.left {
                                                &equation.right
                                            } else {
                                                &equation.left
                                            }
                                        } else if left_addend.as_ref() == &equation.left {
                                            &equation.right
                                        } else {
                                            &equation.left
                                        }
                                    }
                                    IntegerMathTerm::IntegerLiteral(_)
                                    | IntegerMathTerm::MathValue { .. }
                                    | IntegerMathTerm::Embed(_)
                                    | IntegerMathTerm::Subtract(..)
                                    | IntegerMathTerm::Multiply(..)
                                    | IntegerMathTerm::ShiftLeft { .. }
                                    | IntegerMathTerm::Quotient(..)
                                    | IntegerMathTerm::Remainder(..) => return None,
                                };
                                (new_op.clone(), s_hi.clone())
                            }
                            1 => {
                                let new_op = match &original[side] {
                                    IntegerMathTerm::Add(left_addend, right_addend) => {
                                        if left_addend.as_ref() == &other {
                                            if right_addend.as_ref() == &equation.left {
                                                &equation.right
                                            } else {
                                                &equation.left
                                            }
                                        } else if left_addend.as_ref() == &equation.left {
                                            &equation.right
                                        } else {
                                            &equation.left
                                        }
                                    }
                                    IntegerMathTerm::IntegerLiteral(_)
                                    | IntegerMathTerm::MathValue { .. }
                                    | IntegerMathTerm::Embed(_)
                                    | IntegerMathTerm::Subtract(..)
                                    | IntegerMathTerm::Multiply(..)
                                    | IntegerMathTerm::ShiftLeft { .. }
                                    | IntegerMathTerm::Quotient(..)
                                    | IntegerMathTerm::Remainder(..) => return None,
                                };
                                (s_lo.clone(), new_op.clone())
                            }
                            _ => return None,
                        };
                        let into = self.closed_math_le(&rel_lo, s_lo)?;
                        let out = self.closed_math_le(s_hi, &rel_hi)?;
                        let isolated = chain_math(chain_math(into, shifted)?, out)?;
                        let old_op = match &original[side] {
                            IntegerMathTerm::Add(left_addend, right_addend)
                                if left_addend.as_ref() == &other =>
                            {
                                right_addend.as_ref().clone()
                            }
                            IntegerMathTerm::Add(left_addend, _) => left_addend.as_ref().clone(),
                            IntegerMathTerm::IntegerLiteral(_)
                            | IntegerMathTerm::MathValue { .. }
                            | IntegerMathTerm::Embed(_)
                            | IntegerMathTerm::Subtract(..)
                            | IntegerMathTerm::Multiply(..)
                            | IntegerMathTerm::ShiftLeft { .. }
                            | IntegerMathTerm::Quotient(..)
                            | IntegerMathTerm::Remainder(..) => return None,
                        };
                        let sub_goal = match endpoint {
                            0 => Proposition::IntegerMathLessOrEqual(old_op, rel_hi),
                            1 => Proposition::IntegerMathLessOrEqual(rel_lo, old_op),
                            _ => return None,
                        };
                        let substituted = node(
                            sub_goal,
                            ProofRule::IntegerOrderSubstitution {
                                relation: Arc::new(isolated),
                                equality: Arc::clone(&equality),
                                endpoint,
                            },
                        );
                        let restored = translate(substituted, other.clone())?;
                        let (r_lo, r_hi) = ends(&restored)?;
                        let target_lo = &original[reverse];
                        let target_hi = &original[1 - reverse];
                        let into2 = self.closed_math_le(target_lo, r_lo)?;
                        let out2 = self.closed_math_le(r_hi, target_hi)?;
                        chain_math(chain_math(into2, restored)?, out2)
                    };
                    forward = rewrite_add(forward, 0)?;
                    backward = rewrite_add(backward, 1)?;
                }
                ProductStep::Translate { original, addend } => {
                    let neg = IntegerMathTerm::Subtract(Box::new(zero_lit()), Box::new(addend));
                    let untranslate = |relation: ProofNode, reverse: usize| {
                        let shifted = translate(relation, neg.clone())?;
                        let (s_lo, s_hi) = ends(&shifted)?;
                        let lower = &original[reverse];
                        let upper = &original[1 - reverse];
                        let into = self.closed_math_le(lower, s_lo)?;
                        let out = self.closed_math_le(s_hi, upper)?;
                        chain_math(chain_math(into, shifted)?, out)
                    };
                    forward = untranslate(forward, 0)?;
                    backward = untranslate(backward, 1)?;
                }
            }
        }
        let proof = node(
            transported,
            ProofRule::IntegerOrderAntisymmetry {
                forward: Arc::new(forward),
                backward: Arc::new(backward),
            },
        );
        Some(wrap_transport(self, proof))
    }

    fn linear_system(&self) -> Option<&CachedLinearSystem> {
        self.linear_system
            .system
            .get_or_init(|| {
                self.build_linear_system_with(false)
                    .map(std::sync::Arc::new)
            })
            .as_deref()
    }

    fn linear_only_system(&self) -> Option<&CachedLinearSystem> {
        self.linear_only_system
            .get_or_init(|| self.build_linear_system_with(true).map(std::sync::Arc::new))
            .as_deref()
    }

    fn linear_only_equalities(&self) -> Option<&Arc<LinearOnlyEqualities>> {
        self.linear_only_equalities
            .get_or_init(|| {
                let values = self.acyclic_value_equalities(Substitution::LiftedOrder);
                let mut has_non_value_equality_subject = false;
                let mut equality_value_ids = Vec::with_capacity(values.len());
                let mut equalities = Vec::with_capacity(values.len());
                for &index in &values {
                    let prop = self.facts[index].proposition();
                    if let Proposition::Equal(ScalarTerm::Value { id, .. }, _) = prop {
                        equality_value_ids.push(*id);
                    } else {
                        has_non_value_equality_subject = true;
                    }
                    equalities.push(prop.clone());
                }
                if equality_value_ids.len() > 1 {
                    if !equality_value_ids.is_sorted() {
                        equality_value_ids.sort_unstable();
                    }
                    equality_value_ids.dedup();
                }
                let checked = (!equalities.is_empty())
                    .then(|| OwnedCheckedValueEquations::check(self.context, equalities).ok())
                    .flatten();
                if !values.is_empty() && checked.is_none() {
                    return None;
                }
                Some(Arc::new(LinearOnlyEqualities {
                    values: values.into_boxed_slice(),
                    equality_value_ids: equality_value_ids.into_boxed_slice(),
                    has_non_value_equality_subject,
                    checked,
                }))
            })
            .as_ref()
    }

    pub(in crate::proofs::prove) fn linear_constant_u64(
        &self,
        subject: &ScalarTerm,
        extent: u64,
    ) -> Option<u64> {
        let system = self.linear_system()?;
        let value = system.constant_value(self.context, subject).or_else(|| {
            system
                .has_opaque_value_equality
                .then(|| {
                    self.linear_only_system()?
                        .constant_value(self.context, subject)
                })
                .flatten()
        })?;
        u64::try_from(value).ok().filter(|&index| index < extent)
    }

    fn build_linear_system_with(&self, linear_only: bool) -> Option<CachedLinearSystem> {
        let mut count = 0;
        let mut has_math = false;
        for fact in &self.facts {
            match fact.proposition() {
                Proposition::IntegerMathEqual(..) => has_math = true,
                Proposition::Equal(..) => {}
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => continue,
            }
            count += 1;
            if count > MAX_EQUATIONS {
                return None;
            }
        }
        if count == 0 {
            return None;
        }
        let values = self.acyclic_value_equalities(if linear_only {
            Substitution::Linear
        } else {
            Substitution::All
        });
        // Every `Proposition::Equal` included in `values` substitutes its LHS to
        // its RHS under `checked_equalities`, producing `t == t` which
        // `linear_equations` always discards. When there are no `IntegerMathEqual`
        // facts and no remaining computational-integer `Equal` facts outside
        // `values`, the equation set is guaranteed empty: skip validation and basis
        // construction entirely.
        if !has_math {
            let has_non_definition_integer_equality =
                self.facts.iter().enumerate().any(|(fact_index, fact)| {
                    if let Proposition::Equal(left, right) = fact.proposition()
                        && left.scalar_type() == right.scalar_type()
                        && left
                            .scalar_type()
                            .as_integer()
                            .is_some_and(IntegerType::is_computational)
                        && values.binary_search(&fact_index).is_err()
                    {
                        true
                    } else {
                        false
                    }
                });
            if !has_non_definition_integer_equality {
                return None;
            }
        }
        let mut has_non_value_equality_subject = false;
        let mut has_opaque_value_equality = false;
        let mut equality_value_ids = Vec::with_capacity(values.len());
        let mut equalities = Vec::with_capacity(values.len());
        for &index in &values {
            let prop = self.facts[index].proposition();
            if let Proposition::Equal(ScalarTerm::Value { id, .. }, definition) = prop {
                equality_value_ids.push(*id);
                if !Form::is_linear_scalar(definition) {
                    has_opaque_value_equality = true;
                }
            } else {
                has_non_value_equality_subject = true;
            }
            equalities.push(prop.clone());
        }
        if equality_value_ids.len() > 1 {
            if !equality_value_ids.is_sorted() {
                equality_value_ids.sort_unstable();
            }
            equality_value_ids.dedup();
        }
        let has_equalities = !equalities.is_empty();
        let checked_equalities = has_equalities
            .then(|| OwnedCheckedValueEquations::check(self.context, equalities).ok())
            .flatten();
        let denoted = |context: &PropositionContext, proposition: &Proposition| {
            if !has_equalities {
                return Some(proposition.clone());
            }
            if proposition_unaffected_by_value_equalities(
                proposition,
                has_non_value_equality_subject,
                &equality_value_ids,
            ) {
                return Some(proposition.clone());
            }
            checked_equalities
                .as_ref()?
                .denotation(context, proposition)
                .ok()
        };
        let equations = self.linear_equations(&denoted, &values);
        if equations.len() > MAX_EQUATIONS {
            return None;
        }
        if equations.is_empty() {
            return None;
        }
        let mut interner = AtomInterner::default();
        let forms: Vec<Form> = equations
            .iter()
            .map(|equation| {
                let mut form = Form::of(&mut interner, &equation.left)?;
                form.add_term(&mut interner, &equation.right, -1)?;
                Some(form)
            })
            .collect::<Option<_>>()?;
        let basis = build_basis(forms)?;
        if basis.rows.is_empty() {
            return None;
        }
        Some(CachedLinearSystem {
            has_math,
            has_opaque_value_equality,
            values,
            has_equalities,
            checked_equalities,
            has_non_value_equality_subject,
            equality_value_ids,
            equations,
            interner,
            basis,
        })
    }

    /// `goal`, a fixed integer or mathematical equality, from a linear
    /// combination of the equations among the facts. Value equalities among
    /// the facts are substituted into the goal and every equation first, so
    /// an equality of addresses relates the embedded addresses it names.
    pub(in crate::proofs::prove) fn linear_equality(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if !matches!(
            goal,
            Proposition::Equal(..) | Proposition::IntegerMathEqual(..)
        ) {
            return None;
        }
        let (transported, left, right, selected, values) = {
            let system = self.linear_system()?;
            match system.solve_equality(self.context, goal) {
                Some(solution) => solution,
                None if system.has_opaque_value_equality => {
                    let linear_only = self.linear_only_system()?;
                    linear_only.solve_equality(self.context, goal)?
                }
                None => return None,
            }
        };
        let mut used = Vec::with_capacity(selected.len());
        for (equation, coefficient) in &selected {
            used.push((
                equation,
                *coefficient,
                Arc::new(self.linear_premise(equation, &values)?),
            ));
        }
        let forward = self.linear_chain(&left, &right, &used, 1, false)?;
        let backward = self.linear_chain(&right, &left, &used, -1, false)?;
        let proof = match &transported {
            Proposition::Equal(scalar_left, scalar_right) => {
                let assumptions = self.assumptions.len();
                let restated = |proof: ProofNode, left: &ScalarTerm, right: &ScalarTerm| {
                    proof_admission::restate_integer_relation(
                        Proposition::LessOrEqual(left.clone(), right.clone()),
                        proof,
                        assumptions,
                    )
                };
                node(
                    transported.clone(),
                    ProofRule::IntegerOrderAntisymmetry {
                        forward: Arc::new(restated(forward, scalar_left, scalar_right)),
                        backward: Arc::new(restated(backward, scalar_right, scalar_left)),
                    },
                )
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => node(
                transported.clone(),
                ProofRule::IntegerOrderAntisymmetry {
                    forward: Arc::new(forward),
                    backward: Arc::new(backward),
                },
            ),
        };
        if &transported == goal {
            return Some(proof);
        }
        let equalities = values
            .iter()
            .map(|&index| self.compound_order_fact_arc(index))
            .collect();
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(proof),
                equalities,
            },
        ))
    }

    /// `goal`, a fixed integer or mathematical order (`<=` or `<`), when
    /// `left - right` reduces to a non-positive (or negative for `<`) integer
    /// constant modulo a linear combination of the equations among the facts.
    pub(in crate::proofs::prove) fn linear_order(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let strict = match goal {
            Proposition::LessOrEqual(..) | Proposition::IntegerMathLessOrEqual(..) => false,
            Proposition::LessThan(..) | Proposition::IntegerMathLessThan(..) => true,
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return None,
        };
        let Some((transported, left, right, selected, values)) = (|| {
            let system = self.linear_system()?;
            match system.solve_order(self.context, goal, strict) {
                Some(solution) => Some(solution),
                None if system.has_opaque_value_equality => {
                    let linear_only = self.linear_only_system()?;
                    linear_only.solve_order(self.context, goal, strict)
                }
                None => None,
            }
        })() else {
            if !strict {
                if let Proposition::IntegerMathLessOrEqual(goal_left, goal_right) = goal {
                    let candidates: Vec<(usize, IntegerMathTerm, usize)> = self
                        .facts
                        .iter()
                        .enumerate()
                        .filter_map(|(index, fact)| match fact.proposition() {
                            Proposition::IntegerMathLessOrEqual(prem_left, prem_right)
                                if prem_right == goal_right && prem_left != goal_left =>
                            {
                                Some((index, prem_left.clone(), 0))
                            }
                            Proposition::IntegerMathLessOrEqual(prem_left, prem_right)
                                if prem_left == goal_left && prem_right != goal_right =>
                            {
                                Some((index, prem_right.clone(), 1))
                            }
                            Proposition::Truth
                            | Proposition::Falsehood
                            | Proposition::Atom(_)
                            | Proposition::CpuSupports(_)
                            | Proposition::Equal(..)
                            | Proposition::LessThan(..)
                            | Proposition::LessOrEqual(..)
                            | Proposition::IntegerMathEqual(..)
                            | Proposition::IntegerMathLessThan(..)
                            | Proposition::IntegerMathLessOrEqual(..)
                            | Proposition::IeeeFloatComparison { .. }
                            | Proposition::ScalarIeeeFloatComparison { .. }
                            | Proposition::StructuralCaseMembership { .. }
                            | Proposition::Conjunction(_)
                            | Proposition::Disjunction(_)
                            | Proposition::Implication { .. }
                            | Proposition::ContentConservation(_)
                            | Proposition::FloatIntegerConversion(_)
                            | Proposition::IeeeFloatIntegerExact { .. }
                            | Proposition::IntegerIeeeFloatExact { .. }
                            | Proposition::DeclarationIdentity(_)
                            | Proposition::IsMere(_)
                            | Proposition::Squash(_)
                            | Proposition::Boxed(_)
                            | Proposition::Universal { .. }
                            | Proposition::PortWritten { .. }
                            | Proposition::ModelSpecificWritten { .. } => None,
                        })
                        .collect();
                    for (index, prem_term, endpoint) in candidates {
                        let target_term = if endpoint == 0 { goal_left } else { goal_right };
                        let equality_goal = if prem_term <= *target_term {
                            Proposition::IntegerMathEqual(prem_term, target_term.clone())
                        } else {
                            Proposition::IntegerMathEqual(target_term.clone(), prem_term)
                        };
                        if let Some(equality) = self.linear_equality(&equality_goal) {
                            return Some(node(
                                goal.clone(),
                                ProofRule::IntegerOrderSubstitution {
                                    relation: self.facts[index].proof_arc(&self.facts),
                                    equality: Arc::new(equality),
                                    endpoint,
                                },
                            ));
                        }
                    }
                }
                if let Some(proof) = self
                    .linear_order_from_premise(goal)
                    .or_else(|| self.order_against_difference(goal))
                {
                    return Some(proof);
                }
            }
            return self
                .linear_order_from_slack_premise(goal)
                .or_else(|| self.linear_interval_order(goal));
        };
        let mut used = Vec::with_capacity(selected.len());
        for (equation, coefficient) in &selected {
            used.push((
                equation,
                *coefficient,
                Arc::new(self.linear_premise(equation, &values)?),
            ));
        }
        let proof = self.linear_chain(&left, &right, &used, 1, strict)?;
        let proof = match &transported {
            Proposition::LessOrEqual(..) | Proposition::LessThan(..) => {
                proof_admission::restate_integer_relation(
                    transported.clone(),
                    proof,
                    self.assumptions.len(),
                )
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => proof,
        };
        if &transported == goal {
            return Some(proof);
        }
        let equalities = values
            .iter()
            .map(|&index| self.compound_order_fact_arc(index))
            .collect();
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(proof),
                equalities,
            },
        ))
    }

    /// The integer value equalities among the facts that substitute without
    /// a cycle: each defines a subject not yet defined, by a term that does
    /// not reach that subject through the definitions already kept.
    ///
    /// In scalar linear systems, skip replacing a `ScalarTerm::Value` with a
    /// term `Form::of_scalar` cannot expand (such as a layout `Application` or
    /// `StructuralRead`): substituting that opaque term inside `ExactInteger*`
    /// prevents both `Form::of_scalar` and the kernel's `lift_exact_integer_term`
    /// from expanding the arithmetic, while the equality itself still enters
    /// `linear_equations` as a linear equation.
    ///
    /// Two `StructuralRead` terms over the same version, root, type, and path
    /// shape whose runtime index operands are not distinct concrete literals
    /// can become identical once index definitions substitute (`v -> a[next]`,
    /// `next -> pos + 1`, `a[pos + 1] -> v`), so cycle detection treats such
    /// potentially aliasing reads as reaching one another.
    fn acyclic_value_equalities(&self, substitution: Substitution) -> Vec<usize> {
        fn structural_read_may_alias(left: &ScalarTerm, right: &ScalarTerm) -> bool {
            use semantic_vocabulary::ScalarReadProjection;
            let (
                ScalarTerm::StructuralRead {
                    version: left_version,
                    root: left_root,
                    path: left_path,
                    scalar_type: left_type,
                },
                ScalarTerm::StructuralRead {
                    version: right_version,
                    root: right_root,
                    path: right_path,
                    scalar_type: right_type,
                },
            ) = (left, right)
            else {
                return false;
            };
            left_version == right_version
                && left_root == right_root
                && left_type == right_type
                && left_path.len() == right_path.len()
                && left_path
                    .iter()
                    .zip(right_path.iter())
                    .all(|(left_step, right_step)| match (left_step, right_step) {
                        (
                            ScalarReadProjection::Static(left_segment),
                            ScalarReadProjection::Static(right_segment),
                        ) => left_segment == right_segment,
                        (ScalarReadProjection::Referent, ScalarReadProjection::Referent)
                        | (ScalarReadProjection::Extent, ScalarReadProjection::Extent)
                        | (ScalarReadProjection::Alignment, ScalarReadProjection::Alignment) => {
                            true
                        }
                        (
                            ScalarReadProjection::Index(left_index),
                            ScalarReadProjection::Index(right_index),
                        ) => match (left_index.integer_big(), right_index.integer_big()) {
                            (Some((_, left_literal)), Some((_, right_literal))) => {
                                left_literal == right_literal
                            }
                            (Some(_), None) | (None, Some(_)) | (None, None) => true,
                        },
                        (
                            ScalarReadProjection::Static(_),
                            ScalarReadProjection::Index(_)
                            | ScalarReadProjection::Referent
                            | ScalarReadProjection::Extent
                            | ScalarReadProjection::Alignment,
                        )
                        | (
                            ScalarReadProjection::Index(_),
                            ScalarReadProjection::Static(_)
                            | ScalarReadProjection::Referent
                            | ScalarReadProjection::Extent
                            | ScalarReadProjection::Alignment,
                        )
                        | (
                            ScalarReadProjection::Referent,
                            ScalarReadProjection::Static(_)
                            | ScalarReadProjection::Index(_)
                            | ScalarReadProjection::Extent
                            | ScalarReadProjection::Alignment,
                        )
                        | (
                            ScalarReadProjection::Extent,
                            ScalarReadProjection::Static(_)
                            | ScalarReadProjection::Index(_)
                            | ScalarReadProjection::Referent
                            | ScalarReadProjection::Alignment,
                        )
                        | (
                            ScalarReadProjection::Alignment,
                            ScalarReadProjection::Static(_)
                            | ScalarReadProjection::Index(_)
                            | ScalarReadProjection::Referent
                            | ScalarReadProjection::Extent,
                        ) => false,
                    })
        }
        let mut kept = Vec::new();
        let mut definitions: CandidateMap<&ScalarTerm, usize> = CandidateMap::default();
        let mut structural_read_defs: Vec<(&ScalarTerm, usize)> = Vec::new();
        let mut def_uses: Vec<Vec<ScalarTerm>> = Vec::new();
        let mut visited_epoch: Vec<u32> = Vec::new();
        let mut current_epoch: u32 = 0;
        let mut worklist: Vec<usize> = Vec::new();
        for (index, fact) in self.facts.iter().enumerate() {
            let Proposition::Equal(
                subject @ (ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }),
                definition,
            ) = fact.proposition()
            else {
                continue;
            };
            if subject == definition
                || subject.scalar_type().as_integer().is_none()
                || (matches!(subject, ScalarTerm::Value { .. }) && !substitution.admits(definition))
                || definitions.contains_key(subject)
            {
                continue;
            }
            if matches!(
                definition,
                semantic_vocabulary::scalar_integer_literal!()
                    | ScalarTerm::Boolean(_)
                    | ScalarTerm::IeeeFloatLiteral(_)
            ) {
                let def_id = def_uses.len();
                def_uses.push(Vec::new());
                visited_epoch.push(0);
                definitions.insert(subject, def_id);
                if matches!(subject, ScalarTerm::StructuralRead { .. }) {
                    structural_read_defs.push((subject, def_id));
                }
                kept.push(index);
                continue;
            }
            let mut direct = Vec::new();
            definition.visit_terms(|term| {
                if matches!(
                    term,
                    ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }
                ) && !direct.contains(term)
                {
                    direct.push(term.clone());
                }
            });
            if direct.is_empty() {
                let def_id = def_uses.len();
                def_uses.push(direct);
                visited_epoch.push(0);
                definitions.insert(subject, def_id);
                if matches!(subject, ScalarTerm::StructuralRead { .. }) {
                    structural_read_defs.push((subject, def_id));
                }
                kept.push(index);
                continue;
            }
            current_epoch = current_epoch.wrapping_add(1);
            if current_epoch == 0 {
                visited_epoch.fill(0);
                current_epoch = 1;
            }
            worklist.clear();
            let mut reaches_subject = false;
            let enqueue_term =
                |term: &ScalarTerm, visited_epoch: &mut [u32], worklist: &mut Vec<usize>| -> bool {
                    if term == subject || structural_read_may_alias(term, subject) {
                        return true;
                    }
                    if let Some(&dep_id) = definitions.get(term)
                        && visited_epoch[dep_id] != current_epoch
                    {
                        visited_epoch[dep_id] = current_epoch;
                        worklist.push(dep_id);
                    }
                    if matches!(term, ScalarTerm::StructuralRead { .. }) {
                        for &(def_subject, dep_id) in &structural_read_defs {
                            if structural_read_may_alias(def_subject, term)
                                && visited_epoch[dep_id] != current_epoch
                            {
                                visited_epoch[dep_id] = current_epoch;
                                worklist.push(dep_id);
                            }
                        }
                    }
                    false
                };
            for term in &direct {
                if enqueue_term(term, &mut visited_epoch, &mut worklist) {
                    reaches_subject = true;
                    break;
                }
            }
            while !reaches_subject {
                let Some(dep_id) = worklist.pop() else {
                    break;
                };
                for used in &def_uses[dep_id] {
                    if enqueue_term(used, &mut visited_epoch, &mut worklist) {
                        reaches_subject = true;
                        break;
                    }
                }
            }
            if reaches_subject {
                continue;
            }
            let def_id = def_uses.len();
            def_uses.push(direct);
            visited_epoch.push(0);
            definitions.insert(subject, def_id);
            if matches!(subject, ScalarTerm::StructuralRead { .. }) {
                structural_read_defs.push((subject, def_id));
            }
            kept.push(index);
        }
        kept
    }

    /// Every mathematical equation among the facts, and every fixed integer
    /// equality read as one, after substituting the value equalities.
    fn linear_equations<F: Fn(&PropositionContext, &Proposition) -> Option<Proposition>>(
        &self,
        denoted: &F,
        definition_indices: &[usize],
    ) -> Vec<Equation> {
        self.facts
            .iter()
            .enumerate()
            .filter_map(|(fact, premise)| {
                let stated = premise.proposition();
                let lifted;
                let mathematical = match stated {
                    Proposition::IntegerMathEqual(..) => stated,
                    Proposition::Equal(..) => {
                        if definition_indices.binary_search(&fact).is_ok() {
                            return None;
                        }
                        lifted = proof_admission::lift_fixed_integer_relation(stated)?;
                        &lifted
                    }
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => return None,
                };
                let mut denoted_prop = denoted(self.context, mathematical)?;
                match &mut denoted_prop {
                    Proposition::IntegerMathEqual(left, right) if left != right => {
                        let zero = IntegerMathTerm::literal(
                            semantic_vocabulary::IntegerValue::Unsigned(0),
                        );
                        Some(Equation {
                            left: std::mem::replace(left, zero.clone()),
                            right: std::mem::replace(right, zero),
                            fact,
                        })
                    }
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::Equal(..)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => None,
                }
            })
            .collect()
    }

    /// Materialize a premise only after elimination selects it for the proof evidence.
    fn linear_premise(&mut self, equation: &Equation, values: &[usize]) -> Option<ProofNode> {
        let mut proof = self.compound_order_fact(equation.fact);
        if matches!(proof.conclusion, Proposition::Equal(..)) {
            let lifted = proof_admission::lift_fixed_integer_relation(&proof.conclusion)?;
            proof =
                proof_admission::restate_integer_relation(lifted, proof, self.assumptions.len());
        }
        let goal = if equation.left <= equation.right {
            Proposition::IntegerMathEqual(equation.left.clone(), equation.right.clone())
        } else {
            Proposition::IntegerMathEqual(equation.right.clone(), equation.left.clone())
        };
        if goal == proof.conclusion {
            return Some(proof);
        }
        Some(node(
            goal,
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(proof),
                equalities: values
                    .iter()
                    .map(|&index| self.compound_order_fact_arc(index))
                    .collect(),
            },
        ))
    }

    /// `from <= to` (or `from < to` when `strict`) over mathematical integers,
    /// where `from - to` is `sign` times the combination `coefficients` of
    /// `equations` plus a non-positive (or negative) integer residual.
    fn linear_chain(
        &self,
        from: &IntegerMathTerm,
        to: &IntegerMathTerm,
        equations: &[(&Equation, i128, Arc<ProofNode>)],
        sign: i128,
        strict: bool,
    ) -> Option<ProofNode> {
        let order = |left: &IntegerMathTerm, right: &IntegerMathTerm| {
            Proposition::IntegerMathLessOrEqual(left.clone(), right.clone())
        };
        let mut chain = self.closed(order(from, from))?;
        let mut end = from.clone();
        for (equation, coefficient, proof) in equations {
            let uses = coefficient.checked_mul(sign)?;
            // `low <= high` from the equation, oriented so that rewriting
            // `low` to `high` subtracts `low - high` from the endpoint.
            let (low, high, endpoint) = if uses > 0 {
                (&equation.left, &equation.right, 1)
            } else {
                (&equation.right, &equation.left, 0)
            };
            let start = &equation.left;
            let reflexive = self.closed(order(start, start))?;
            let relation = node(
                order(low, high),
                ProofRule::IntegerOrderSubstitution {
                    relation: Arc::new(reflexive),
                    equality: Arc::clone(proof),
                    endpoint,
                },
            );
            // Scale the oriented equation before translating it to the current endpoint.
            let relation = if uses.unsigned_abs() == 1 {
                relation
            } else {
                let factor = literal_term(uses.checked_abs()?)?;
                let nonnegative = self.closed(order(&literal_term(0)?, &factor))?;
                let product = |term: &IntegerMathTerm| {
                    IntegerMathTerm::Multiply(Box::new(factor.clone()), Box::new(term.clone()))
                };
                node(
                    order(&product(low), &product(high)),
                    ProofRule::IntegerMultiplyOrder {
                        nonnegative: Arc::new(nonnegative),
                        relation: Arc::new(relation),
                    },
                )
            };
            let (scaled_low, _) = ends(&relation)?;
            let mut offset_interner = AtomInterner::default();
            let mut offset_form = Form::of(&mut offset_interner, &end)?;
            offset_form.add_term(&mut offset_interner, scaled_low, -1)?;
            let offset = offset_form.term(&offset_interner)?;
            let translated = translate(relation, offset)?;
            let (shifted_low, shifted_high) = ends(&translated)?;
            let regrouped = self.closed(order(&end, shifted_low))?;
            end = shifted_high.clone();
            chain = chain_math(chain_math(chain, regrouped)?, translated)?;
        }
        let closing = if strict {
            self.closed(Proposition::IntegerMathLessThan(end, to.clone()))?
        } else {
            self.closed(order(&end, to))?
        };
        chain_math(chain, closing)
    }

    fn linear_order_premises(&self) -> Option<&CachedLinearOrderPremises> {
        self.linear_order_premises
            .get_or_init(|| self.build_linear_order_premises().map(std::sync::Arc::new))
            .as_deref()
    }

    fn build_linear_order_premises(&self) -> Option<CachedLinearOrderPremises> {
        let mut equation_count = 0usize;
        let mut has_order_candidate = false;
        let is_eligible_scalar = |left: &ScalarTerm, right: &ScalarTerm| {
            left.scalar_type() == right.scalar_type()
                && left
                    .scalar_type()
                    .as_integer()
                    .is_some_and(|integer| integer.is_computational() || integer.is_address())
        };
        for fact in &self.facts {
            match fact.proposition() {
                Proposition::IntegerMathEqual(..) | Proposition::Equal(..) => {
                    equation_count += 1;
                    if equation_count > MAX_EQUATIONS {
                        return None;
                    }
                }
                Proposition::IntegerMathLessOrEqual(..) | Proposition::IntegerMathLessThan(..) => {
                    has_order_candidate = true;
                }
                Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right)
                    if is_eligible_scalar(left, right) =>
                {
                    has_order_candidate = true;
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {}
            }
        }
        if !has_order_candidate {
            return None;
        }
        let equalities = Arc::clone(self.linear_only_equalities()?);
        let mut interner = AtomInterner::default();
        let one = literal_term(1)?;
        let mut premises = Vec::new();
        for index in 0..self.facts.len() {
            let proposition = self.facts[index].proposition();
            let (strict, prem_math, subtract_offset) = match proposition {
                Proposition::LessOrEqual(
                    left,
                    ScalarTerm::ExactIntegerSubtract {
                        scalar_type,
                        left: end,
                        right: offset,
                    },
                ) if scalar_type.is_computational()
                    && left.scalar_type().as_integer() == Some(*scalar_type) =>
                {
                    let Some(left_math) = IntegerMathTerm::embed(left.clone()) else {
                        continue;
                    };
                    let Some(end_math) = IntegerMathTerm::embed(end.as_ref().clone()) else {
                        continue;
                    };
                    let Some(offset_math) = IntegerMathTerm::embed(offset.as_ref().clone()) else {
                        continue;
                    };
                    let shifted = Proposition::IntegerMathLessOrEqual(
                        IntegerMathTerm::Add(Box::new(left_math), Box::new(offset_math.clone())),
                        end_math,
                    );
                    (false, shifted, Some(offset_math))
                }
                Proposition::LessOrEqual(left, right) if is_eligible_scalar(left, right) => {
                    let Some(lifted) = proof_admission::lift_fixed_integer_relation(proposition)
                    else {
                        continue;
                    };
                    (false, lifted, None)
                }
                Proposition::LessThan(left, right) if is_eligible_scalar(left, right) => {
                    let Some(lifted) = proof_admission::lift_fixed_integer_relation(proposition)
                    else {
                        continue;
                    };
                    let Proposition::IntegerMathLessThan(left_math, right_math) = &lifted else {
                        continue;
                    };
                    let discretized = Proposition::IntegerMathLessOrEqual(
                        IntegerMathTerm::Add(Box::new(left_math.clone()), Box::new(one.clone())),
                        right_math.clone(),
                    );
                    (true, discretized, None)
                }
                Proposition::IntegerMathLessOrEqual(..) => (false, proposition.clone(), None),
                Proposition::IntegerMathLessThan(left_math, right_math) => {
                    let discretized = Proposition::IntegerMathLessOrEqual(
                        IntegerMathTerm::Add(Box::new(left_math.clone()), Box::new(one.clone())),
                        right_math.clone(),
                    );
                    (true, discretized, None)
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => continue,
            };
            let Some(prem_den) = equalities.denoted(self.context, &prem_math) else {
                continue;
            };
            let Proposition::IntegerMathLessOrEqual(prem_l, prem_r) = &prem_den else {
                continue;
            };
            let Some(prem_l_form) = Form::of(&mut interner, prem_l) else {
                continue;
            };
            let Some(prem_r_form) = Form::of(&mut interner, prem_r) else {
                continue;
            };
            let mut slack_form = prem_r_form.clone();
            if slack_form.add_scaled_in_place(&prem_l_form, -1).is_none() {
                continue;
            }
            premises.push(CachedOrderPremise {
                index,
                strict,
                prem_math,
                subtract_offset,
                prem_l: prem_l.clone(),
                prem_r: prem_r.clone(),
                prem_den,
                prem_l_form,
                prem_r_form,
                slack_form,
            });
        }
        if premises.is_empty() {
            return None;
        }
        let atom_count = interner.atoms.len();
        let mut pair_offsets = vec![0u32; atom_count + 1];
        let mut pair_count = 0usize;
        for premise in &premises {
            if premise.slack_form.atoms.len() == 2 && premise.slack_form.constant <= 0 {
                let [(a_id, a_coeff), (b_id, b_coeff)] =
                    [premise.slack_form.atoms[0], premise.slack_form.atoms[1]];
                let low = if a_coeff == -1 && b_coeff == 1 {
                    Some(a_id)
                } else if a_coeff == 1 && b_coeff == -1 {
                    Some(b_id)
                } else {
                    None
                };
                if let Some(low) = low {
                    pair_offsets[low.0 as usize + 1] += 1;
                    pair_count += 1;
                }
            }
        }
        for slot in 0..atom_count {
            pair_offsets[slot + 1] += pair_offsets[slot];
        }
        let mut pair_cursor = pair_offsets[..atom_count].to_vec();
        let mut pair_entries = vec![(AtomId(0), 0u32); pair_count];
        for (premise_index, premise) in premises.iter().enumerate() {
            if premise.slack_form.atoms.len() == 2 && premise.slack_form.constant <= 0 {
                let [(a_id, a_coeff), (b_id, b_coeff)] =
                    [premise.slack_form.atoms[0], premise.slack_form.atoms[1]];
                let pair = if a_coeff == -1 && b_coeff == 1 {
                    Some((a_id, b_id))
                } else if a_coeff == 1 && b_coeff == -1 {
                    Some((b_id, a_id))
                } else {
                    None
                };
                if let Some((low, high)) = pair {
                    let write_pos = pair_cursor[low.0 as usize] as usize;
                    pair_cursor[low.0 as usize] += 1;
                    pair_entries[write_pos] = (high, premise_index as u32);
                }
            }
        }
        Some(CachedLinearOrderPremises {
            equalities,
            interner,
            premises,
            pair_offsets,
            pair_entries,
        })
    }

    fn materialize_order_premise(
        &mut self,
        index: usize,
        strict: bool,
        prem_math: &Proposition,
        subtract_offset: Option<&IntegerMathTerm>,
        prem_den: &Proposition,
        values: &[usize],
    ) -> Option<ProofNode> {
        let raw_premise = self.compound_order_fact(index);
        let lifted_premise = match &raw_premise.conclusion {
            Proposition::LessOrEqual(..) | Proposition::LessThan(..) => {
                let lifted = proof_admission::lift_fixed_integer_relation(&raw_premise.conclusion)?;
                proof_admission::restate_integer_relation(
                    lifted,
                    raw_premise,
                    self.assumptions.len(),
                )
            }
            Proposition::IntegerMathLessOrEqual(..) | Proposition::IntegerMathLessThan(..) => {
                raw_premise
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return None,
        };
        let mut prem_math_proof = if strict {
            node(
                prem_math.clone(),
                ProofRule::IntegerOrderDiscreteness {
                    relation: Arc::new(lifted_premise),
                },
            )
        } else {
            lifted_premise
        };
        if let Some(offset_math) = subtract_offset {
            let shifted = translate(prem_math_proof, offset_math.clone())?;
            let (_, shifted_high) = ends(&shifted)?;
            let Proposition::IntegerMathLessOrEqual(_, end_math) = prem_math else {
                return None;
            };
            let into_end = self.closed_math_le(shifted_high, end_math)?;
            prem_math_proof = chain_math(shifted, into_end)?;
        }
        if &prem_math_proof.conclusion == prem_den {
            return Some(prem_math_proof);
        }
        let equalities = values
            .iter()
            .map(|&fact_index| self.compound_order_fact_arc(fact_index))
            .collect();
        Some(node(
            prem_den.clone(),
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(prem_math_proof),
                equalities,
            },
        ))
    }

    /// The premise index already reads `position <= end - count` as
    /// `position + count <= end`. Try the same representation for a goal
    /// like `count <= end - position`, even in the absence of an SSA sum.
    /// Both translations are mathematical. No machine addition is assumed
    /// to fit, and the kernel still checks the original comparison.
    fn order_against_difference(&mut self, goal: &Proposition) -> Option<ProofNode> {
        let lifted;
        let mathematical = match goal {
            Proposition::LessOrEqual(_, ScalarTerm::ExactIntegerSubtract { .. }) => {
                lifted = lift_exact_integer_order(goal)?;
                &lifted
            }
            Proposition::IntegerMathLessOrEqual(..) => goal,
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return None,
        };
        let Proposition::IntegerMathLessOrEqual(left, IntegerMathTerm::Subtract(end, offset)) =
            mathematical
        else {
            return None;
        };
        let shifted = Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::Add(Box::new(left.clone()), offset.clone()),
            end.as_ref().clone(),
        );
        let sum = self.linear_order_from_premise(&shifted)?;
        self.translate_mathematical_order(
            sum,
            IntegerMathTerm::Subtract(Box::new(literal_term(0)?), offset.clone()),
            goal,
        )
    }

    /// Prove `goal` (`a <= b`) from a single order premise `pl <= pr` (or
    /// `pl <= end - off`, read as `pl + off <= end`) when both `pl - a` and
    /// `b - pr` reduce to nonnegative linear combinations of nonnegative atoms
    /// after substituting acyclic value definitions.
    fn linear_order_from_premise(&mut self, goal: &Proposition) -> Option<ProofNode> {
        let is_scalar = matches!(goal, Proposition::LessOrEqual(..));
        if !matches!(
            goal,
            Proposition::LessOrEqual(..) | Proposition::IntegerMathLessOrEqual(..)
        ) {
            return None;
        }
        let (transported_goal, goal_l, goal_r, matches_found, extra_atoms, values) = {
            let cached = self.linear_order_premises()?;
            let transported_goal = cached.equalities.denoted(self.context, goal)?;
            let goal_math = match &transported_goal {
                Proposition::LessOrEqual(left, right)
                    if left.scalar_type() == right.scalar_type()
                        && left
                            .scalar_type()
                            .as_integer()
                            .is_some_and(|ty| ty.is_computational() || ty.is_address()) =>
                {
                    proof_admission::lift_fixed_integer_relation(&transported_goal)?
                }
                Proposition::IntegerMathLessOrEqual(..) => transported_goal.clone(),
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => return None,
            };
            let Proposition::IntegerMathLessOrEqual(goal_l, goal_r) = &goal_math else {
                return None;
            };
            let mut overlay = OverlayInterner::new(&cached.interner);
            let goal_l_form = Form::of(&mut overlay, goal_l)?;
            let goal_r_form = Form::of(&mut overlay, goal_r)?;
            let known_atoms = cached.interner.atoms.len() as u32;
            if goal_l_form
                .atoms
                .iter()
                .any(|&(id, coeff)| id.0 >= known_atoms && coeff > 0)
                || goal_r_form
                    .atoms
                    .iter()
                    .any(|&(id, coeff)| id.0 >= known_atoms && coeff < 0)
            {
                return None;
            }
            let mut matches_found = Vec::new();
            for (premise_index, premise) in cached.premises.iter().enumerate() {
                if premise.strict {
                    continue;
                }
                if !diff_is_nonnegative(&premise.prem_l_form, &goal_l_form)
                    || !diff_is_nonnegative(&goal_r_form, &premise.prem_r_form)
                {
                    continue;
                }
                let mut diff_left = premise.prem_l_form.clone();
                if diff_left.add_scaled_in_place(&goal_l_form, -1).is_none() {
                    continue;
                }
                let mut diff_right = goal_r_form.clone();
                if diff_right
                    .add_scaled_in_place(&premise.prem_r_form, -1)
                    .is_none()
                {
                    continue;
                }
                matches_found.push((premise_index, diff_left, diff_right));
            }
            if matches_found.is_empty() {
                return None;
            }
            (
                transported_goal,
                goal_l.clone(),
                goal_r.clone(),
                matches_found,
                overlay.extra,
                cached.equalities.values.to_vec(),
            )
        };

        for (premise_index, diff_left, diff_right) in matches_found {
            let (index, prem_math, subtract_offset, prem_den, prem_l, prem_r) = {
                let premise = &self.linear_order_premises()?.premises[premise_index];
                (
                    premise.index,
                    premise.prem_math.clone(),
                    premise.subtract_offset.clone(),
                    premise.prem_den.clone(),
                    premise.prem_l.clone(),
                    premise.prem_r.clone(),
                )
            };
            let Some(left_bridge) =
                self.prove_nonneg_form_order(&extra_atoms, &goal_l, &prem_l, &diff_left)
            else {
                continue;
            };
            let Some(right_bridge) =
                self.prove_nonneg_form_order(&extra_atoms, &prem_r, &goal_r, &diff_right)
            else {
                continue;
            };
            let Some(prem_den_proof) = self.materialize_order_premise(
                index,
                false,
                &prem_math,
                subtract_offset.as_ref(),
                &prem_den,
                &values,
            ) else {
                continue;
            };
            let Some(chained) = chain_math(chain_math(left_bridge, prem_den_proof)?, right_bridge)
            else {
                continue;
            };
            let transported_proof = if is_scalar {
                proof_admission::restate_integer_relation(
                    transported_goal.clone(),
                    chained,
                    self.assumptions.len(),
                )
            } else {
                chained
            };
            if &transported_proof.conclusion == goal {
                return Some(transported_proof);
            }
            let equalities = values
                .iter()
                .map(|&fact_index| self.compound_order_fact_arc(fact_index))
                .collect();
            return Some(node(
                goal.clone(),
                ProofRule::ValueEqualityTransport {
                    premise: Arc::new(transported_proof),
                    equalities,
                },
            ));
        }
        None
    }

    fn prove_nonneg_form_order(
        &mut self,
        extra_atoms: &[IntegerMathTerm],
        base: &IntegerMathTerm,
        target: &IntegerMathTerm,
        form: &Form,
    ) -> Option<ProofNode> {
        if form.is_zero() {
            return self.closed_math_le(base, target);
        }
        let zero = literal_term(0)?;
        let mut cur_term = literal_term(form.constant)?;
        let mut nonneg_proof = self.closed_math_le(&zero, &cur_term)?;
        for &(id, coefficient) in &form.atoms {
            if coefficient <= 0 {
                return None;
            }
            let atom = self.resolve_linear_order_atom(extra_atoms, id)?;
            let atom_nonneg = self.nonnegative_math_atom(&atom)?;
            let (scaled, term_nonneg) = if coefficient == 1 {
                (atom, atom_nonneg)
            } else {
                let coeff_lit = literal_term(coefficient)?;
                let coeff_nonneg = self.closed_math_le(&zero, &coeff_lit)?;
                let scaled_prod =
                    IntegerMathTerm::Multiply(Box::new(coeff_lit.clone()), Box::new(atom));
                let mul_zero =
                    IntegerMathTerm::Multiply(Box::new(coeff_lit), Box::new(zero.clone()));
                let step = node(
                    Proposition::IntegerMathLessOrEqual(mul_zero.clone(), scaled_prod.clone()),
                    ProofRule::IntegerMultiplyOrder {
                        nonnegative: Arc::new(coeff_nonneg),
                        relation: Arc::new(atom_nonneg),
                    },
                );
                let into = self.closed_math_le(&zero, &mul_zero)?;
                (scaled_prod, chain_math(into, step)?)
            };
            let shifted = translate(term_nonneg, cur_term.clone())?;
            let (s_lo, s_hi) = ends(&shifted)?;
            let next_term = IntegerMathTerm::Add(Box::new(cur_term.clone()), Box::new(scaled));
            let into = self.closed_math_le(&cur_term, s_lo)?;
            let out = self.closed_math_le(s_hi, &next_term)?;
            let step = chain_math(chain_math(into, shifted)?, out)?;
            nonneg_proof = chain_math(nonneg_proof, step)?;
            cur_term = next_term;
        }
        let shifted = translate(nonneg_proof, base.clone())?;
        let (s_lo, s_hi) = ends(&shifted)?;
        let into = self.closed_math_le(base, s_lo)?;
        let out = self.closed_math_le(s_hi, target)?;
        chain_math(chain_math(into, shifted)?, out)
    }

    /// Fallback slack prover for strict goals (`a < b`) and goals whose slack
    /// differs from an order premise by at most one paired atom difference
    /// (`high - low` where `low <= high`) or one carrier/recorded upper bound
    /// (`U - atom` where `atom <= U`), using strictly non-recursive checks so
    /// unrelated `bound()` searches cannot disturb step budgets or bound slots.
    fn linear_order_from_slack_premise(&mut self, goal: &Proposition) -> Option<ProofNode> {
        if self.in_linear_order_premise {
            return None;
        }
        let (is_scalar, strict) = match goal {
            Proposition::LessOrEqual(..) => (true, false),
            Proposition::LessThan(..) => (true, true),
            Proposition::IntegerMathLessOrEqual(..) => (false, false),
            Proposition::IntegerMathLessThan(..) => (false, true),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return None,
        };
        let (
            transported_goal,
            goal_l,
            goal_l_eff,
            goal_l_eff_form,
            goal_r,
            matches_found,
            extra_atoms,
            values,
        ) = {
            let cached = self.linear_order_premises()?;
            let transported_goal = cached.equalities.denoted(self.context, goal)?;
            let goal_math = match &transported_goal {
                Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right)
                    if left.scalar_type() == right.scalar_type()
                        && left.scalar_type().as_integer().is_some_and(|integer| {
                            integer.is_computational() || integer.is_address()
                        }) =>
                {
                    proof_admission::lift_fixed_integer_relation(&transported_goal)?
                }
                Proposition::IntegerMathLessOrEqual(..) | Proposition::IntegerMathLessThan(..) => {
                    transported_goal.clone()
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => return None,
            };
            let (goal_l, goal_r) = match &goal_math {
                Proposition::IntegerMathLessOrEqual(left, right)
                | Proposition::IntegerMathLessThan(left, right) => (left, right),
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => return None,
            };
            let goal_l_eff = if strict {
                IntegerMathTerm::Add(Box::new(goal_l.clone()), Box::new(literal_term(1)?))
            } else {
                goal_l.clone()
            };
            let mut overlay = OverlayInterner::new(&cached.interner);
            let goal_l_eff_form = Form::of(&mut overlay, &goal_l_eff)?;
            let goal_r_form = Form::of(&mut overlay, goal_r)?;
            let mut goal_slack = goal_r_form;
            goal_slack.add_scaled_in_place(&goal_l_eff_form, -1)?;

            let mut matches_found: Vec<(u8, usize, Form)> = Vec::new();
            for (premise_index, premise) in cached.premises.iter().enumerate() {
                let Some(rank) = classify_slack_delta(&goal_slack, &premise.slack_form) else {
                    continue;
                };
                let mut delta = goal_slack.clone();
                if delta.add_scaled_in_place(&premise.slack_form, -1).is_none() {
                    continue;
                }
                // During refutation, only admit higher-rank slack deltas whose
                // negative terms are already funded by established pairs/bounds
                // so subtraction bounds (`a <= b - c`, `b <= d`) still refute
                // `d < a` without speculative evidence construction.
                if self.refuting && rank > 1 && !self.can_prove_delta_nonneg(&overlay.extra, &delta)
                {
                    continue;
                }
                matches_found.push((rank, premise_index, delta));
            }
            if matches_found.is_empty() {
                return None;
            }
            if matches_found.len() > 1 {
                matches_found.sort_by_key(|&(rank, premise_index, _)| (rank, premise_index));
            }
            (
                transported_goal,
                goal_l.clone(),
                goal_l_eff,
                goal_l_eff_form,
                goal_r.clone(),
                matches_found,
                overlay.extra,
                cached.equalities.values.to_vec(),
            )
        };

        self.in_linear_order_premise = true;
        let result = (|| -> Option<ProofNode> {
            let mut complex_attempts = 0usize;
            for (rank, premise_index, delta) in matches_found {
                if !self.can_prove_delta_nonneg(&extra_atoms, &delta) {
                    continue;
                }
                if rank >= 2 {
                    let complex_limit = if self.refuting { 4 } else { 12 };
                    if complex_attempts >= complex_limit {
                        break;
                    }
                    complex_attempts += 1;
                }
                let (index, prem_strict, prem_math, subtract_offset, prem_den, prem_l, prem_l_form) = {
                    let premise = &self.linear_order_premises()?.premises[premise_index];
                    (
                        premise.index,
                        premise.strict,
                        premise.prem_math.clone(),
                        premise.subtract_offset.clone(),
                        premise.prem_den.clone(),
                        premise.prem_l.clone(),
                        premise.prem_l_form.clone(),
                    )
                };
                let Some(prem_den_proof) = self.materialize_order_premise(
                    index,
                    prem_strict,
                    &prem_math,
                    subtract_offset.as_ref(),
                    &prem_den,
                    &values,
                ) else {
                    continue;
                };
                let shifted_premise = if goal_l_eff_form == prem_l_form {
                    prem_den_proof
                } else {
                    let mut shift_form = goal_l_eff_form.clone();
                    let shift = if shift_form.add_scaled_in_place(&prem_l_form, -1).is_some()
                        && let Some(compact) = self.linear_order_premises().and_then(|cached| {
                            shift_form.term_with_extra(&cached.interner, &extra_atoms)
                        }) {
                        compact
                    } else {
                        IntegerMathTerm::Subtract(Box::new(goal_l_eff.clone()), Box::new(prem_l))
                    };
                    let Some(translated) = translate(prem_den_proof, shift) else {
                        continue;
                    };
                    translated
                };
                let Some((trans_low, trans_high)) = ends(&shifted_premise) else {
                    continue;
                };
                let trans_high = trans_high.clone();
                let prefix = if strict {
                    self.closed_math_lt(&goal_l, trans_low)
                } else {
                    self.closed_math_le(&goal_l, trans_low)
                };
                let Some(prefix) = prefix else {
                    continue;
                };
                let Some(head_chain) = chain_math(prefix, shifted_premise) else {
                    continue;
                };
                let tail_chain = if delta.is_zero() {
                    self.closed_math_le(&trans_high, &goal_r)
                } else {
                    let Some((_delta_term, delta_proof)) =
                        self.prove_delta_nonneg(&extra_atoms, &delta, &values)
                    else {
                        continue;
                    };
                    let Some(delta_shifted) = translate(delta_proof, trans_high.clone()) else {
                        continue;
                    };
                    let Some((delta_low, delta_high)) = ends(&delta_shifted) else {
                        continue;
                    };
                    let Some(into_delta) = self.closed_math_le(&trans_high, delta_low) else {
                        continue;
                    };
                    let Some(out_of_delta) = self.closed_math_le(delta_high, &goal_r) else {
                        continue;
                    };
                    chain_math(chain_math(into_delta, delta_shifted)?, out_of_delta)
                };
                let Some(tail_chain) = tail_chain else {
                    continue;
                };
                let Some(chained) = chain_math(head_chain, tail_chain) else {
                    continue;
                };
                let transported_proof = if is_scalar {
                    proof_admission::restate_integer_relation(
                        transported_goal.clone(),
                        chained,
                        self.assumptions.len(),
                    )
                } else {
                    chained
                };
                if &transported_proof.conclusion == goal {
                    return Some(transported_proof);
                }
                let equalities = values
                    .iter()
                    .map(|&fact_index| self.compound_order_fact_arc(fact_index))
                    .collect();
                return Some(node(
                    goal.clone(),
                    ProofRule::ValueEqualityTransport {
                        premise: Arc::new(transported_proof),
                        equalities,
                    },
                ));
            }
            None
        })();
        self.in_linear_order_premise = false;
        result
    }

    fn resolve_linear_order_atom(
        &self,
        extra_atoms: &[IntegerMathTerm],
        atom_id: AtomId,
    ) -> Option<IntegerMathTerm> {
        let cached = self.linear_order_premises()?;
        let atom_index = atom_id.0 as usize;
        if atom_index < cached.interner.atoms.len() {
            Some(cached.interner.atoms[atom_index].clone())
        } else {
            extra_atoms
                .get(atom_index - cached.interner.atoms.len())
                .cloned()
        }
    }

    fn integer_value_to_i128(value: IntegerValue) -> Option<i128> {
        match value {
            IntegerValue::Signed(signed) => Some(signed),
            IntegerValue::Unsigned(unsigned) => i128::try_from(unsigned).ok(),
        }
    }

    fn carrier_bound_primitive(&self, goal: &Proposition) -> Option<ProofNode> {
        let judgment = PrimitiveJudgment::IntegerCarrierBound;
        decide_primitive(self.context, goal, judgment).ok()?;
        Some(primitive(goal.clone(), judgment))
    }

    fn upper_bound_math_atom(&mut self, atom: &IntegerMathTerm) -> Option<(i128, ProofNode)> {
        match atom {
            IntegerMathTerm::MathValue { source_type, value } => {
                let recorded = if self.bound_search_depth == 0 {
                    self.bound(*value, Direction::Upper)
                } else {
                    self.copy_recorded_bound(*value, Direction::Upper)
                };
                if let Some(bound) = recorded
                    && let Some(compact) = bound.literal.compact()
                    && let Some(limit) = Self::integer_value_to_i128(compact)
                    && let Some(limit_term) = literal_term(limit)
                {
                    let math_goal = Proposition::IntegerMathLessOrEqual(atom.clone(), limit_term);
                    let math_proof = proof_admission::restate_integer_relation(
                        math_goal,
                        bound.proof,
                        self.assumptions.len(),
                    );
                    return Some((limit, math_proof));
                }
                let maximum = source_type.maximum_value()?;
                let limit = Self::integer_value_to_i128(maximum)?;
                let scalar_subject = ScalarTerm::value(*value, ScalarType::Integer(*source_type));
                let scalar_maximum = ScalarTerm::integer(*source_type, maximum).ok()?;
                let scalar_proof = self.carrier_bound_primitive(&Proposition::LessOrEqual(
                    scalar_subject,
                    scalar_maximum,
                ))?;
                let math_goal =
                    Proposition::IntegerMathLessOrEqual(atom.clone(), literal_term(limit)?);
                Some((
                    limit,
                    proof_admission::restate_integer_relation(
                        math_goal,
                        scalar_proof,
                        self.assumptions.len(),
                    ),
                ))
            }
            IntegerMathTerm::Embed(scalar) => {
                let source_type = scalar.scalar_type().as_integer()?;
                if let Some(bound) = self.literal_order_bound(scalar, source_type, Direction::Upper)
                    && let Some(compact) = bound.literal.compact()
                    && let Some(limit) = Self::integer_value_to_i128(compact)
                    && let Some(limit_term) = literal_term(limit)
                {
                    let math_goal = Proposition::IntegerMathLessOrEqual(atom.clone(), limit_term);
                    let math_proof = proof_admission::restate_integer_relation(
                        math_goal,
                        bound.proof,
                        self.assumptions.len(),
                    );
                    return Some((limit, math_proof));
                }
                let maximum = source_type.maximum_value()?;
                let limit = Self::integer_value_to_i128(maximum)?;
                let scalar_maximum = ScalarTerm::integer(source_type, maximum).ok()?;
                let scalar_proof = self.carrier_bound_primitive(&Proposition::LessOrEqual(
                    scalar.as_ref().clone(),
                    scalar_maximum,
                ))?;
                let math_goal =
                    Proposition::IntegerMathLessOrEqual(atom.clone(), literal_term(limit)?);
                Some((
                    limit,
                    proof_admission::restate_integer_relation(
                        math_goal,
                        scalar_proof,
                        self.assumptions.len(),
                    ),
                ))
            }
            IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::Add(..)
            | IntegerMathTerm::Subtract(..)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => None,
        }
    }

    fn lower_bound_math_atom(&mut self, atom: &IntegerMathTerm) -> Option<(i128, ProofNode)> {
        match atom {
            IntegerMathTerm::MathValue { source_type, value } => {
                let recorded = if self.bound_search_depth == 0 {
                    self.bound(*value, Direction::Lower)
                } else {
                    self.copy_recorded_bound(*value, Direction::Lower)
                };
                if let Some(bound) = recorded
                    && let Some(compact) = bound.literal.compact()
                    && let Some(limit) = Self::integer_value_to_i128(compact)
                    && let Some(limit_term) = literal_term(limit)
                {
                    let math_goal = Proposition::IntegerMathLessOrEqual(limit_term, atom.clone());
                    let math_proof = proof_admission::restate_integer_relation(
                        math_goal,
                        bound.proof,
                        self.assumptions.len(),
                    );
                    return Some((limit, math_proof));
                }
                let minimum = source_type.minimum_value()?;
                let limit = Self::integer_value_to_i128(minimum)?;
                let scalar_subject = ScalarTerm::value(*value, ScalarType::Integer(*source_type));
                let scalar_minimum = ScalarTerm::integer(*source_type, minimum).ok()?;
                let scalar_proof = self.carrier_bound_primitive(&Proposition::LessOrEqual(
                    scalar_minimum,
                    scalar_subject,
                ))?;
                let math_goal =
                    Proposition::IntegerMathLessOrEqual(literal_term(limit)?, atom.clone());
                Some((
                    limit,
                    proof_admission::restate_integer_relation(
                        math_goal,
                        scalar_proof,
                        self.assumptions.len(),
                    ),
                ))
            }
            IntegerMathTerm::Embed(scalar) => {
                let source_type = scalar.scalar_type().as_integer()?;
                if let Some(bound) = self.literal_order_bound(scalar, source_type, Direction::Lower)
                    && let Some(compact) = bound.literal.compact()
                    && let Some(limit) = Self::integer_value_to_i128(compact)
                    && let Some(limit_term) = literal_term(limit)
                {
                    let math_goal = Proposition::IntegerMathLessOrEqual(limit_term, atom.clone());
                    let math_proof = proof_admission::restate_integer_relation(
                        math_goal,
                        bound.proof,
                        self.assumptions.len(),
                    );
                    return Some((limit, math_proof));
                }
                let minimum = source_type.minimum_value()?;
                let limit = Self::integer_value_to_i128(minimum)?;
                let scalar_minimum = ScalarTerm::integer(source_type, minimum).ok()?;
                let scalar_proof = self.carrier_bound_primitive(&Proposition::LessOrEqual(
                    scalar_minimum,
                    scalar.as_ref().clone(),
                ))?;
                let math_goal =
                    Proposition::IntegerMathLessOrEqual(literal_term(limit)?, atom.clone());
                Some((
                    limit,
                    proof_admission::restate_integer_relation(
                        math_goal,
                        scalar_proof,
                        self.assumptions.len(),
                    ),
                ))
            }
            IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::Add(..)
            | IntegerMathTerm::Subtract(..)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => None,
        }
    }

    fn nonnegative_math_atom(&mut self, atom: &IntegerMathTerm) -> Option<ProofNode> {
        let zero = literal_term(0)?;
        let goal = Proposition::IntegerMathLessOrEqual(zero.clone(), atom.clone());
        if let Some(proof) = self.closed(goal.clone()) {
            return Some(proof);
        }
        if let Some(index) = self.exact_fact(&goal) {
            return Some(self.facts[index].proof(&self.facts));
        }
        if let Some(proof) = self.by_normalized_integer_fact(&goal) {
            return Some(proof);
        }
        if let Some(proof) = self.premise_order(&goal) {
            return Some(proof);
        }
        if let Some(proof) = self.order_with_carrier_bounds(&goal) {
            return Some(proof);
        }
        if let Some((lower_limit, lower_proof)) = self.lower_bound_math_atom(atom)
            && lower_limit >= 0
        {
            let lower_term = literal_term(lower_limit)?;
            let zero_le_lower = self.closed_math_le(&zero, &lower_term)?;
            return chain_math(zero_le_lower, lower_proof);
        }
        if let Some(proof) = self.carrier_order(&goal) {
            return Some(proof);
        }
        None
    }

    /// Turn a proved mathematical order `low <= high` into `0 <= (high - low)`.
    fn nonneg_difference_from_order(
        &self,
        order_proof: ProofNode,
    ) -> Option<(IntegerMathTerm, ProofNode)> {
        let zero = literal_term(0)?;
        let (low, high) = ends(&order_proof)?;
        let low = low.clone();
        let high = high.clone();
        let negated_low = IntegerMathTerm::Subtract(Box::new(zero.clone()), Box::new(low.clone()));
        let translated = translate(order_proof, negated_low)?;
        let (shifted_low, shifted_high) = ends(&translated)?;
        let diff_term = IntegerMathTerm::Subtract(Box::new(high), Box::new(low));
        let into = self.closed_math_le(&zero, shifted_low)?;
        let out = self.closed_math_le(shifted_high, &diff_term)?;
        let nonneg = chain_math(chain_math(into, translated)?, out)?;
        Some((diff_term, nonneg))
    }

    /// Prove `0 <= (high - low + offset_const)` with `offset_const <= 0` using
    /// normalized order premises, exact facts, or `OrderGraph` — without
    /// recursing into `prove_direct_subgoal`.
    fn prove_atom_pair_slack(
        &mut self,
        low_id: AtomId,
        high_id: AtomId,
        extra_atoms: &[IntegerMathTerm],
        values: &[usize],
    ) -> Option<(i128, IntegerMathTerm, ProofNode)> {
        // First inspect the already-normalized cached order premises so
        // unfolded `Embed(IntegerField / ViewExtent)` atoms match directly.
        let cached_match = {
            let cached = self.linear_order_premises()?;
            cached.find_pair_premise(low_id, high_id)
        };
        if let Some((premise_index, offset_constant)) = cached_match {
            let (index, prem_strict, prem_math, subtract_offset, prem_den) = {
                let premise = &self.linear_order_premises()?.premises[premise_index];
                (
                    premise.index,
                    premise.strict,
                    premise.prem_math.clone(),
                    premise.subtract_offset.clone(),
                    premise.prem_den.clone(),
                )
            };
            let prem_proof = self.materialize_order_premise(
                index,
                prem_strict,
                &prem_math,
                subtract_offset.as_ref(),
                &prem_den,
                values,
            )?;
            let (diff_term, diff_proof) = self.nonneg_difference_from_order(prem_proof)?;
            return Some((offset_constant, diff_term, diff_proof));
        }
        let low_atom = self.resolve_linear_order_atom(extra_atoms, low_id)?;
        let high_atom = self.resolve_linear_order_atom(extra_atoms, high_id)?;
        let relation_goal =
            Proposition::IntegerMathLessOrEqual(low_atom.clone(), high_atom.clone());
        let order_proof = self
            .closed_math_le(&low_atom, &high_atom)
            .or_else(|| {
                self.exact_fact(&relation_goal)
                    .map(|index| self.facts[index].proof(&self.facts))
            })
            .or_else(|| self.by_normalized_integer_fact(&relation_goal))
            .or_else(|| self.premise_order(&relation_goal))
            .or_else(|| self.order_with_carrier_bounds(&relation_goal))
            .or_else(|| {
                let lowered = lower_integer_math_relation(&relation_goal)?;
                let Proposition::LessOrEqual(scalar_low, scalar_high) = &lowered else {
                    return None;
                };
                let index = self.exact_facts.find_less_than(
                    &self.facts,
                    scalar_low,
                    scalar_high,
                    self.activity,
                )?;
                let weakened = weaken_arc(self.facts[index].proof_arc(&self.facts)).ok()?;
                Some(proof_admission::restate_integer_relation(
                    relation_goal.clone(),
                    weakened,
                    self.assumptions.len(),
                ))
            })?;
        let (diff_term, diff_proof) = self.nonneg_difference_from_order(order_proof)?;
        Some((0, diff_term, diff_proof))
    }

    fn append_nonneg_piece(
        &self,
        accumulated: &mut Option<(IntegerMathTerm, ProofNode)>,
        piece_term: IntegerMathTerm,
        piece_proof: ProofNode,
        multiplier: i128,
    ) -> Option<()> {
        if multiplier <= 0 {
            return None;
        }
        let zero = literal_term(0)?;
        let (scaled_term, scaled_proof) = if multiplier == 1 {
            (piece_term, piece_proof)
        } else {
            let factor_literal = literal_term(multiplier)?;
            let factor_nonneg = self.closed_math_le(&zero, &factor_literal)?;
            let scaled_product =
                IntegerMathTerm::Multiply(Box::new(factor_literal.clone()), Box::new(piece_term));
            let zero_product =
                IntegerMathTerm::Multiply(Box::new(factor_literal), Box::new(zero.clone()));
            let multiply_step = node(
                Proposition::IntegerMathLessOrEqual(zero_product.clone(), scaled_product.clone()),
                ProofRule::IntegerMultiplyOrder {
                    nonnegative: Arc::new(factor_nonneg),
                    relation: Arc::new(piece_proof),
                },
            );
            let into = self.closed_math_le(&zero, &zero_product)?;
            (scaled_product, chain_math(into, multiply_step)?)
        };
        let Some((current_term, current_proof)) = accumulated.take() else {
            *accumulated = Some((scaled_term, scaled_proof));
            return Some(());
        };
        let shifted = translate(scaled_proof, current_term.clone())?;
        let (shifted_low, shifted_high) = ends(&shifted)?;
        let next_term = IntegerMathTerm::Add(Box::new(current_term.clone()), Box::new(scaled_term));
        let into = self.closed_math_le(&current_term, shifted_low)?;
        let out = self.closed_math_le(shifted_high, &next_term)?;
        let step = chain_math(chain_math(into, shifted)?, out)?;
        let next_proof = chain_math(current_proof, step)?;
        *accumulated = Some((next_term, next_proof));
        Some(())
    }

    /// Construct `(delta_term, proof)` proving `0 <= delta_term` where the ring
    /// normal form of `delta_term` equals `delta`, discharging paired atom
    /// orders (`low <= high`), upper bounds (`atom <= U`), lower bounds
    /// (`L <= atom`), and nonnegative atoms (`0 <= atom`).
    // This filter only reads established endpoints. Admission still requires
    // an actual derivation for every pair and each residual coefficient.
    fn can_prove_delta_nonneg(&self, extra: &[IntegerMathTerm], delta: &Form) -> bool {
        self.delta_minimum(extra, delta)
            .is_some_and(|minimum| minimum >= 0)
    }
    fn delta_minimum(&self, extra: &[IntegerMathTerm], delta: &Form) -> Option<i128> {
        let cached = self.linear_order_premises()?;
        let mut remaining = delta.constant;
        // classify_slack_delta limits positive coefficients to 32.
        let mut positive = [(AtomId(0), 0i128); 32];
        let mut count = 0;
        for &(atom, coefficient) in &delta.atoms {
            if coefficient > 0 {
                *positive.get_mut(count)? = (atom, coefficient);
                count += 1;
            }
        }
        let endpoint = |atom: AtomId, direction: Direction| {
            let index = atom.0 as usize;
            let atoms = &cached.interner.atoms;
            let term = atoms
                .get(index)
                .or_else(|| extra.get(index.checked_sub(atoms.len())?))?;
            let (kind, value) = if let IntegerMathTerm::MathValue { source_type, value } = term {
                (*source_type, Some(*value))
            } else if let IntegerMathTerm::Embed(scalar) = term {
                let value = if let ScalarTerm::Value { id, .. } = scalar.as_ref() {
                    Some(*id)
                } else {
                    None
                };
                (scalar.scalar_type().as_integer()?, value)
            } else {
                return None;
            };
            let literal = value
                .and_then(|id| self.recorded_literal(id, direction))
                .or_else(|| match direction {
                    Direction::Upper => kind.maximum_value(),
                    Direction::Lower => kind.minimum_value(),
                })?;
            Self::integer_value_to_i128(literal)
        };
        for &(low, coefficient) in &delta.atoms {
            if coefficient >= 0 {
                continue;
            }
            let mut needed = coefficient.checked_neg()?;
            for (high, available) in &mut positive[..count] {
                if needed == 0 {
                    break;
                }
                if *available == 0 {
                    continue;
                }
                if let Some((_, pair_constant)) = cached.find_pair_premise(low, *high) {
                    let amount = needed.min(*available);
                    needed -= amount;
                    *available -= amount;
                    remaining = remaining.checked_sub(amount.checked_mul(pair_constant)?)?;
                }
            }
            if needed > 0 {
                remaining =
                    remaining.checked_sub(needed.checked_mul(endpoint(low, Direction::Upper)?)?)?;
            }
        }
        for &(high, amount) in &positive[..count] {
            if amount > 0 {
                remaining = remaining
                    .checked_add(amount.checked_mul(endpoint(high, Direction::Lower)?)?)?;
            }
        }
        Some(remaining)
    }
    fn prove_delta_nonneg(
        &mut self,
        extra_atoms: &[IntegerMathTerm],
        delta: &Form,
        values: &[usize],
    ) -> Option<(IntegerMathTerm, ProofNode)> {
        let zero = literal_term(0)?;
        let mut negative_terms: Vec<(AtomId, i128)> = Vec::new();
        let mut positive_terms: Vec<(AtomId, i128)> = Vec::new();
        for &(atom_id, coefficient) in &delta.atoms {
            if coefficient < 0 {
                negative_terms.push((atom_id, coefficient.checked_neg()?));
            } else if coefficient > 0 {
                positive_terms.push((atom_id, coefficient));
            }
        }
        let mut remaining_constant = delta.constant;
        let mut accumulated: Option<(IntegerMathTerm, ProofNode)> = None;

        // 1. Pair negative atoms with positive atoms via known `low <= high` orders.
        for &(low_id, mut low_remaining) in &negative_terms {
            if low_remaining == 0 {
                continue;
            }
            for &mut (high_id, ref mut high_remaining) in &mut positive_terms {
                if low_remaining == 0 {
                    break;
                }
                if *high_remaining == 0 {
                    continue;
                }
                if let Some((offset_constant, piece_term, piece_proof)) =
                    self.prove_atom_pair_slack(low_id, high_id, extra_atoms, values)
                {
                    let paired_count = low_remaining.min(*high_remaining);
                    self.append_nonneg_piece(
                        &mut accumulated,
                        piece_term,
                        piece_proof,
                        paired_count,
                    )?;
                    low_remaining -= paired_count;
                    *high_remaining -= paired_count;
                    remaining_constant = remaining_constant
                        .checked_sub(paired_count.checked_mul(offset_constant)?)?;
                }
            }
            // 2. Discharge any still-unpaired negative atom via an upper bound `atom <= U`.
            if low_remaining > 0 {
                let neg_atom = self.resolve_linear_order_atom(extra_atoms, low_id)?;
                let (upper_limit, upper_proof) = self.upper_bound_math_atom(&neg_atom)?;
                let (piece_term, piece_proof) = self.nonneg_difference_from_order(upper_proof)?;
                self.append_nonneg_piece(&mut accumulated, piece_term, piece_proof, low_remaining)?;
                remaining_constant =
                    remaining_constant.checked_sub(low_remaining.checked_mul(upper_limit)?)?;
            }
        }

        // 3. Discharge remaining positive atoms via lower bounds (if constant < 0) or `>= 0`.
        for &(high_id, high_remaining) in &positive_terms {
            if high_remaining == 0 {
                continue;
            }
            let pos_atom = self.resolve_linear_order_atom(extra_atoms, high_id)?;
            if remaining_constant < 0
                && let Some((lower_limit, lower_proof)) = self.lower_bound_math_atom(&pos_atom)
                && lower_limit > 0
            {
                let (piece_term, piece_proof) = self.nonneg_difference_from_order(lower_proof)?;
                self.append_nonneg_piece(
                    &mut accumulated,
                    piece_term,
                    piece_proof,
                    high_remaining,
                )?;
                remaining_constant =
                    remaining_constant.checked_add(high_remaining.checked_mul(lower_limit)?)?;
                continue;
            }
            let atom_nonneg = self.nonnegative_math_atom(&pos_atom)?;
            self.append_nonneg_piece(&mut accumulated, pos_atom, atom_nonneg, high_remaining)?;
        }

        // 4. Residual constant must be nonnegative.
        if remaining_constant < 0 {
            return None;
        }
        if remaining_constant > 0 || accumulated.is_none() {
            let constant_term = literal_term(remaining_constant)?;
            let constant_proof = self.closed_math_le(&zero, &constant_term)?;
            self.append_nonneg_piece(&mut accumulated, constant_term, constant_proof, 1)?;
        }
        accumulated
    }

    /// Prove an integer order (`a <= b` or `a < b`) when eliminating an atom
    /// through a linear equation leaves a residual whose interval bounds prove
    /// `scale * a < scale * (b + 1)` (for `<=`) or `scale * a < scale * b`
    /// (for `<`), discharging `scale > 1` constructively via
    /// `StructuralCaseExhaustion` + `IntegerMultiplyOrder` + `DisjunctionElimination`.
    fn linear_interval_order(&mut self, goal: &Proposition) -> Option<ProofNode> {
        if self.in_linear_order_premise || self.floor_only() {
            return None;
        }
        let (is_scalar, strict) = match goal {
            Proposition::LessOrEqual(..) => (true, false),
            Proposition::LessThan(..) => (true, true),
            Proposition::IntegerMathLessOrEqual(..) => (false, false),
            Proposition::IntegerMathLessThan(..) => (false, true),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return None,
        };
        self.in_linear_order_premise = true;
        let result = self.linear_interval_order_inner(goal, is_scalar, strict);
        self.in_linear_order_premise = false;
        result
    }

    fn linear_interval_order_inner(
        &mut self,
        goal: &Proposition,
        is_scalar: bool,
        strict: bool,
    ) -> Option<ProofNode> {
        fn scalar_from_math_endpoint(
            term: &IntegerMathTerm,
            preferred_type: Option<IntegerType>,
        ) -> Option<(IntegerType, ScalarTerm)> {
            match term {
                IntegerMathTerm::MathValue { source_type, value } => Some((
                    *source_type,
                    ScalarTerm::value(*value, ScalarType::Integer(*source_type)),
                )),
                IntegerMathTerm::Embed(scalar) => {
                    let integer_type = scalar.scalar_type().as_integer()?;
                    Some((integer_type, scalar.as_ref().clone()))
                }
                IntegerMathTerm::IntegerLiteral(literal) => {
                    let integer_type = preferred_type?;
                    let numeric = literal_value(*literal)?;
                    let scalar_value = match integer_type.sign() {
                        semantic_vocabulary::IntegerSign::Unsigned => {
                            IntegerValue::Unsigned(u128::try_from(numeric).ok()?)
                        }
                        semantic_vocabulary::IntegerSign::Signed => IntegerValue::Signed(numeric),
                    };
                    let scalar = ScalarTerm::integer(integer_type, scalar_value).ok()?;
                    Some((integer_type, scalar))
                }
                IntegerMathTerm::Add(..)
                | IntegerMathTerm::Subtract(..)
                | IntegerMathTerm::Multiply(..)
                | IntegerMathTerm::ShiftLeft { .. }
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..) => None,
            }
        }

        struct CandidateElimination {
            equation: Equation,
            scale: i128,
            equation_multiplier: i128,
            residual_constant: i128,
            residual_atoms: Vec<(IntegerMathTerm, i128)>,
        }

        let (transported, left_math, right_math, scalar_endpoints, values, candidates) = {
            let system = self.linear_system()?;
            if system.equations.is_empty() {
                return None;
            }
            let transported = system.denoted(self.context, goal)?;
            let (left_math, right_math, scalar_endpoints) = match &transported {
                Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right)
                    if left.scalar_type() == right.scalar_type()
                        && left.scalar_type().as_integer().is_some_and(|integer| {
                            integer.is_computational() || integer.is_address()
                        }) =>
                {
                    let integer_type = left.scalar_type().as_integer()?;
                    (
                        IntegerMathTerm::embed(left.clone())?,
                        IntegerMathTerm::embed(right.clone())?,
                        Some((integer_type, left.clone(), right.clone())),
                    )
                }
                Proposition::IntegerMathLessOrEqual(left, right)
                | Proposition::IntegerMathLessThan(left, right) => {
                    let scalar_endpoints = match (
                        scalar_from_math_endpoint(left, None),
                        scalar_from_math_endpoint(right, None),
                    ) {
                        (Some((left_type, left_scalar)), Some((right_type, right_scalar)))
                            if left_type == right_type =>
                        {
                            Some((left_type, left_scalar, right_scalar))
                        }
                        (Some((left_type, left_scalar)), None) => {
                            scalar_from_math_endpoint(right, Some(left_type))
                                .map(|(_, right_scalar)| (left_type, left_scalar, right_scalar))
                        }
                        (None, Some((right_type, right_scalar))) => {
                            scalar_from_math_endpoint(left, Some(right_type))
                                .map(|(_, left_scalar)| (right_type, left_scalar, right_scalar))
                        }
                        _ => None,
                    };
                    (left.clone(), right.clone(), scalar_endpoints)
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => return None,
            };
            let mut goal_slack = system.difference_form(&right_math, &left_math)?;
            if strict {
                goal_slack.constant = goal_slack.constant.checked_sub(1)?;
            }
            if goal_slack.atoms.is_empty() {
                return None;
            }
            let mut candidates = Vec::new();
            for equation in &system.equations {
                let Some(equation_form) = system.difference_form(&equation.left, &equation.right)
                else {
                    continue;
                };
                if equation_form.atoms.is_empty() {
                    continue;
                }
                for &(shared_atom, goal_coeff) in &goal_slack.atoms {
                    let Some(equation_coeff) = equation_form.get(shared_atom) else {
                        continue;
                    };
                    let (mut gcd_left, mut gcd_right) =
                        (goal_coeff.unsigned_abs(), equation_coeff.unsigned_abs());
                    while gcd_right != 0 {
                        (gcd_left, gcd_right) = (gcd_right, gcd_left % gcd_right);
                    }
                    let Ok(divisor) = i128::try_from(gcd_left) else {
                        continue;
                    };
                    let Some(scale) = equation_coeff
                        .unsigned_abs()
                        .checked_div(gcd_left)
                        .and_then(|value| i128::try_from(value).ok())
                    else {
                        continue;
                    };
                    if scale < 1 || (scale > 1 && scalar_endpoints.is_none()) {
                        continue;
                    }
                    let Some(equation_multiplier) = goal_coeff
                        .checked_div(divisor)
                        .and_then(|quotient| quotient.checked_neg())
                        .and_then(|negated| negated.checked_mul(equation_coeff.signum()))
                    else {
                        continue;
                    };
                    let mut residual = goal_slack.clone();
                    if residual.scale_in_place(scale).is_none()
                        || residual
                            .add_scaled_in_place(&equation_form, equation_multiplier)
                            .is_none()
                    {
                        continue;
                    }
                    let Some(slack_constant) = residual.constant.checked_add(scale - 1) else {
                        continue;
                    };
                    residual.constant = slack_constant;
                    if residual.atoms.len() > 8 {
                        continue;
                    }
                    let residual_atoms = residual
                        .atoms
                        .iter()
                        .map(|&(atom_id, coeff)| (system.interner.term(atom_id).clone(), coeff))
                        .collect();
                    candidates.push(CandidateElimination {
                        equation: equation.clone(),
                        scale,
                        equation_multiplier,
                        residual_constant: residual.constant,
                        residual_atoms,
                    });
                    if candidates.len() >= 16 {
                        break;
                    }
                }
                if candidates.len() >= 16 {
                    break;
                }
            }
            if candidates.is_empty() {
                return None;
            }
            (
                transported,
                left_math,
                right_math,
                scalar_endpoints,
                system.values.clone(),
                candidates,
            )
        };

        let zero = literal_term(0)?;
        let one = literal_term(1)?;
        for candidate in candidates {
            let mut remaining_constant = candidate.residual_constant;
            let mut accumulated: Option<(IntegerMathTerm, ProofNode)> = None;
            let mut funded = true;
            for (atom, coeff) in &candidate.residual_atoms {
                if *coeff > 0 {
                    let Some((lower_limit, lower_proof)) = self.lower_bound_math_atom(atom) else {
                        funded = false;
                        break;
                    };
                    let Some(scaled_limit) = coeff.checked_mul(lower_limit) else {
                        funded = false;
                        break;
                    };
                    let Some(updated_constant) = remaining_constant.checked_add(scaled_limit)
                    else {
                        funded = false;
                        break;
                    };
                    remaining_constant = updated_constant;
                    let Some((piece_term, piece_proof)) =
                        self.nonneg_difference_from_order(lower_proof)
                    else {
                        funded = false;
                        break;
                    };
                    if self
                        .append_nonneg_piece(&mut accumulated, piece_term, piece_proof, *coeff)
                        .is_none()
                    {
                        funded = false;
                        break;
                    }
                } else if *coeff < 0 {
                    let Some(magnitude) = coeff.checked_neg() else {
                        funded = false;
                        break;
                    };
                    let Some((upper_limit, upper_proof)) = self.upper_bound_math_atom(atom) else {
                        funded = false;
                        break;
                    };
                    let Some(scaled_limit) = magnitude.checked_mul(upper_limit) else {
                        funded = false;
                        break;
                    };
                    let Some(updated_constant) = remaining_constant.checked_sub(scaled_limit)
                    else {
                        funded = false;
                        break;
                    };
                    remaining_constant = updated_constant;
                    let Some((piece_term, piece_proof)) =
                        self.nonneg_difference_from_order(upper_proof)
                    else {
                        funded = false;
                        break;
                    };
                    if self
                        .append_nonneg_piece(&mut accumulated, piece_term, piece_proof, magnitude)
                        .is_none()
                    {
                        funded = false;
                        break;
                    }
                }
            }
            if !funded || remaining_constant < 0 {
                continue;
            }
            if remaining_constant > 0 || accumulated.is_none() {
                let Some(constant_term) = literal_term(remaining_constant) else {
                    continue;
                };
                let Some(constant_proof) = self.closed_math_le(&zero, &constant_term) else {
                    continue;
                };
                if self
                    .append_nonneg_piece(&mut accumulated, constant_term, constant_proof, 1)
                    .is_none()
                {
                    continue;
                }
            }
            let Some((_, nonneg_proof)) = accumulated else {
                continue;
            };
            let Some(scale_term) = literal_term(candidate.scale) else {
                continue;
            };
            let scaled_left = if candidate.scale == 1 {
                left_math.clone()
            } else {
                IntegerMathTerm::Multiply(Box::new(scale_term.clone()), Box::new(left_math.clone()))
            };
            let Some(translated_nonneg) = translate(nonneg_proof, scaled_left.clone()) else {
                continue;
            };
            let Some((shifted_low, shifted_high)) = ends(&translated_nonneg) else {
                continue;
            };
            let shifted_high = shifted_high.clone();
            let Some(into_shifted) = self.closed_math_le(&scaled_left, shifted_low) else {
                continue;
            };
            let Some(left_to_shifted) = chain_math(into_shifted, translated_nonneg) else {
                continue;
            };
            let Some(equation_proof) = self.linear_premise(&candidate.equation, &values) else {
                continue;
            };
            let used = [(
                &candidate.equation,
                candidate.equation_multiplier,
                Arc::new(equation_proof),
            )];
            let target_right = if candidate.scale == 1 {
                right_math.clone()
            } else if strict {
                IntegerMathTerm::Multiply(
                    Box::new(scale_term.clone()),
                    Box::new(right_math.clone()),
                )
            } else {
                let right_plus_one =
                    IntegerMathTerm::Add(Box::new(right_math.clone()), Box::new(one.clone()));
                IntegerMathTerm::Multiply(Box::new(scale_term.clone()), Box::new(right_plus_one))
            };
            let closing_strict = strict || candidate.scale > 1;
            let Some(shifted_to_target) =
                self.linear_chain(&shifted_high, &target_right, &used, 1, closing_strict)
            else {
                continue;
            };
            let Some(scaled_proof) = chain_math(left_to_shifted, shifted_to_target) else {
                continue;
            };

            let transported_proof = if candidate.scale == 1 {
                if is_scalar {
                    proof_admission::restate_integer_relation(
                        transported.clone(),
                        scaled_proof,
                        self.assumptions.len(),
                    )
                } else {
                    scaled_proof
                }
            } else {
                let Some((integer_type, scalar_left, scalar_right)) = scalar_endpoints.as_ref()
                else {
                    continue;
                };
                let scaled_assumption_index = self.assumptions.len();
                let branch_assumption_index = scaled_assumption_index + 1;
                let Some(scale_nonneg) = self.closed_math_le(&zero, &scale_term) else {
                    continue;
                };
                let comparison = if strict {
                    let Ok(term) = ScalarTerm::integer_less_than(
                        *integer_type,
                        scalar_left.clone(),
                        scalar_right.clone(),
                    ) else {
                        continue;
                    };
                    term
                } else {
                    let Ok(term) = ScalarTerm::integer_less_than(
                        *integer_type,
                        scalar_right.clone(),
                        scalar_left.clone(),
                    ) else {
                        continue;
                    };
                    term
                };
                let false_case = Proposition::Equal(comparison.clone(), ScalarTerm::Boolean(false));
                let true_case = Proposition::Equal(comparison, ScalarTerm::Boolean(true));
                let scalar_goal = if strict {
                    Proposition::LessThan(scalar_left.clone(), scalar_right.clone())
                } else {
                    Proposition::LessOrEqual(scalar_left.clone(), scalar_right.clone())
                };
                let (direct_case, contra_case) = if strict {
                    (&true_case, &false_case)
                } else {
                    (&false_case, &true_case)
                };
                let direct_assumption = node(
                    direct_case.clone(),
                    ProofRule::Assumption {
                        index: branch_assumption_index,
                    },
                );
                let direct_scalar = node(
                    scalar_goal,
                    ProofRule::PredicateDenotation {
                        premise: Arc::new(direct_assumption),
                    },
                );
                let direct_branch = if is_scalar {
                    direct_scalar
                } else {
                    proof_admission::restate_integer_relation(
                        transported.clone(),
                        direct_scalar,
                        branch_assumption_index + 1,
                    )
                };
                let contra_assumption = node(
                    contra_case.clone(),
                    ProofRule::Assumption {
                        index: branch_assumption_index,
                    },
                );
                let scaled_contra_le = if strict {
                    let right_le_left_scalar = node(
                        Proposition::LessOrEqual(scalar_right.clone(), scalar_left.clone()),
                        ProofRule::PredicateDenotation {
                            premise: Arc::new(contra_assumption),
                        },
                    );
                    let right_le_left_math = proof_admission::restate_integer_relation(
                        Proposition::IntegerMathLessOrEqual(right_math.clone(), left_math.clone()),
                        right_le_left_scalar,
                        branch_assumption_index + 1,
                    );
                    node(
                        Proposition::IntegerMathLessOrEqual(
                            target_right.clone(),
                            scaled_left.clone(),
                        ),
                        ProofRule::IntegerMultiplyOrder {
                            nonnegative: Arc::new(scale_nonneg),
                            relation: Arc::new(right_le_left_math),
                        },
                    )
                } else {
                    let right_lt_left_scalar = node(
                        Proposition::LessThan(scalar_right.clone(), scalar_left.clone()),
                        ProofRule::PredicateDenotation {
                            premise: Arc::new(contra_assumption),
                        },
                    );
                    let right_lt_left_math = proof_admission::restate_integer_relation(
                        Proposition::IntegerMathLessThan(right_math.clone(), left_math.clone()),
                        right_lt_left_scalar,
                        branch_assumption_index + 1,
                    );
                    let right_plus_one =
                        IntegerMathTerm::Add(Box::new(right_math.clone()), Box::new(one.clone()));
                    let right_plus_one_le_left = node(
                        Proposition::IntegerMathLessOrEqual(right_plus_one, left_math.clone()),
                        ProofRule::IntegerOrderDiscreteness {
                            relation: Arc::new(right_lt_left_math),
                        },
                    );
                    node(
                        Proposition::IntegerMathLessOrEqual(
                            target_right.clone(),
                            scaled_left.clone(),
                        ),
                        ProofRule::IntegerMultiplyOrder {
                            nonnegative: Arc::new(scale_nonneg),
                            relation: Arc::new(right_plus_one_le_left),
                        },
                    )
                };
                let scaled_assumption = node(
                    scaled_proof.conclusion.clone(),
                    ProofRule::Assumption {
                        index: scaled_assumption_index,
                    },
                );
                let Some(strict_cycle) = chain_math(scaled_contra_le, scaled_assumption) else {
                    continue;
                };
                let target_plus_one =
                    IntegerMathTerm::Add(Box::new(target_right.clone()), Box::new(one.clone()));
                let discrete_cycle = node(
                    Proposition::IntegerMathLessOrEqual(target_plus_one, target_right.clone()),
                    ProofRule::IntegerOrderDiscreteness {
                        relation: Arc::new(strict_cycle),
                    },
                );
                let negated_target =
                    IntegerMathTerm::Subtract(Box::new(zero.clone()), Box::new(target_right));
                let Some(shifted_cycle) = translate(discrete_cycle, negated_target) else {
                    continue;
                };
                let Some((cycle_low, cycle_high)) = ends(&shifted_cycle) else {
                    continue;
                };
                let Some(one_to_low) = self.closed_math_le(&one, cycle_low) else {
                    continue;
                };
                let Some(high_to_zero) = self.closed_math_le(cycle_high, &zero) else {
                    continue;
                };
                let Some(false_relation) =
                    chain_math(chain_math(one_to_low, shifted_cycle)?, high_to_zero)
                else {
                    continue;
                };
                let Some(negation) = self.closed(Proposition::Implication {
                    premise: Box::new(false_relation.conclusion.clone()),
                    conclusion: Box::new(Proposition::Falsehood),
                }) else {
                    continue;
                };
                let absurd = node(
                    Proposition::Falsehood,
                    ProofRule::ImplicationElimination {
                        implication: Arc::new(negation),
                        premise: Arc::new(false_relation),
                    },
                );
                let contra_branch = ex_falso(absurd, &transported);
                let branches = if strict {
                    vec![Arc::new(contra_branch), Arc::new(direct_branch)]
                } else {
                    vec![Arc::new(direct_branch), Arc::new(contra_branch)]
                };
                let cases = node(
                    Proposition::Disjunction(vec![false_case, true_case]),
                    ProofRule::StructuralCaseExhaustion,
                );
                let implication_body = node(
                    transported.clone(),
                    ProofRule::DisjunctionElimination {
                        disjunction: Arc::new(cases),
                        branches,
                    },
                );
                let implication = node(
                    Proposition::Implication {
                        premise: Box::new(scaled_proof.conclusion.clone()),
                        conclusion: Box::new(transported.clone()),
                    },
                    ProofRule::ImplicationIntroduction {
                        body: Arc::new(implication_body),
                    },
                );
                node(
                    transported.clone(),
                    ProofRule::ImplicationElimination {
                        implication: Arc::new(implication),
                        premise: Arc::new(scaled_proof),
                    },
                )
            };

            if &transported_proof.conclusion == goal {
                return Some(transported_proof);
            }
            let equalities = values
                .iter()
                .map(|&fact_index| self.compound_order_fact_arc(fact_index))
                .collect();
            return Some(node(
                goal.clone(),
                ProofRule::ValueEqualityTransport {
                    premise: Arc::new(transported_proof),
                    equalities,
                },
            ));
        }
        None
    }
}

/// Zero-allocation classifier for `delta = goal_slack - premise_slack`.
/// Returns a priority rank (lower is cheaper/tighter) or `None` when the
/// residual has too many atoms or is a purely negative constant.
fn classify_slack_delta(goal_slack: &Form, premise_slack: &Form) -> Option<u8> {
    let constant = goal_slack.constant.checked_sub(premise_slack.constant)?;
    let (mut left_index, mut right_index) = (0usize, 0usize);
    let mut shared_atoms = 0;
    let (mut neg_count, mut pos_count) = (0usize, 0usize);
    while left_index < goal_slack.atoms.len() && right_index < premise_slack.atoms.len() {
        let (goal_atom, goal_coeff) = goal_slack.atoms[left_index];
        let (prem_atom, prem_coeff) = premise_slack.atoms[right_index];
        let diff = match goal_atom.cmp(&prem_atom) {
            Ordering::Less => {
                left_index += 1;
                goal_coeff
            }
            Ordering::Greater => {
                right_index += 1;
                prem_coeff.checked_neg()?
            }
            Ordering::Equal => {
                left_index += 1;
                right_index += 1;
                shared_atoms += usize::from(goal_coeff.signum() == prem_coeff.signum());
                goal_coeff.checked_sub(prem_coeff)?
            }
        };
        if diff < 0 {
            neg_count += 1;
            if neg_count > 4 {
                return None;
            }
        } else if diff > 0 {
            pos_count += 1;
            if pos_count > 32 {
                return None;
            }
        }
    }
    for &(_, goal_coeff) in &goal_slack.atoms[left_index..] {
        if goal_coeff < 0 {
            neg_count += 1;
            if neg_count > 4 {
                return None;
            }
        } else if goal_coeff > 0 {
            pos_count += 1;
            if pos_count > 32 {
                return None;
            }
        }
    }
    for &(_, prem_coeff) in &premise_slack.atoms[right_index..] {
        let diff = prem_coeff.checked_neg()?;
        if diff < 0 {
            neg_count += 1;
            if neg_count > 4 {
                return None;
            }
        } else if diff > 0 {
            pos_count += 1;
            if pos_count > 32 {
                return None;
            }
        }
    }
    if neg_count == 0 && pos_count == 0 {
        return (constant >= 0).then_some(0);
    }
    if neg_count == 0 && constant >= 0 {
        return Some(1);
    }
    if shared_atoms == 0 && !goal_slack.atoms.is_empty() && !premise_slack.atoms.is_empty() {
        return None;
    }
    if neg_count == 1 && pos_count == 0 {
        return Some(2);
    }
    if neg_count == 1 && pos_count == 1 {
        return Some(3);
    }
    if neg_count <= 2 && pos_count <= 2 {
        return Some(4);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slack_rejects_unrelated_orders_and_unfunded_deltas() {
        let form = |low, high| Form {
            atoms: vec![(AtomId(low), -1), (AtomId(high), 1)],
            constant: 0,
        };
        assert_eq!(classify_slack_delta(&form(0, 1), &form(0, 2)), Some(3));
        assert_eq!(classify_slack_delta(&form(0, 1), &form(2, 3)), None);
        assert_eq!(classify_slack_delta(&form(0, 1), &form(1, 2)), None);
        let integer = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8).unwrap();
        let scalar = ScalarType::Integer(integer);
        let (values, context) = crate::proofs::prove::tests::parameter_fixture(scalar, 2);
        let term = |index| ScalarTerm::value(ValueId::new(index).unwrap(), scalar);
        let assumptions = [Proposition::LessThan(term(1), term(2))];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
        let cached = prover.linear_order_premises().unwrap();
        let mut delta = cached.premises[0].slack_form.clone();
        assert!(prover.can_prove_delta_nonneg(&[], &delta));
        delta.constant -= 1;
        assert!(!prover.can_prove_delta_nonneg(&[], &delta));
        assert_eq!(prover.activity.bound_proof_evidence_copies, 0);
    }

    #[test]
    fn refutation_admits_funded_subtraction_order_and_fails_closed_when_unfunded() {
        let unsigned_type =
            IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).unwrap();
        let unsigned_scalar = ScalarType::Integer(unsigned_type);
        let (values, context) = crate::proofs::prove::tests::parameter_fixture(unsigned_scalar, 4);
        let term = |index| ScalarTerm::value(ValueId::new(index).unwrap(), unsigned_scalar);
        let subtracted = ScalarTerm::ExactIntegerSubtract {
            scalar_type: unsigned_type,
            left: Box::new(term(2)),
            right: Box::new(term(3)),
        };
        let target = Proposition::LessOrEqual(term(1), term(4));

        // Positive: `c <= b && a <= b - c && b <= d` funds the rank-4 delta
        // `d - b + c >= 0`, so `linear_order` proves `a <= d` even while refuting.
        let positive_assumptions = [
            Proposition::LessOrEqual(term(3), term(2)),
            Proposition::LessOrEqual(term(1), subtracted.clone()),
            Proposition::LessOrEqual(term(2), term(4)),
        ];
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &positive_assumptions, &[], &values, &mut activity);
        prover.refuting = true;
        let proof = prover
            .linear_order(&target)
            .expect("funded rank-4 subtraction bound must prove a <= d during refutation");
        proof_admission::accept_proof_evidence(
            &context,
            &target,
            &positive_assumptions,
            &[],
            &proof,
        )
        .expect("kernel must admit funded subtraction order proof");

        // Fail-closed negative twin: dropping `b <= d` leaves `-b` unfunded.
        let unfunded_assumptions = [
            Proposition::LessOrEqual(term(3), term(2)),
            Proposition::LessOrEqual(term(1), subtracted),
        ];
        let mut neg_activity = ProofSearchActivity::default();
        let mut neg_prover = Prover::new(
            &context,
            &unfunded_assumptions,
            &[],
            &values,
            &mut neg_activity,
        );
        neg_prover.refuting = true;
        assert!(
            neg_prover.linear_order(&target).is_none(),
            "unfunded subtraction bound must fail closed during refutation"
        );
        assert_eq!(neg_prover.activity.bound_proof_evidence_copies, 0);
    }
    #[test]
    fn elimination_requires_whole_uses_even_with_an_exact_rational_solution() {
        let variable = IntegerMathTerm::MathValue {
            source_type: IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).unwrap(),
            value: ValueId::new(1).unwrap(),
        };
        let mut interner = AtomInterner::default();
        let id = interner.intern(&variable);
        let unit = Form::atom_id(id);
        let mut doubled = unit.clone();
        doubled.scale_in_place(2).unwrap();
        let mut interner2 = AtomInterner::default();
        let id2 = interner2.intern(&variable);
        let unit2 = Form::atom_id(id2);
        let mut doubled2 = unit2.clone();
        doubled2.scale_in_place(2).unwrap();
        assert_eq!(combination(interner, doubled, vec![unit]), Some(vec![2]));
        assert_eq!(combination(interner2, unit2, vec![doubled2]), None);
    }

    #[test]
    fn atom_indexed_pair_lookup_matches_exhaustive_scan_on_funded_and_unfunded_deltas() {
        let unsigned_type =
            IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).unwrap();
        let unsigned_scalar = ScalarType::Integer(unsigned_type);
        let (values, context) = crate::proofs::prove::tests::parameter_fixture(unsigned_scalar, 8);
        let term = |index| ScalarTerm::value(ValueId::new(index).unwrap(), unsigned_scalar);
        let assumptions = [
            Proposition::LessOrEqual(term(1), term(2)),
            Proposition::LessThan(term(2), term(3)),
            Proposition::LessOrEqual(term(3), term(4)),
            Proposition::LessThan(term(5), term(6)),
            Proposition::LessOrEqual(term(6), term(7)),
            Proposition::LessOrEqual(term(1), term(8)),
        ];
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
        let cached = prover.linear_order_premises().expect("cached premises");
        let atom_count = cached.interner.atoms.len() as u32;
        for low_raw in 0..atom_count {
            for high_raw in 0..atom_count {
                let low = AtomId(low_raw);
                let high = AtomId(high_raw);
                let exhaustive = cached.premises.iter().enumerate().find_map(|(idx, row)| {
                    (row.slack_form.atoms.len() == 2
                        && row.slack_form.constant <= 0
                        && row.slack_form.get(low) == Some(-1)
                        && row.slack_form.get(high) == Some(1))
                    .then_some((idx, row.slack_form.constant))
                });
                assert_eq!(
                    cached.find_pair_premise(low, high),
                    exhaustive,
                    "CSR pair index must match exhaustive premise scan for ({low_raw}, {high_raw})"
                );
            }
        }
        // Funded delta: `(v3 - v2 - 1) + (v7 - v6) >= 0` (v2 < v3 and v6 <= v7).
        let id = |index| {
            cached
                .interner
                .lookup(&IntegerMathTerm::MathValue {
                    source_type: unsigned_type,
                    value: ValueId::new(index).unwrap(),
                })
                .expect("interned atom")
        };
        let mut funded = Form {
            atoms: vec![(id(2), -1), (id(3), 1), (id(6), -1), (id(7), 1)],
            constant: -1,
        };
        funded.atoms.sort_unstable_by_key(|&(atom, _)| atom);
        assert!(prover.can_prove_delta_nonneg(&[], &funded));
        // Fail-closed negative twin: reverse `v7 - v6` into unfunded `v6 - v7` with constant -1.
        let mut unfunded = Form {
            atoms: vec![(id(2), -1), (id(3), 1), (id(6), 1), (id(7), -1)],
            constant: -1,
        };
        unfunded.atoms.sort_unstable_by_key(|&(atom, _)| atom);
        assert!(!prover.can_prove_delta_nonneg(&[], &unfunded));
    }
}

#[test]
fn sparse_reduction_cancels_shared_premises() {
    let form = |first, second, constant| Form {
        atoms: [(AtomId(0), first), (AtomId(1), second)]
            .into_iter()
            .filter(|pair| pair.1 != 0)
            .collect(),
        constant,
    };
    let basis = build_basis(vec![form(2, 0, 3), form(2, 4, 5), form(0, 8, 4)]).unwrap();
    assert_eq!(
        reduce_target_with_basis(&basis, form(0, 4, 2)),
        Some((vec![(0, -1), (1, 1)], 0))
    );
    assert_eq!(
        reduce_target_with_basis(&basis, form(2, 4, 7)),
        Some((vec![(1, 1)], 2))
    );
    assert_eq!(reduce_target_with_basis(&basis, form(0, 2, 1)), None);
    // The Euclidean swap replaces the first basis row with a combination.
    let swapped = build_basis(vec![form(5, 0, 0), form(2, 0, 0)]).unwrap();
    assert_eq!(
        reduce_target_with_basis(&swapped, form(1, 0, 0)),
        Some((vec![(0, 1), (1, -2)], 0))
    );
}
