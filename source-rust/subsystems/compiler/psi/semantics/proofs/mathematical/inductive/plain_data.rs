// Lowers plain, mutual, and generic unindexed `data` declarations to native inductive blocks, plus Hedberg set proofs.

//! A plain, unindexed `data` declaration as a unified native inductive family.
//!
//! Each case contributes one constructor taking its fields in order: fields
//! that hold the data itself, and payload fields of other closed types. The
//! kernel derives the dependent recursor (`I.rec`) and its 1-step
//! constructor computation rules directly from the admitted block, and a
//! branch of an induction takes the case's fields and then one induction
//! hypothesis per field that holds the data.
//!
//! A generic declaration such as `Seq<T>` is one inductive block with one
//! uniform parameter per type parameter ([`GenericPlainData`]). Each of its
//! applications, such as `Seq<u64>`, is a [`PlainData`] whose entries are
//! definitions equal to the block's former, constructors and recursor at the
//! application's type arguments, laid out as a non-generic declaration's
//! entries are. Those definitions unfold to the block, so the kernel checks
//! and reduces only the block's own declarations.

use std::sync::Arc;

use crate::inductive::{declare_inductive_family, declare_mutual_inductive_family};
use crate::signature::Declaration;
use crate::substitution::{instantiate, instantiate_levels, shift};
use crate::term::{Level, Sort, Term, TermArena, TermHandle};

/// One field of a case of plain data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlainField {
    /// The field holds the data itself.
    Recursive,
    /// The field holds another member of the data's mutual block, by its
    /// position in the block.
    Member(u32),
    /// The field holds a value of this closed type.
    Payload(TermHandle),
    /// The field holds a function from `argument`, a closed type, to member
    /// `member` of the block (this one's own position included): a child for
    /// each argument. Its induction hypothesis is the motive at every child,
    /// `Π (x: argument). motive (field x)`. The data occurs only as the
    /// function's result, so the occurrence stays strictly positive.
    Function { argument: TermHandle, member: u32 },
}

impl PlainField {
    /// Whether the field holds the data or another member of its block: a
    /// field with an induction hypothesis.
    pub fn is_recursive(self) -> bool {
        matches!(
            self,
            Self::Recursive | Self::Member(_) | Self::Function { .. }
        )
    }
}

/// Contiguous CSR storage for all members, cases, and fields of a plain data
/// block, mirroring `plain_and_indexed_data.omg`'s flat span layout.
#[derive(Debug, PartialEq, Eq)]
struct PlainBlock {
    /// Prefix sums of case counts per member (`len == member_count + 1`).
    member_case_offsets: Vec<u32>,
    /// Prefix sums of field counts per case across all members
    /// (`len == total_cases + 1`).
    case_field_offsets: Vec<u32>,
    /// Contiguous fields across all members and cases.
    fields: Vec<PlainField>,
}

impl PlainBlock {
    fn member_count(&self) -> u32 {
        (self.member_case_offsets.len() - 1) as u32
    }

    fn total_cases(&self) -> u32 {
        (self.case_field_offsets.len() - 1) as u32
    }

    fn member_case_start(&self, member: u32) -> u32 {
        self.member_case_offsets[member as usize]
    }

    fn member_case_count(&self, member: u32) -> usize {
        let index = member as usize;
        (self.member_case_offsets[index + 1] - self.member_case_offsets[index]) as usize
    }

    fn case_fields(&self, member: u32, case: usize) -> &[PlainField] {
        let global_case = self.member_case_start(member) as usize + case;
        let start = self.case_field_offsets[global_case] as usize;
        let end = self.case_field_offsets[global_case + 1] as usize;
        &self.fields[start..end]
    }
}

/// The fields of each case, in order, of one member of a block of plain
/// data. A declaration on its own is a block of one member.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlainData {
    member: u32,
    /// Shared flat CSR layout of every member's cases. A field of another
    /// member is [`PlainField::Member`], and one of the member itself is
    /// [`PlainField::Recursive`].
    block: Arc<PlainBlock>,
}

fn apply(arena: &mut TermArena, function: TermHandle, argument: TermHandle) -> TermHandle {
    arena.insert(Term::Apply { function, argument })
}

fn lambda(arena: &mut TermArena, domain: TermHandle, body: TermHandle) -> TermHandle {
    arena.insert(Term::Lambda { domain, body })
}

fn pi(arena: &mut TermArena, domain: TermHandle, codomain: TermHandle) -> TermHandle {
    arena.insert(Term::Pi { domain, codomain })
}

fn variable(arena: &mut TermArena, index: u32) -> TermHandle {
    arena.insert(Term::Variable(index))
}

fn type_zero(arena: &mut TermArena) -> TermHandle {
    arena.insert(Term::Sort(Sort::Type(Level::Constant(0))))
}

impl PlainData {
    /// A declaration needs at least one case.
    pub fn new(cases: Vec<Vec<PlainField>>) -> Option<Self> {
        let case_count = u32::try_from(cases.len()).ok()?;
        if case_count == 0 {
            return None;
        }
        let mut total_fields: u32 = 0;
        for fields in &cases {
            let len = u32::try_from(fields.len()).ok()?;
            total_fields = total_fields.checked_add(len)?;
            if !fields.iter().all(|field| match *field {
                PlainField::Member(_) => false,
                PlainField::Function { member, .. } => member == 0,
                PlainField::Recursive | PlainField::Payload(_) => true,
            }) {
                return None;
            }
        }
        let mut case_field_offsets = Vec::with_capacity(cases.len() + 1);
        let mut flat_fields = Vec::with_capacity(total_fields as usize);
        case_field_offsets.push(0);
        for fields in cases {
            flat_fields.extend(fields);
            case_field_offsets.push(flat_fields.len() as u32);
        }
        let block = Arc::new(PlainBlock {
            member_case_offsets: vec![0, case_count],
            case_field_offsets,
            fields: flat_fields,
        });
        Some(Self { member: 0, block })
    }

    /// The members of one mutual block, each with at least one case. A field
    /// of member `m` names it as [`PlainField::Member`]`(m)`, or as
    /// [`PlainField::Recursive`] in member `m` itself.
    pub fn block(members: Vec<Vec<Vec<PlainField>>>) -> Option<Vec<Self>> {
        let count = u32::try_from(members.len()).ok()?;
        if count == 0 {
            return None;
        }
        let mut total_cases: u32 = 0;
        let mut total_fields: u32 = 0;
        for (own, cases) in members.iter().enumerate() {
            if cases.is_empty() {
                return None;
            }
            let case_len = u32::try_from(cases.len()).ok()?;
            total_cases = total_cases.checked_add(case_len)?;
            for fields in cases {
                let field_len = u32::try_from(fields.len()).ok()?;
                total_fields = total_fields.checked_add(field_len)?;
                if !fields.iter().all(|field| match *field {
                    PlainField::Member(member) => member < count && member as usize != own,
                    PlainField::Function { member, .. } => member < count,
                    PlainField::Recursive | PlainField::Payload(_) => true,
                }) {
                    return None;
                }
            }
        }

        let mut member_case_offsets = Vec::with_capacity(members.len() + 1);
        let mut case_field_offsets = Vec::with_capacity(total_cases as usize + 1);
        let mut flat_fields = Vec::with_capacity(total_fields as usize);
        member_case_offsets.push(0);
        case_field_offsets.push(0);
        for cases in members {
            for fields in cases {
                flat_fields.extend(fields);
                case_field_offsets.push(flat_fields.len() as u32);
            }
            member_case_offsets.push((case_field_offsets.len() - 1) as u32);
        }

        let block = Arc::new(PlainBlock {
            member_case_offsets,
            case_field_offsets,
            fields: flat_fields,
        });
        Some(
            (0..count)
                .map(|member| Self {
                    member,
                    block: Arc::clone(&block),
                })
                .collect(),
        )
    }

    /// A declaration each of whose fields holds the data itself, with this
    /// many fields in each case.
    pub fn recursive(arities: Vec<u32>) -> Option<Self> {
        let case_count = u32::try_from(arities.len()).ok()?;
        if case_count == 0 {
            return None;
        }
        let mut total_fields: u32 = 0;
        for &arity in &arities {
            total_fields = total_fields.checked_add(arity)?;
        }
        let mut case_field_offsets = Vec::with_capacity(arities.len() + 1);
        let mut offset: u32 = 0;
        case_field_offsets.push(0);
        for arity in arities {
            offset += arity;
            case_field_offsets.push(offset);
        }
        let block = Arc::new(PlainBlock {
            member_case_offsets: vec![0, case_count],
            case_field_offsets,
            fields: vec![PlainField::Recursive; total_fields as usize],
        });
        Some(Self { member: 0, block })
    }

    pub fn cases(&self) -> usize {
        self.block.member_case_count(self.member)
    }

    /// This member's position in its block.
    pub fn member(&self) -> u32 {
        self.member
    }

    /// How many members the block has.
    pub fn members(&self) -> u32 {
        self.block.member_count()
    }

    /// Whether the data is one member of a block of several.
    pub fn is_mutual(&self) -> bool {
        self.block.member_count() > 1
    }

    /// Member `member` of the same block.
    pub fn at_member(&self, member: u32) -> Option<Self> {
        (member < self.block.member_count()).then(|| Self {
            member,
            block: Arc::clone(&self.block),
        })
    }

    /// How many fields the case has.
    pub fn arity(&self, case: usize) -> u32 {
        self.block.case_fields(self.member, case).len() as u32
    }

    /// The fields of the case.
    pub fn fields(&self, case: usize) -> &[PlainField] {
        self.block.case_fields(self.member, case)
    }

    /// The member of the block a field of the case holds, if it holds one.
    pub fn field_member(&self, case: usize, field: u32) -> Option<u32> {
        match self.fields(case).get(field as usize)? {
            PlainField::Recursive => Some(self.member),
            PlainField::Member(member) | PlainField::Function { member, .. } => Some(*member),
            PlainField::Payload(_) => None,
        }
    }

    /// How many fields of the case hold the data or another member of its
    /// block: the number of induction hypotheses its branch takes.
    pub fn hypotheses(&self, case: usize) -> u32 {
        self.fields(case)
            .iter()
            .filter(|field| field.is_recursive())
            .count() as u32
    }

    /// Whether any field of any case of any member holds a value of another
    /// type, or a function to the data: anything but a value of the block
    /// itself.
    pub fn has_payload(&self) -> bool {
        self.block
            .fields
            .iter()
            .any(|field| matches!(field, PlainField::Payload(_) | PlainField::Function { .. }))
    }

    /// The index of the first member's own entry when the block's
    /// declarations start at `first`.
    pub fn data_entry(first: u32) -> u32 {
        first
    }

    /// The index of the block's first declaration, given this member's entry.
    fn first(&self, data: u32) -> u32 {
        data - self.member
    }

    /// The index of member `member`'s own entry, given this member's entry.
    pub fn member_entry(&self, data: u32, member: u32) -> u32 {
        self.first(data) + member
    }

    /// The position among all of the block's constructors of this member's
    /// case `case`: the block numbers them member by member.
    fn constructor_position(&self, case: usize) -> u32 {
        self.block.member_case_start(self.member) + case as u32
    }

    fn constructor_count(&self) -> u32 {
        self.block.total_cases()
    }

    /// The index of a case's constructor, given the data's own entry.
    pub fn constructor_entry(&self, data: u32, case: usize) -> u32 {
        self.first(data) + self.members() + self.constructor_position(case)
    }

    /// The index of the induction principle (recursor), given the data's own entry.
    pub fn induction_entry(&self, data: u32) -> u32 {
        self.first(data) + self.members() + self.constructor_count() + self.member
    }

    fn data_type(arena: &mut TermArena, data: u32) -> TermHandle {
        arena.insert(Term::Constant {
            declaration: data,
            levels: Vec::new(),
        })
    }

    /// The type of each field of the case, in order. Each is closed.
    pub fn field_types(&self, arena: &mut TermArena, data: u32, case: usize) -> Vec<TermHandle> {
        let first = self.first(data);
        self.fields(case)
            .iter()
            .map(|field| match *field {
                PlainField::Recursive => Self::data_type(arena, data),
                PlainField::Member(member) => Self::data_type(arena, first + member),
                PlainField::Payload(payload) => payload,
                PlainField::Function { argument, member } => {
                    let child = Self::data_type(arena, first + member);
                    pi(arena, argument, child)
                }
            })
            .collect()
    }

    /// Every declaration of the block, in order, for a signature in which the
    /// first of them has index `first`: each member's inductive type, every
    /// member's constructors, one per case, and each member's
    /// kernel-derived dependent recursor.
    pub fn declarations(&self, arena: &mut TermArena, first: u32) -> Vec<Declaration> {
        let universe = type_zero(arena);
        let mut constructors = Vec::with_capacity(self.constructor_count() as usize);
        for member in 0..self.members() {
            let shape = self.at_member(member).expect("a member of the block");
            let data = first + member;
            for case in 0..shape.cases() {
                let fields = shape.field_types(arena, data, case);
                let result = Self::data_type(arena, data);
                let type_term = fields
                    .into_iter()
                    .rev()
                    .fold(result, |codomain, domain| pi(arena, domain, codomain));
                constructors.push((member as usize, type_term));
            }
        }
        let formers = vec![universe; self.members() as usize];
        declare_mutual_inductive_family(arena, first, 0, 0, &formers, &constructors)
    }

    /// The type of branch `case` of an induction over the data at entry
    /// `data` whose motive is `motive`, a function from the data to a type in
    /// the caller's context. The branch takes the case's fields in order,
    /// then the motive at each field that holds the data, and lands at the
    /// motive of the case. In a mutual block this is a case analysis of
    /// this member (see [`Self::analysis_motives`]); an induction there takes
    /// [`Self::branch_type_in`].
    pub fn branch_type(
        &self,
        arena: &mut TermArena,
        data: u32,
        motive: TermHandle,
        case: usize,
    ) -> TermHandle {
        let motives = self.analysis_motives(arena, data, motive);
        self.branch_type_in(arena, data, &motives, case)
    }

    /// The type of branch `case` under one motive per member of the block.
    pub fn branch_type_in(
        &self,
        arena: &mut TermArena,
        data: u32,
        motives: &[TermHandle],
        case: usize,
    ) -> TermHandle {
        let binders = self.case_binders_in(arena, data, motives, case);
        let depth = self.arity(case) + self.hypotheses(case);
        let motive_under = shift(arena, motives[self.member as usize], 0, depth);
        let value = self.case_value(arena, data, case, 0);
        let conclusion = apply(arena, motive_under, value);
        binders
            .into_iter()
            .rev()
            .fold(conclusion, |codomain, domain| pi(arena, domain, codomain))
    }

    /// The types of the binders a branch body lives under, each under the
    /// ones before it: the case's fields, then the motive at each field that
    /// holds the data. In a mutual block, the binders of a case analysis of
    /// this member (see [`Self::analysis_motives`]).
    pub fn case_binders(
        &self,
        arena: &mut TermArena,
        data: u32,
        motive: TermHandle,
        case: usize,
    ) -> Vec<TermHandle> {
        let motives = self.analysis_motives(arena, data, motive);
        self.case_binders_in(arena, data, &motives, case)
    }

    /// The binders of a branch under one motive per member of the block:
    /// the hypothesis at a field of member `m` is motive `m` at the field.
    pub fn case_binders_in(
        &self,
        arena: &mut TermArena,
        data: u32,
        motives: &[TermHandle],
        case: usize,
    ) -> Vec<TermHandle> {
        let arity = self.arity(case);
        let mut binders = self.field_types(arena, data, case);
        let mut hypothesis = 0;
        for field in 0..arity {
            let Some(member) = self.field_member(case, field) else {
                continue;
            };
            let depth = arity + hypothesis;
            let binder = match self.fields(case)[field as usize] {
                // The motive at the child for every argument, under one more
                // binder: the argument.
                PlainField::Function { argument, .. } => {
                    let motive = shift(arena, motives[member as usize], 0, depth + 1);
                    let function = variable(arena, depth - field);
                    let argument_value = variable(arena, 0);
                    let child = apply(arena, function, argument_value);
                    let body = apply(arena, motive, child);
                    pi(arena, argument, body)
                }
                PlainField::Recursive | PlainField::Member(_) | PlainField::Payload(_) => {
                    let motive = shift(arena, motives[member as usize], 0, depth);
                    let value = variable(arena, depth - 1 - field);
                    apply(arena, motive, value)
                }
            };
            binders.push(binder);
            hypothesis += 1;
        }
        binders
    }

    /// A field of the case, seen from a branch body past `inner` further
    /// binders.
    pub fn field(&self, arena: &mut TermArena, case: usize, field: u32, inner: u32) -> TermHandle {
        variable(
            arena,
            inner + self.hypotheses(case) + self.arity(case) - 1 - field,
        )
    }

    /// The induction hypothesis for that field, seen from the same place,
    /// when the field holds the data or another member of its block.
    pub fn hypothesis(
        &self,
        arena: &mut TermArena,
        case: usize,
        field: u32,
        inner: u32,
    ) -> Option<TermHandle> {
        let fields = self.fields(case);
        if !fields.get(field as usize)?.is_recursive() {
            return None;
        }
        let position = fields[..field as usize]
            .iter()
            .filter(|kind| kind.is_recursive())
            .count() as u32;
        Some(variable(
            arena,
            inner + self.hypotheses(case) - 1 - position,
        ))
    }

    /// The value of the case over its fields, seen from the same place.
    pub fn case_value(
        &self,
        arena: &mut TermArena,
        data: u32,
        case: usize,
        inner: u32,
    ) -> TermHandle {
        let constructor = arena.insert(Term::Constant {
            declaration: self.constructor_entry(data, case),
            levels: Vec::new(),
        });
        let fields: Vec<_> = (0..self.arity(case))
            .map(|field| self.field(arena, case, field, inner))
            .collect();
        arena.apply_arguments(constructor, &fields)
    }

    /// Wraps a branch body in its binders. `motive` is in the caller's
    /// context; `body` lives under the binders of `case_binders`.
    pub fn branch(
        &self,
        arena: &mut TermArena,
        data: u32,
        motive: TermHandle,
        case: usize,
        body: TermHandle,
    ) -> TermHandle {
        let motives = self.analysis_motives(arena, data, motive);
        self.branch_in(arena, data, &motives, case, body)
    }

    /// Wraps a branch body in its binders under one motive per member.
    pub fn branch_in(
        &self,
        arena: &mut TermArena,
        data: u32,
        motives: &[TermHandle],
        case: usize,
        body: TermHandle,
    ) -> TermHandle {
        let binders = self.case_binders_in(arena, data, motives, case);
        binders
            .into_iter()
            .rev()
            .fold(body, |body, domain| lambda(arena, domain, body))
    }

    /// The induction over `subject` with one closed-over branch per case,
    /// each built by `branch`. Its type is `motive(subject)`. Only for a
    /// block of one member.
    pub fn induct(
        &self,
        arena: &mut TermArena,
        data: u32,
        motive: TermHandle,
        branches: &[TermHandle],
        subject: TermHandle,
    ) -> TermHandle {
        self.induct_at_level(arena, data, Level::Constant(0), motive, branches, subject)
    }

    /// The induction over `subject` into a motive at universe level `level`.
    /// In a mutual block it is a case analysis of this member: `branches`
    /// are this member's, and every other member's motive and branches are
    /// those of [`Self::analysis_motives`], at level zero only.
    pub fn induct_at_level(
        &self,
        arena: &mut TermArena,
        data: u32,
        level: Level,
        motive: TermHandle,
        branches: &[TermHandle],
        subject: TermHandle,
    ) -> TermHandle {
        if !self.is_mutual() {
            return self.induct_in(arena, data, level, &[motive], branches, subject);
        }
        debug_assert_eq!(level, Level::Constant(0));
        let motives = self.analysis_motives(arena, data, motive);
        let mut all = Vec::with_capacity(self.constructor_count() as usize);
        for member in 0..self.members() {
            if member == self.member {
                all.extend_from_slice(branches);
                continue;
            }
            let other = self.at_member(member).expect("a member of the block");
            let entry = self.member_entry(data, member);
            for case in 0..other.cases() {
                let ignored = arena.insert(Term::TwoZero);
                all.push(other.branch_in(arena, entry, &motives, case, ignored));
            }
        }
        self.induct_in(arena, data, level, &motives, &all, subject)
    }

    /// The motives of a case analysis of this member under `motive`: its own
    /// at this member and, at every other member of a mutual block, one into
    /// `Two` whose branches ignore their fields. A hypothesis at a field of
    /// another member is then a value of `Two` that nothing reads, and one
    /// at a field of this member is `motive` there.
    pub fn analysis_motives(
        &self,
        arena: &mut TermArena,
        data: u32,
        motive: TermHandle,
    ) -> Vec<TermHandle> {
        (0..self.members())
            .map(|member| {
                if member == self.member {
                    return motive;
                }
                let domain = Self::data_type(arena, self.member_entry(data, member));
                let two = arena.insert(Term::Two);
                lambda(arena, domain, two)
            })
            .collect()
    }

    /// The induction over `subject`, a value of this member, under one
    /// motive per member and one branch per constructor of the block, member
    /// by member. Its type is this member's motive at `subject`.
    pub fn induct_in(
        &self,
        arena: &mut TermArena,
        data: u32,
        level: Level,
        motives: &[TermHandle],
        branches: &[TermHandle],
        subject: TermHandle,
    ) -> TermHandle {
        debug_assert_eq!(motives.len(), self.members() as usize);
        debug_assert_eq!(branches.len(), self.constructor_count() as usize);
        let induction = arena.insert(Term::Constant {
            declaration: self.induction_entry(data),
            levels: vec![level],
        });
        let mut term = induction;
        for &motive in motives {
            term = apply(arena, term, motive);
        }
        for &branch in branches {
            term = apply(arena, term, branch);
        }
        apply(arena, term, subject)
    }

    /// Derived kernel proof that this plain inductive data is a set
    /// (`Π (x y: D) (p q: Id D x y). Id (Id D x y) p q`) via Hedberg's
    /// theorem, using only `D.rec` and `J` with zero assumptions (no UIP).
    /// Only data whose fields all hold the data itself has it: a payload's
    /// equality would have to be decided too, and nothing here decides it.
    pub fn is_set(&self, arena: &mut TermArena, data: u32) -> Option<TermHandle> {
        if self.has_payload() || self.is_mutual() {
            return None;
        }
        let type_term = arena.insert(Term::Constant {
            declaration: data,
            levels: Vec::new(),
        });
        let endomap = self.build_all_f(arena, data, type_term);
        let constant = self.build_all_const(arena, data, type_term, endomap);
        Some(hedberg(arena, type_term, endomap, constant))
    }

    /// Derives `f : Π (x y: D). Id D x y -> Id D x y` by structural induction on `x`.
    fn build_all_f(&self, arena: &mut TermArena, data: u32, type_term: TermHandle) -> TermHandle {
        // Motive `λx: D. (y: D) -> Id D x y -> Id D x y`
        let motive = {
            let subject = variable(arena, 1);
            let right_value = variable(arena, 0);
            let eq = id_term(arena, type_term, subject, right_value);
            let eq_1 = shift(arena, eq, 0, 1);
            let arrow = pi(arena, eq, eq_1);
            let pi_y = pi(arena, type_term, arrow);
            lambda(arena, type_term, pi_y)
        };
        let mut branches = Vec::with_capacity(self.cases());
        for case in 0..self.cases() {
            let arity = self.arity(case);
            let x_val = self.case_value(arena, data, case, 0);
            let fx = self.build_fx(arena, data, type_term, case, arity, x_val);
            branches.push(self.branch(arena, data, motive, case, fx));
        }
        let subject = variable(arena, 0);
        let motive_1 = shift(arena, motive, 0, 1);
        let branches_1: Vec<_> = branches
            .iter()
            .map(|&branch| shift(arena, branch, 0, 1))
            .collect();
        let body = self.induct(arena, data, motive_1, &branches_1, subject);
        lambda(arena, type_term, body)
    }

    /// Derives `c : Π (x y: D) (p q: Id D x y). Id (Id D x y) (f x y p) (f x y q)`
    /// by structural induction on `x`.
    fn build_all_const(
        &self,
        arena: &mut TermArena,
        data: u32,
        type_term: TermHandle,
        term_handle: TermHandle,
    ) -> TermHandle {
        // Motive `λx: D. (y: D) -> (p q: Id D x y) -> Id (Id D x y) (f x y p) (f x y q)`
        let motive = {
            let x1 = variable(arena, 1);
            let y0 = variable(arena, 0);
            let eq_xy = id_term(arena, type_term, x1, y0);
            let eq_xy_1 = shift(arena, eq_xy, 0, 1);
            let x3 = variable(arena, 3);
            let y2 = variable(arena, 2);
            let p1 = variable(arena, 1);
            let q0 = variable(arena, 0);
            let eq_xy_2 = id_term(arena, type_term, x3, y2);
            let shifted_term_4 = shift(arena, term_handle, 0, 4);
            let f_x_y_p = arena.apply_arguments(shifted_term_4, &[x3, y2, p1]);
            let f_x_y_q = arena.apply_arguments(shifted_term_4, &[x3, y2, q0]);
            let goal = id_term(arena, eq_xy_2, f_x_y_p, f_x_y_q);
            let pi_q = pi(arena, eq_xy_1, goal);
            let pi_p = pi(arena, eq_xy, pi_q);
            let pi_y = pi(arena, type_term, pi_p);
            lambda(arena, type_term, pi_y)
        };
        let mut branches = Vec::with_capacity(self.cases());
        for case in 0..self.cases() {
            let arity = self.arity(case);
            let x_val = self.case_value(arena, data, case, 0);
            let cx = self.build_cx(arena, data, type_term, term_handle, case, arity, x_val);
            branches.push(self.branch(arena, data, motive, case, cx));
        }
        let subject = variable(arena, 0);
        let motive_1 = shift(arena, motive, 0, 1);
        let branches_1: Vec<_> = branches
            .iter()
            .map(|&branch| shift(arena, branch, 0, 1))
            .collect();
        let body = self.induct(arena, data, motive_1, &branches_1, subject);
        lambda(arena, type_term, body)
    }

    fn build_fx(
        &self,
        arena: &mut TermArena,
        data: u32,
        ty: TermHandle,
        case: usize,
        arity: u32,
        x_val: TermHandle,
    ) -> TermHandle {
        let inner_motive = {
            let x_1 = shift(arena, x_val, 0, 1);
            let y0 = variable(arena, 0);
            let eq = id_term(arena, ty, x_1, y0);
            let eq_1 = shift(arena, eq, 0, 1);
            let arrow = pi(arena, eq, eq_1);
            lambda(arena, ty, arrow)
        };
        let mut inner_branches = Vec::with_capacity(self.cases());
        for other in 0..self.cases() {
            let other_arity = self.arity(other);
            let inner_depth = 2 * other_arity;
            let x_here = shift(arena, x_val, 0, inner_depth);
            let y_here = self.case_value(arena, data, other, 0);
            let eq_xy = id_term(arena, ty, x_here, y_here);
            let body = if other != case {
                let path_proof = variable(arena, 0);
                lambda(arena, eq_xy, path_proof)
            } else if arity == 0 {
                let refl_proof = arena.insert(Term::Refl { ty, value: x_here });
                lambda(arena, eq_xy, refl_proof)
            } else {
                let depth = inner_depth + 1;
                let x_p = shift(arena, x_val, 0, depth);
                let y_p = self.case_value(arena, data, other, 1);
                let path_proof = variable(arena, 0);
                let mut xs = Vec::with_capacity(arity as usize);
                let mut ys = Vec::with_capacity(arity as usize);
                let mut rs = Vec::with_capacity(arity as usize);
                for field in 0..arity {
                    let x_j = self.field(arena, case, field, depth);
                    let y_j = self.field(arena, other, field, 1);
                    let proj_j = self.projection(arena, data, ty, case, field, x_j);
                    let p_j = ap(arena, ty, ty, proj_j, x_p, y_p, path_proof);
                    // `ih_j` directly has type `(y: D) -> Id D x_j y -> Id D x_j y`.
                    let ih_j = self
                        .hypothesis(arena, case, field, depth)
                        .expect("every field holds the data");
                    let r_j = arena.apply_arguments(ih_j, &[y_j, p_j]);
                    xs.push(x_j);
                    ys.push(y_j);
                    rs.push(r_j);
                }
                let constructor = arena.insert(Term::Constant {
                    declaration: self.constructor_entry(data, case),
                    levels: Vec::new(),
                });
                let combined = congr_many(arena, ty, ty, constructor, &xs, &ys, &rs);
                lambda(arena, eq_xy, combined)
            };
            inner_branches.push(self.branch(arena, data, inner_motive, other, body));
        }
        let subject = variable(arena, 0);
        let m1 = shift(arena, inner_motive, 0, 1);
        let bs1: Vec<_> = inner_branches
            .iter()
            .map(|&branch| shift(arena, branch, 0, 1))
            .collect();
        let body = self.induct(arena, data, m1, &bs1, subject);
        lambda(arena, ty, body)
    }

    fn build_cx(
        &self,
        arena: &mut TermArena,
        data: u32,
        ty: TermHandle,
        term_handle: TermHandle,
        case: usize,
        arity: u32,
        x_val: TermHandle,
    ) -> TermHandle {
        let inner_motive = {
            let x_1 = shift(arena, x_val, 0, 1);
            let y0 = variable(arena, 0);
            let eq_1 = id_term(arena, ty, x_1, y0);
            let shifted_term_3 = shift(arena, x_val, 0, 3);
            let y2 = variable(arena, 2);
            let p1 = variable(arena, 1);
            let q0 = variable(arena, 0);
            let eq_3 = id_term(arena, ty, shifted_term_3, y2);
            let f_here = shift(arena, term_handle, 0, 2 * arity + 3);
            let f_x_y_p = arena.apply_arguments(f_here, &[shifted_term_3, y2, p1]);
            let f_x_y_q = arena.apply_arguments(f_here, &[shifted_term_3, y2, q0]);
            let goal = id_term(arena, eq_3, f_x_y_p, f_x_y_q);
            let eq_1_shifted = shift(arena, eq_1, 0, 1);
            let pi_q = pi(arena, eq_1_shifted, goal);
            let pi_p = pi(arena, eq_1, pi_q);
            lambda(arena, ty, pi_p)
        };
        let mut inner_branches = Vec::with_capacity(self.cases());
        for other in 0..self.cases() {
            let other_arity = self.arity(other);
            let inner_depth = 2 * other_arity;
            let x_here = shift(arena, x_val, 0, inner_depth);
            let y_here = self.case_value(arena, data, other, 0);
            let eq_xy = id_term(arena, ty, x_here, y_here);
            let eq_xy_1 = shift(arena, eq_xy, 0, 1);
            let body = if other != case {
                let x_2 = shift(arena, x_here, 0, 2);
                let shifted_term_2 = shift(arena, y_here, 0, 2);
                let eq_2 = id_term(arena, ty, x_2, shifted_term_2);
                let left_path = variable(arena, 1);
                let right_path = variable(arena, 0);
                let goal = id_term(arena, eq_2, left_path, right_path);
                let bot = self.disjoint_constructors(
                    arena,
                    data,
                    ty,
                    case,
                    x_2,
                    shifted_term_2,
                    left_path,
                );
                let proof = apply(arena, bot, goal);
                let inner = lambda(arena, eq_xy_1, proof);
                lambda(arena, eq_xy, inner)
            } else if arity == 0 {
                let refl_proof = arena.insert(Term::Refl { ty, value: x_here });
                let proof = arena.insert(Term::Refl {
                    ty: eq_xy,
                    value: refl_proof,
                });
                let proof = shift(arena, proof, 0, 2);
                let inner = lambda(arena, eq_xy_1, proof);
                lambda(arena, eq_xy, inner)
            } else {
                let depth = inner_depth + 2;
                let x_pq = shift(arena, x_val, 0, depth);
                let y_pq = self.case_value(arena, data, other, 2);
                let left_path = variable(arena, 1);
                let right_path = variable(arena, 0);
                let f_here = shift(arena, term_handle, 0, 2 * arity + depth);
                let mut xs = Vec::with_capacity(arity as usize);
                let mut ys = Vec::with_capacity(arity as usize);
                let mut eq_tys = Vec::with_capacity(arity as usize);
                let mut r_ps = Vec::with_capacity(arity as usize);
                let mut r_qs = Vec::with_capacity(arity as usize);
                let mut cs = Vec::with_capacity(arity as usize);
                for field in 0..arity {
                    let x_j = self.field(arena, case, field, depth);
                    let y_j = self.field(arena, other, field, 2);
                    let proj_j = self.projection(arena, data, ty, case, field, x_j);
                    let p_j = ap(arena, ty, ty, proj_j, x_pq, y_pq, left_path);
                    let q_j = ap(arena, ty, ty, proj_j, x_pq, y_pq, right_path);
                    // `ih_j` directly has type `(y: D) -> (p q: Id D x_j y) -> Id (Id D x_j y) (f x_j y p) (f x_j y q)`.
                    let ih_j = self
                        .hypothesis(arena, case, field, depth)
                        .expect("every field holds the data");
                    let r_pj = arena.apply_arguments(f_here, &[x_j, y_j, p_j]);
                    let r_qj = arena.apply_arguments(f_here, &[x_j, y_j, q_j]);
                    let c_pqj = arena.apply_arguments(ih_j, &[y_j, p_j, q_j]);
                    xs.push(x_j);
                    ys.push(y_j);
                    eq_tys.push(id_term(arena, ty, x_j, y_j));
                    r_ps.push(r_pj);
                    r_qs.push(r_qj);
                    cs.push(c_pqj);
                }
                let constructor = arena.insert(Term::Constant {
                    declaration: self.constructor_entry(data, case),
                    levels: Vec::new(),
                });
                let result_eq_type = id_term(arena, ty, x_pq, y_pq);
                let congr_fn = {
                    let arity_count = arity;
                    let xs_k: Vec<_> = xs
                        .iter()
                        .map(|&term| shift(arena, term, 0, arity_count))
                        .collect();
                    let ys_k: Vec<_> = ys
                        .iter()
                        .map(|&term| shift(arena, term, 0, arity_count))
                        .collect();
                    let rs_k: Vec<_> = (0..arity_count)
                        .map(|field_index| variable(arena, arity_count - 1 - field_index))
                        .collect();
                    let mut body = congr_many(arena, ty, ty, constructor, &xs_k, &ys_k, &rs_k);
                    for field_index in (0..arity_count as usize).rev() {
                        let dom = shift(arena, eq_tys[field_index], 0, field_index as u32);
                        body = lambda(arena, dom, body);
                    }
                    body
                };
                let proof =
                    congr_many_typed(arena, &eq_tys, result_eq_type, congr_fn, &r_ps, &r_qs, &cs);
                let inner = lambda(arena, eq_xy_1, proof);
                lambda(arena, eq_xy, inner)
            };
            inner_branches.push(self.branch(arena, data, inner_motive, other, body));
        }
        let subject = variable(arena, 0);
        let m1 = shift(arena, inner_motive, 0, 1);
        let bs1: Vec<_> = inner_branches
            .iter()
            .map(|&branch| shift(arena, branch, 0, 1))
            .collect();
        let body = self.induct(arena, data, m1, &bs1, subject);
        lambda(arena, ty, body)
    }

    /// `proj : D -> D` returning field `field` on `case` and `default` on all other cases.
    fn projection(
        &self,
        arena: &mut TermArena,
        data: u32,
        type_term: TermHandle,
        case: usize,
        field: u32,
        default: TermHandle,
    ) -> TermHandle {
        let motive = lambda(arena, type_term, type_term);
        let mut branches = Vec::with_capacity(self.cases());
        for case_index in 0..self.cases() {
            let body = if case_index == case {
                self.field(arena, case_index, field, 0)
            } else {
                shift(arena, default, 0, 2 * self.arity(case_index))
            };
            branches.push(self.branch(arena, data, motive, case_index, body));
        }
        let subject = variable(arena, 0);
        let bs1: Vec<_> = branches
            .iter()
            .map(|&branch| shift(arena, branch, 0, 1))
            .collect();
        let body = self.induct(arena, data, motive, &bs1, subject);
        lambda(arena, type_term, body)
    }

    /// Given `p : Id D x y` where `x` has head constructor `case` and `y` has
    /// a different head constructor, derives `Π (X: Type 0). X`.
    fn disjoint_constructors(
        &self,
        arena: &mut TermArena,
        data: u32,
        type_term: TermHandle,
        case: usize,
        x: TermHandle,
        y: TermHandle,
        p: TermHandle,
    ) -> TermHandle {
        let type0 = type_zero(arena);
        let type1 = arena.insert(Term::Sort(Sort::Type(Level::Constant(1))));
        let unit1 = {
            let x_0 = variable(arena, 0);
            let x_1 = variable(arena, 1);
            let arrow = pi(arena, x_0, x_1);
            pi(arena, type0, arrow)
        };
        let empty1 = {
            let x_var = variable(arena, 0);
            pi(arena, type0, x_var)
        };
        let unit1_val = {
            let x_var = variable(arena, 0);
            let v_var = variable(arena, 0);
            let inner = lambda(arena, x_var, v_var);
            lambda(arena, type0, inner)
        };
        let disc_motive = lambda(arena, type_term, type1);
        let mut disc_branches = Vec::with_capacity(self.cases());
        for case_index in 0..self.cases() {
            let body = if case_index == case { unit1 } else { empty1 };
            disc_branches.push(self.branch(arena, data, disc_motive, case_index, body));
        }
        let disc = {
            let subject = variable(arena, 0);
            let body = self.induct_at_level(
                arena,
                data,
                Level::Constant(2),
                disc_motive,
                &disc_branches,
                subject,
            );
            lambda(arena, type_term, body)
        };
        let j_motive = {
            let x_1 = shift(arena, x, 0, 1);
            let y0 = variable(arena, 0);
            let eq = id_term(arena, type_term, x_1, y0);
            let y1 = variable(arena, 1);
            let result = apply(arena, disc, y1);
            let inner = lambda(arena, eq, result);
            lambda(arena, type_term, inner)
        };
        arena.insert(Term::IdEliminate {
            motive: j_motive,
            base: unit1_val,
            endpoint: y,
            proof: p,
        })
    }
}

/// One field of a case of a generic plain data declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenericPlainField {
    /// The field holds the data itself at the declaration's own parameters.
    Recursive,
    /// The field holds a value of the type parameter at this position.
    Parameter(u32),
    /// The field holds a value of this closed type, whatever the arguments.
    Closed(TermHandle),
}

/// A plain inductive family with uniform type parameters and a constructor
/// for each case. Each parameter ranges over its own universe and the family
/// lives in their maximum. The kernel checks that each constructor returns
/// the family at exactly these parameters and that recursion is positive.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenericPlainData {
    parameters: u32,
    /// Prefix sums of field counts per case (`len == case_count + 1`).
    case_field_offsets: Vec<u32>,
    /// Contiguous field storage across all cases.
    fields: Vec<GenericPlainField>,
}

impl GenericPlainData {
    /// A declaration needs at least one parameter and one case, and each
    /// parameter a field names must be one of its own.
    pub fn new(parameters: u32, cases: Vec<Vec<GenericPlainField>>) -> Option<Self> {
        let case_count = u32::try_from(cases.len()).ok()?;
        if parameters == 0 || case_count == 0 {
            return None;
        }
        let mut total_fields: u32 = 0;
        for fields in &cases {
            let len = u32::try_from(fields.len()).ok()?;
            total_fields = total_fields.checked_add(len)?;
            if !fields.iter().all(|field| match field {
                GenericPlainField::Parameter(position) => *position < parameters,
                GenericPlainField::Recursive | GenericPlainField::Closed(_) => true,
            }) {
                return None;
            }
        }
        let mut case_field_offsets = Vec::with_capacity(cases.len() + 1);
        let mut flat_fields = Vec::with_capacity(total_fields as usize);
        case_field_offsets.push(0);
        for fields in cases {
            flat_fields.extend(fields);
            case_field_offsets.push(flat_fields.len() as u32);
        }
        Some(Self {
            parameters,
            case_field_offsets,
            fields: flat_fields,
        })
    }

    pub fn parameters(&self) -> u32 {
        self.parameters
    }

    pub fn cases(&self) -> usize {
        self.case_field_offsets.len() - 1
    }

    fn case_fields(&self, case: usize) -> &[GenericPlainField] {
        let start = self.case_field_offsets[case] as usize;
        let end = self.case_field_offsets[case + 1] as usize;
        &self.fields[start..end]
    }

    /// The declared argument types of this constructor, in binder order.
    pub fn fields(&self, case: usize) -> Option<&[GenericPlainField]> {
        (case < self.cases()).then(|| self.case_fields(case))
    }

    /// How many declarations the block takes: the former, one constructor
    /// per case and the recursor. An application takes as many.
    pub fn width(&self) -> u32 {
        2 + self.cases() as u32
    }

    /// The block's declarations when its former has index `first`.
    pub fn declarations(&self, arena: &mut TermArena, first: u32) -> Vec<Declaration> {
        let parameter_count = self.parameters;
        let levels: Vec<_> = (0..parameter_count).map(Level::Parameter).collect();
        let universes: Vec<_> = levels
            .iter()
            .map(|level| arena.insert(Term::Sort(Sort::Type(level.clone()))))
            .collect();
        let level = levels
            .iter()
            .cloned()
            .reduce(Level::maximum)
            .expect("a generic data family has parameters");
        let mut former = arena.insert(Term::Sort(Sort::Type(level)));
        for &domain in universes.iter().rev() {
            former = pi(arena, domain, former);
        }
        // The family at its own parameters, seen past `inner` binders after
        // them.
        let at_parameters = |arena: &mut TermArena, inner: u32| {
            let data = arena.insert(Term::Constant {
                declaration: first,
                levels: levels.clone(),
            });
            let parameters: Vec<_> = (0..parameter_count)
                .map(|position| variable(arena, inner + parameter_count - 1 - position))
                .collect();
            arena.apply_arguments(data, &parameters)
        };
        let constructor_types: Vec<TermHandle> = (0..self.cases())
            .map(|case| {
                let fields = self.case_fields(case);
                let domains: Vec<_> = fields
                    .iter()
                    .enumerate()
                    .map(|(before, field)| {
                        let before = before as u32;
                        match *field {
                            GenericPlainField::Recursive => at_parameters(arena, before),
                            GenericPlainField::Parameter(position) => {
                                variable(arena, before + parameter_count - 1 - position)
                            }
                            GenericPlainField::Closed(ty) => ty,
                        }
                    })
                    .collect();
                let mut ty = at_parameters(arena, fields.len() as u32);
                for &domain in domains.iter().rev() {
                    ty = pi(arena, domain, ty);
                }
                for &domain in universes.iter().rev() {
                    ty = pi(arena, domain, ty);
                }
                ty
            })
            .collect();
        declare_inductive_family(
            arena,
            first,
            parameter_count,
            parameter_count,
            former,
            &constructor_types,
        )
    }

    /// The application of the block whose former has index `generic` to the
    /// closed types `arguments`, as definitions starting at index `first`:
    /// the family at the arguments, each constructor at them, and the
    /// recursor at them. `recursor_type` is the type of the block's
    /// recursor. The returned shape names the payload of each field at the
    /// arguments, so the application reads as plain data whose entry is
    /// `first`.
    pub fn instance(
        &self,
        arena: &mut TermArena,
        generic: u32,
        recursor_type: TermHandle,
        first: u32,
        arguments: &[TermHandle],
        levels: &[Level],
    ) -> Option<(PlainData, Vec<Declaration>)> {
        if arguments.len() != self.parameters as usize || levels.len() != arguments.len() {
            return None;
        }
        let flat_fields: Vec<PlainField> = self
            .fields
            .iter()
            .map(|field| match *field {
                GenericPlainField::Recursive => PlainField::Recursive,
                GenericPlainField::Parameter(position) => {
                    PlainField::Payload(arguments[position as usize])
                }
                GenericPlainField::Closed(ty) => PlainField::Payload(ty),
            })
            .collect();
        let shape = PlainData {
            member: 0,
            block: Arc::new(PlainBlock {
                member_case_offsets: vec![0, self.cases() as u32],
                case_field_offsets: self.case_field_offsets.clone(),
                fields: flat_fields,
            }),
        };
        let level = levels.iter().cloned().reduce(Level::maximum)?;
        let universe = arena.insert(Term::Sort(Sort::Type(level)));
        let at = |arena: &mut TermArena, declaration: u32, levels: Vec<Level>| {
            let head = arena.insert(Term::Constant {
                declaration,
                levels,
            });
            arena.apply_arguments(head, arguments)
        };
        let mut declarations = Vec::with_capacity(self.width() as usize);
        let element_levels = levels.to_vec();
        let family = at(arena, generic, element_levels.clone());
        declarations.push(Declaration::definition(0, universe, family));
        for case in 0..self.cases() {
            let fields = shape.field_types(arena, first, case);
            let data = PlainData::data_type(arena, first);
            let ty = fields
                .into_iter()
                .rev()
                .fold(data, |codomain, domain| pi(arena, domain, codomain));
            let value = at(arena, generic + 1 + case as u32, element_levels.clone());
            declarations.push(Declaration::definition(0, ty, value));
        }
        let mut recursor_levels = element_levels;
        recursor_levels.push(Level::Parameter(0));
        let mut body = instantiate_levels(arena, recursor_type, &recursor_levels).ok()?;
        for _ in 0..self.parameters {
            let crate::KernelTerm::Pi { codomain, .. } = arena.node(body) else {
                return None;
            };
            body = codomain.handle();
        }
        let ty = instantiate(arena, body, arguments);
        let value = at(arena, generic + 1 + self.cases() as u32, recursor_levels);
        declarations.push(Declaration::definition(1, ty, value));
        Some((shape, declarations))
    }
}

fn id_term(
    arena: &mut TermArena,
    ty: TermHandle,
    left: TermHandle,
    right: TermHandle,
) -> TermHandle {
    arena.insert(Term::Id { ty, left, right })
}

fn id_sym(
    arena: &mut TermArena,
    ty: TermHandle,
    x: TermHandle,
    y: TermHandle,
    p: TermHandle,
) -> TermHandle {
    let ty_1 = shift(arena, ty, 0, 1);
    let ty_2 = shift(arena, ty, 0, 2);
    let x_1 = shift(arena, x, 0, 1);
    let x_2 = shift(arena, x, 0, 2);
    let v0 = variable(arena, 0);
    let v1 = variable(arena, 1);
    let eq = id_term(arena, ty_1, x_1, v0);
    let goal = id_term(arena, ty_2, v1, x_2);
    let inner = lambda(arena, eq, goal);
    let motive = lambda(arena, ty, inner);
    let base = arena.insert(Term::Refl { ty, value: x });
    arena.insert(Term::IdEliminate {
        motive,
        base,
        endpoint: y,
        proof: p,
    })
}

fn id_trans(
    arena: &mut TermArena,
    type_term: TermHandle,
    x: TermHandle,
    y: TermHandle,
    z: TermHandle,
    p: TermHandle,
    q: TermHandle,
) -> TermHandle {
    let ty_1 = shift(arena, type_term, 0, 1);
    let ty_2 = shift(arena, type_term, 0, 2);
    let y_1 = shift(arena, y, 0, 1);
    let x_2 = shift(arena, x, 0, 2);
    let v0 = variable(arena, 0);
    let v1 = variable(arena, 1);
    let eq = id_term(arena, ty_1, y_1, v0);
    let goal = id_term(arena, ty_2, x_2, v1);
    let inner = lambda(arena, eq, goal);
    let motive = lambda(arena, type_term, inner);
    arena.insert(Term::IdEliminate {
        motive,
        base: p,
        endpoint: z,
        proof: q,
    })
}

/// `Id (Id ty y y) (id_trans (id_sym p) p) (refl y)`
fn id_cancel_left(
    arena: &mut TermArena,
    ty: TermHandle,
    x: TermHandle,
    y: TermHandle,
    p: TermHandle,
) -> TermHandle {
    let ty_1 = shift(arena, ty, 0, 1);
    let ty_2 = shift(arena, ty, 0, 2);
    let x_1 = shift(arena, x, 0, 1);
    let x_2 = shift(arena, x, 0, 2);
    let v0 = variable(arena, 0);
    let eq = id_term(arena, ty_1, x_1, v0);
    let y_var = variable(arena, 1);
    let p_var = variable(arena, 0);
    let reversed_identity_proof = id_sym(arena, ty_2, x_2, y_var, p_var);
    let left_term = id_trans(
        arena,
        ty_2,
        y_var,
        x_2,
        y_var,
        reversed_identity_proof,
        p_var,
    );
    let right_term = arena.insert(Term::Refl {
        ty: ty_2,
        value: y_var,
    });
    let eq_yy = id_term(arena, ty_2, y_var, y_var);
    let goal = id_term(arena, eq_yy, left_term, right_term);
    let inner = lambda(arena, eq, goal);
    let motive = lambda(arena, ty, inner);
    let refl_x = arena.insert(Term::Refl { ty, value: x });
    let eq_xx = id_term(arena, ty, x, x);
    let base = arena.insert(Term::Refl {
        ty: eq_xx,
        value: refl_x,
    });
    arena.insert(Term::IdEliminate {
        motive,
        base,
        endpoint: y,
        proof: p,
    })
}

fn ap(
    arena: &mut TermArena,
    dom: TermHandle,
    cod: TermHandle,
    function: TermHandle,
    x: TermHandle,
    y: TermHandle,
    p: TermHandle,
) -> TermHandle {
    let dom_1 = shift(arena, dom, 0, 1);
    let cod_2 = shift(arena, cod, 0, 2);
    let func_2 = shift(arena, function, 0, 2);
    let x_1 = shift(arena, x, 0, 1);
    let x_2 = shift(arena, x, 0, 2);
    let v0 = variable(arena, 0);
    let v1 = variable(arena, 1);
    let eq = id_term(arena, dom_1, x_1, v0);
    let fx = apply(arena, func_2, x_2);
    let fy = apply(arena, func_2, v1);
    let goal = id_term(arena, cod_2, fx, fy);
    let inner = lambda(arena, eq, goal);
    let motive = lambda(arena, dom, inner);
    let fx0 = apply(arena, function, x);
    let base = arena.insert(Term::Refl {
        ty: cod,
        value: fx0,
    });
    arena.insert(Term::IdEliminate {
        motive,
        base,
        endpoint: y,
        proof: p,
    })
}

fn congr_many(
    arena: &mut TermArena,
    argument_type: TermHandle,
    return_type: TermHandle,
    function: TermHandle,
    lefts: &[TermHandle],
    rights: &[TermHandle],
    proofs: &[TermHandle],
) -> TermHandle {
    let argument_types = vec![argument_type; lefts.len()];
    congr_many_typed(
        arena,
        &argument_types,
        return_type,
        function,
        lefts,
        rights,
        proofs,
    )
}

fn congr_many_typed(
    arena: &mut TermArena,
    argument_types: &[TermHandle],
    return_type: TermHandle,
    function: TermHandle,
    lefts: &[TermHandle],
    rights: &[TermHandle],
    proofs: &[TermHandle],
) -> TermHandle {
    debug_assert_eq!(argument_types.len(), lefts.len());
    debug_assert_eq!(lefts.len(), rights.len());
    debug_assert_eq!(lefts.len(), proofs.len());
    let mut accumulated: Option<TermHandle> = None;
    let start = arena.apply_arguments(function, lefts);
    let mut current_arguments = lefts.to_vec();
    for argument_index in 0..lefts.len() {
        let mut step_args: Vec<TermHandle> = current_arguments
            .iter()
            .map(|&arg_term| shift(arena, arg_term, 0, 1))
            .collect();
        step_args[argument_index] = variable(arena, 0);
        let shifted_term_1 = shift(arena, function, 0, 1);
        let step_body = arena.apply_arguments(shifted_term_1, &step_args);
        let step_fn = lambda(arena, argument_types[argument_index], step_body);
        let step = ap(
            arena,
            argument_types[argument_index],
            return_type,
            step_fn,
            lefts[argument_index],
            rights[argument_index],
            proofs[argument_index],
        );
        let mid = arena.apply_arguments(function, &current_arguments);
        current_arguments[argument_index] = rights[argument_index];
        let next = arena.apply_arguments(function, &current_arguments);
        accumulated = Some(match accumulated {
            None => step,
            Some(prev) => id_trans(arena, return_type, start, mid, next, prev, step),
        });
    }
    accumulated.unwrap_or_else(|| {
        arena.insert(Term::Refl {
            ty: return_type,
            value: start,
        })
    })
}

/// Hedberg's theorem: from a constant endomap `(f, constant)` on `Id ty x y`,
/// derives `Π (x y: ty) (p q: Id ty x y). Id (Id ty x y) p q`.
fn hedberg(
    arena: &mut TermArena,
    ty: TermHandle,
    term_handle: TermHandle,
    constant: TermHandle,
) -> TermHandle {
    let left_value = variable(arena, 3);
    let right_value = variable(arena, 2);
    let left_path = variable(arena, 1);
    let right_path = variable(arena, 0);
    let f_4 = shift(arena, term_handle, 0, 4);
    let c_4 = shift(arena, constant, 0, 4);
    let eq_xy = id_term(arena, ty, left_value, right_value);

    let left_inv = |arena: &mut TermArena, path: TermHandle| {
        let x_1 = variable(arena, 4);
        let x_2 = variable(arena, 5);
        let shifted_term_6 = shift(arena, term_handle, 0, 6);
        let y_0 = variable(arena, 0);
        let y_prime = variable(arena, 1);
        let p_prime = variable(arena, 0);
        let eq_xp = id_term(arena, ty, x_1, y_0);
        let eq_xp_2 = id_term(arena, ty, x_2, y_prime);
        let refl_x2 = arena.insert(Term::Refl { ty, value: x_2 });
        let fxx = arena.apply_arguments(shifted_term_6, &[x_2, x_2, refl_x2]);
        let reversed_self_equality = id_sym(arena, ty, x_2, x_2, fxx);
        let fxyp = arena.apply_arguments(shifted_term_6, &[x_2, y_prime, p_prime]);
        let left_term = id_trans(arena, ty, x_2, x_2, y_prime, reversed_self_equality, fxyp);
        let goal = id_term(arena, eq_xp_2, left_term, p_prime);
        let inner = lambda(arena, eq_xp, goal);
        let motive = lambda(arena, ty, inner);
        let refl_x = arena.insert(Term::Refl {
            ty,
            value: left_value,
        });
        let fxx0 = arena.apply_arguments(f_4, &[left_value, left_value, refl_x]);
        let base = id_cancel_left(arena, ty, left_value, left_value, fxx0);
        arena.insert(Term::IdEliminate {
            motive,
            base,
            endpoint: right_value,
            proof: path,
        })
    };

    let refl_x = arena.insert(Term::Refl {
        ty,
        value: left_value,
    });
    let fxx = arena.apply_arguments(f_4, &[left_value, left_value, refl_x]);
    let reversed_self_equality = id_sym(arena, ty, left_value, left_value, fxx);
    let fxyp = arena.apply_arguments(f_4, &[left_value, right_value, left_path]);
    let fxyq = arena.apply_arguments(f_4, &[left_value, right_value, right_path]);
    let lhs_p = id_trans(
        arena,
        ty,
        left_value,
        left_value,
        right_value,
        reversed_self_equality,
        fxyp,
    );
    let lhs_q = id_trans(
        arena,
        ty,
        left_value,
        left_value,
        right_value,
        reversed_self_equality,
        fxyq,
    );

    let inv_p = left_inv(arena, left_path);
    let step1 = id_sym(arena, eq_xy, lhs_p, left_path, inv_p);
    let const_pq = arena.apply_arguments(c_4, &[left_value, right_value, left_path, right_path]);
    let prepend = {
        let x_1 = variable(arena, 4);
        let y_1 = variable(arena, 3);
        let r_0 = variable(arena, 0);
        let sym_1 = shift(arena, reversed_self_equality, 0, 1);
        let body = id_trans(arena, ty, x_1, x_1, y_1, sym_1, r_0);
        lambda(arena, eq_xy, body)
    };
    let step2 = ap(arena, eq_xy, eq_xy, prepend, fxyp, fxyq, const_pq);
    let step3 = left_inv(arena, right_path);
    let step23 = id_trans(arena, eq_xy, lhs_p, lhs_q, right_path, step2, step3);
    let body = id_trans(arena, eq_xy, left_path, lhs_p, right_path, step1, step23);

    let v1 = variable(arena, 1);
    let v0 = variable(arena, 0);
    let eq_outer = id_term(arena, ty, v1, v0);
    let eq_outer_1 = shift(arena, eq_outer, 0, 1);
    let lam_q = lambda(arena, eq_outer_1, body);
    let lam_p = lambda(arena, eq_outer, lam_q);
    let lam_y = lambda(arena, ty, lam_p);
    lambda(arena, ty, lam_y)
}

#[cfg(test)]
#[path = "tests/plain_data.rs"]
mod tests;
