// Support for `reuse`: pairs a specialization with its generic check form
// (`Carried`, `CarriedForm`, `Selection`) and infers concrete type, width,
// extent, and value-parameter bindings (`Instantiation`) from lowered contracts.

use super::*;

/// The implementation chosen for one machine parameter of a generic body,
/// paired with its refinement proof.
///
/// The proof is a small wrapper module whose machine 1 has the requirement's
/// signature and calls the implementation once. Checking it verifies that the
/// requirement's `requires` imply the implementation's and the
/// implementation's `ensures` imply the requirement's (`machines.md`). Found
/// once per implementation, not per call site.
pub struct Selection<'a> {
    /// The requirement machine ID in the generic check form.
    pub requirement: MachineId,
    pub witness: &'a Elaboration,
    pub refinement: &'a Discharge,
}

/// Generic check forms that a stage 04 specialization can reuse proofs from
/// (one form, or one per branch of a finite family). Machine 1 of each form is
/// the generic body (`crate::lowering::elaborate_generic`). We match the first
/// form whose lowered body corresponds (`Carry::corresponds`), never by type
/// spelling.
pub struct Carried<'a> {
    pub specialization: MachineId,
    pub forms: Vec<CarriedForm<'a>>,
}

/// One generic check form, proved once against its requirements, plus the
/// chosen implementation for each machine parameter.
pub struct CarriedForm<'a> {
    pub generic: &'a Elaboration,
    pub found: &'a Discharge,
    pub selections: Vec<Selection<'a>>,
}

impl Carried<'_> {
    /// An index equality over static arguments has the same proof after exact
    /// substitution even when specialization folds calls out of the body.
    /// Local hypotheses would need their own proofs at the destination.
    pub(crate) fn index_identity(
        &self,
        tables: &MachineTables,
        kind: &ObligationKind,
        goal: &semantic_vocabulary::ClauseIdentity,
        lowered: &TerminalMachine,
        module: &terminal_psi::TerminalModule,
    ) -> Option<Discharged> {
        let entry = MachineId::new(1)?;
        let closed = tables.index_arguments.as_deref()?;
        self.forms.iter().find_map(|form| {
            let template = form.generic.tables.machines.get(entry)?;
            let open = template.index_arguments.as_deref()?;
            crate::generic_storage::declared(form.generic).ok()?;
            Instantiation::of(
                form.generic.module.machine(entry)?,
                template,
                form.generic
                    .value_parameters
                    .get(entry)
                    .copied()
                    .unwrap_or(0),
                lowered,
                tables,
                self.specialization,
                form.generic,
                module,
            )
            .ok()?;
            let checked = &form.found.machines.get(entry)?.verdicts;
            template.obligations.iter().find_map(|(id, row)| {
                if row.kind != *kind {
                    return None;
                }
                let Ok(Discharged::Identity(proof)) = checked.get(id)? else {
                    return None;
                };
                if !proof.citations.is_empty()
                    || !specialized_index(&proof.goal, open, goal, closed)
                {
                    return None;
                }
                Some(Discharged::SpecializedIndex(std::sync::Arc::new(
                    crate::SpecializedIndex {
                        generic: proof.as_ref().clone(),
                        goal: goal.clone(),
                    },
                )))
            })
        })
    }

    /// Builds a proof carrier from the first matching form, or returns `None`
    /// so the checker proves this specialization from scratch.
    pub(crate) fn carrier<'s>(
        &'s self,
        tables: &'s MachineTables,
        lowered: &'s TerminalMachine,
        module: &'s terminal_psi::TerminalModule,
    ) -> Option<Carry<'s>> {
        let template = MachineId::new(1)?;
        self.forms.iter().find_map(|form| {
            Carry::new(
                form.generic,
                form.found,
                template,
                self.specialization,
                &form.selections,
                tables,
                lowered,
                module,
            )
            .ok()
        })
    }
}

fn specialized_index(
    template: &semantic_vocabulary::ClauseIdentity,
    open: &terminal_check_tables::IndexArguments,
    goal: &semantic_vocabulary::ClauseIdentity,
    closed: &terminal_check_tables::IndexArguments,
) -> bool {
    use semantic_vocabulary::{ClauseCarrier, ClauseOperand};

    template.left == goal.left
        && template.right == goal.right
        && template.values.len() == goal.values.len()
        && template
            .values
            .iter()
            .zip(&goal.values)
            .all(|(before, after)| {
                if before.carrier != after.carrier
                    || !matches!(before.carrier, ClauseCarrier::Scalar(_))
                {
                    return false;
                }
                match (&before.operand, &after.operand) {
                    (
                        ClauseOperand::Application {
                            declaration: required,
                            arguments: inputs,
                        },
                        ClauseOperand::Application {
                            declaration: selected,
                            arguments: actuals,
                        },
                    ) => inputs == actuals && closed.operations.contains(&(*required, *selected)),
                    (
                        ClauseOperand::Scalar(term @ ScalarTerm::Value { .. }),
                        ClauseOperand::Scalar(actual),
                    ) => open.scalars.iter().any(|(symbol, value)| {
                        value == term
                            && closed
                                .scalars
                                .iter()
                                .any(|(binder, literal)| binder == symbol && literal == actual)
                    }),
                    (
                        ClauseOperand::Scalar(
                            term @ (ScalarTerm::Boolean(_)
                            | semantic_vocabulary::scalar_integer_literal!()),
                        ),
                        ClauseOperand::Scalar(actual),
                    ) => term == actual,
                    _ => false,
                }
            })
}

/// Replays proofs from a generic body onto one specialization and rechecks
/// every step in the kernel without running proof search.
///
/// `template` is the generic body in `generic`, already proved against its
/// requirement contracts (`found`). `specialization` is the same body in
/// `consumer` with concrete machine parameters. As in `reverify`, goals and
/// hypotheses come from the consumer's lowered program; only proof terms are
/// reused.
///
/// When a specialization keeps the requirement's public contract, we reuse its
/// call facts directly. When it exposes a different contract, the refinement
/// proof derives the missing fact, substituting call arguments and results. We
/// never match clauses across contracts by index; the kernel checks every
/// transferred conclusion and assumption against the consumer's goal.
///
/// Each generic value parameter (`const Units: u64`) is a formal in `template`
/// and a literal in `specialization`. `Instantiation::of` infers that literal
/// from the two lowered contracts alone (ignoring typed-tree spellings) and
/// substitutes it into carried proofs. A wrong literal simply fails kernel
/// checking against the specialization's own goals.
///
/// Returns per-obligation proof evidence only; `judge_compilation` still checks
/// every conformance wrapper emitted by preparation independently.
#[cfg(any(test, feature = "test-support"))]
pub fn reverify_specialization(
    generic_scope: &crate::ContractCheckingScope<'_>,
    found: &Discharge,
    template: MachineId,
    consumer_scope: &mut crate::ContractCheckingScope<'_>,
    specialization: MachineId,
    selections: &[Selection<'_>],
    _activity: &mut crate::ProofSearchActivity,
) -> Checked<Vec<(ObligationId, Checked<Evidence>)>> {
    let generic = generic_scope.source();
    crate::minted::width_questions_are_minted(generic)?;
    crate::minted::width_questions_are_minted(consumer_scope.source())?;
    let (formed, checking, _, _) = consumer_scope.checking();
    let module = formed.source();
    let tables = checking.machines.get_mut(specialization).ok_or_else(|| {
        refusal(
            RefusalReason::ForeignIdentity,
            specialization,
            Construct::Machine,
            "no such machine",
        )
    })?;
    let inhabitation = crate::discharge::prepare_inhabitation(module, specialization)?;
    crate::discharge::with_prepared_machine(
        formed,
        None,
        None,
        None,
        false,
        specialization,
        tables,
        &inhabitation,
        crate::minted::ClaimRows::Alone,
        |prepared, tables| {
            let tables = &*tables;
            let carry = Carry::new(
                generic,
                found,
                template,
                specialization,
                selections,
                tables,
                prepared.lowered,
                prepared.module,
            )?;
            let mut verdicts = Vec::new();
            for (obligation, row) in tables.obligations.iter() {
                // Ownership checks handle borrows and claims; replay only checks proof
                // goals.
                if row.kind.is_conserved()
                    || matches!(row.kind, ObligationKind::PublishedGuarantee { .. })
                {
                    continue;
                }
                let verdict = {
                    let mut goal_ctx = crate::discharge::GoalBuildContext {
                        module: prepared.module,
                        lowered: prepared.lowered,
                        storage: prepared.storage,
                        references: &mut *prepared.references,
                        id: specialization,
                        tables,
                        types: prepared.types,
                        ranking_bindings: prepared.ranking_bindings,
                        join_predicates: None,
                    };
                    crate::goal(&mut goal_ctx, obligation, &row.kind)
                }
                .and_then(|goal| {
                    carry.certify(
                        prepared.context,
                        prepared.graph,
                        obligation,
                        &row.kind,
                        row.created_at,
                        goal,
                    )
                });
                verdicts.push((obligation, verdict));
            }
            Ok(verdicts)
        },
    )
    .map(|(_, verdicts, _)| verdicts)
}

/// Maps value IDs from a generic body to one specialization. The generic body
/// lists the `authored` scalar formals first, then value parameters; later
/// values shift down by the number of value parameters.
pub(super) struct Instantiation {
    pub(super) owner: MachineId, // Generic template machine ID that owns parameterized integer widths.
    /// Concrete type bound to each rigid type parameter, inferred from paired
    /// values across both machines and required to agree everywhere.
    pub(super) types: Vec<(RigidType, TypeArgument)>,
    pub(super) authored: usize, // Count of specialization's runtime scalar formals (precede value params in generic).
    /// Literal bound to each value parameter in declaration order, or `None`
    /// if neither contract mentions it.
    pub(super) bound: Vec<Option<ScalarTerm>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TypeArgument {
    Scalar {
        scalar_type: ScalarType,
        storage: Option<StructuralTypeId>,
    },
    Structural(StructuralTypeId),
}

impl Instantiation {
    /// Infers value-parameter literals from the two lowered contracts so each
    /// `ensures` clause matches in order and `requires` clauses match in some
    /// permutation (literals can change canonical order). Refuses if no single
    /// instantiation makes the contracts agree.
    pub(super) fn of(
        generic: &TerminalMachine,
        generic_tables: &MachineTables,
        rigid: usize,
        specialization: &TerminalMachine,
        tables: &MachineTables,
        machine: MachineId,
        generic_source: &Elaboration,
        module: &terminal_psi::TerminalModule,
    ) -> Checked<Self> {
        let foreign = |detail| {
            Err(refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                detail,
            ))
        };
        let unsupported = |detail| {
            Err(refusal(
                RefusalReason::Unsupported,
                machine,
                Construct::Machine,
                detail,
            ))
        };
        let authored = specialization.parameters.len();
        if generic.parameters.len() != authored + rigid {
            return foreign("the specialization's formals are not the generic body's");
        }
        let mut found = Self {
            owner: generic.id,
            types: Vec::new(),
            authored,
            bound: vec![None; rigid],
        };
        // Bind each rigid type parameter from its paired specialized values;
        // conflicting types mean this is not a valid specialization.
        for (value, theirs) in generic_tables.values.iter() {
            let Some(parameter) = theirs.rigid else {
                continue;
            };
            let Some(mine) = (match found.moved(value) {
                Some(Moved::Value(mine)) => tables.values.get(mine),
                Some(Moved::Literal(_)) | None => None,
            }) else {
                return foreign("a value of a type parameter has no value in the specialization");
            };
            if !found.bind_type(
                parameter,
                TypeArgument::Scalar {
                    scalar_type: mine.scalar_type,
                    storage: None,
                },
            ) {
                return unsupported("one type parameter is two types in the specialization");
            }
        }
        // A width parameter may not appear in contract text. Bind it from
        // paired integer values first, then check every clause under that
        // binding. This only inspects the prepared specialization.
        for (value, theirs) in generic_tables.values.iter() {
            let Some(integer) = theirs.scalar_type.as_integer() else {
                continue;
            };
            let Some(semantic_vocabulary::IntegerWidth::Parameter(parameter)) = integer.width()
            else {
                continue;
            };
            if parameter.owner != generic.id {
                return foreign("a width belongs to another generic machine");
            }
            let Some(binder) = generic_tables.values.get(parameter.value) else {
                return foreign("a width has no binder in its generic machine");
            };
            let u64_type = semantic_vocabulary::IntegerType::new(
                semantic_vocabulary::IntegerSign::Unsigned,
                64,
            )
            .expect("u64 is a supported carrier");
            if binder.scalar_type != ScalarType::Integer(u64_type)
                || !matches!(
                    binder.origin,
                    terminal_check_tables::values::ValueOrigin::MachineParameter { .. }
                )
            {
                return foreign("a width binder is not the generic machine's u64 parameter");
            }
            let Some(Moved::Value(mine)) = found.moved(value) else {
                return foreign("a width-dependent value has no specialized value");
            };
            let Some(actual) = tables
                .values
                .get(mine)
                .and_then(|row| row.scalar_type.as_integer())
            else {
                return foreign("width-dependent integer specializes to a different type");
            };
            if integer.sign() != actual.sign() || integer.carrier() != actual.carrier() {
                return foreign("width application changes the integer type or sign");
            }
            let Some(bits) = actual.bits() else {
                return foreign("a width application is not closed before judgment");
            };
            let literal = ScalarTerm::integer(
                u64_type,
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(bits)),
            )
            .expect("a supported width fits u64");
            if !found.bind(parameter.value, literal) {
                return foreign(
                    "a width argument is absent or disagrees across the specialization",
                );
            }
        }
        // Borrowed inputs live in `structural_parameters`, not scalar rows,
        // and may be the only place an array-extent parameter appears.
        if generic.structural_parameters.len() != specialization.structural_parameters.len() {
            return foreign("the specialization changes the structural input telescope");
        }
        let mut visited = Vec::new();
        for (theirs, mine) in generic
            .structural_parameters
            .iter()
            .zip(&specialization.structural_parameters)
        {
            let mut paired = theirs.clone();
            paired.structural_type = mine.structural_type;
            if paired != *mine
                || !found.structural_type(
                    generic_source,
                    module,
                    generic,
                    theirs.structural_type,
                    mine.structural_type,
                    &mut visited,
                )
            {
                return foreign("a structural input does not match the instantiated generic input");
            }
        }
        match (&generic.result, &specialization.result) {
            (
                terminal_psi::TerminalMachineResult::Structural(theirs),
                terminal_psi::TerminalMachineResult::Structural(mine),
            ) => {
                let mut paired = theirs.clone();
                paired.structural_type = mine.structural_type;
                if paired != *mine
                    || !found.structural_type(
                        generic_source,
                        module,
                        generic,
                        theirs.structural_type,
                        mine.structural_type,
                        &mut visited,
                    )
                {
                    return foreign(
                        "a structural result does not match the instantiated generic result",
                    );
                }
            }
            (terminal_psi::TerminalMachineResult::Structural(_), _)
            | (_, terminal_psi::TerminalMachineResult::Structural(_)) => {
                return foreign("the specialization changes the structural result telescope");
            }
            (
                terminal_psi::TerminalMachineResult::Unit
                | terminal_psi::TerminalMachineResult::Scalar(..),
                terminal_psi::TerminalMachineResult::Unit
                | terminal_psi::TerminalMachineResult::Scalar(..),
            ) => {}
        }
        let (theirs, mine) = (&generic.contract, &specialization.contract);
        if (!theirs.membership_requires.is_empty()
            || !mine.membership_requires.is_empty()
            || !theirs.membership_ensures.is_empty()
            || !mine.membership_ensures.is_empty())
            && (!std::ptr::eq(&generic_source.module, module)
                || theirs.membership_requires != mine.membership_requires
                || theirs.membership_ensures != mine.membership_ensures)
        {
            // Domain memberships are module-local; without an exact match,
            // fall back to proving this specialization from scratch.
            return unsupported("domain memberships have no exact proof-reuse correspondence");
        }
        if rigid == 0 {
            return Ok(found);
        }
        // A specialization may require more than its generic body, such as
        // `raw == 41` when its only call passes a constant. Each requirement
        // of the generic body must still pair with one of the
        // specialization's; the extra ones only add hypotheses, and the
        // kernel rechecks every carried proof under the specialization's own.
        if theirs.ensures.len() > mine.ensures.len() || theirs.requires.len() > mine.requires.len()
        {
            return foreign("the specialization's contract is not the generic body's");
        }
        for (theirs, mine) in theirs.ensures.iter().zip(&mine.ensures) {
            if !found.unify(tables, &theirs.proposition, &mine.proposition) {
                return foreign("a guarantee of the specialization is not the generic body's");
            }
        }
        // Tries all permutations of `requires` clauses (factorial in count);
        // cap at 8 since real contracts have only a few.
        if theirs.requires.len() > 8 {
            return unsupported("too many requires clauses to pair");
        }
        let mut taken = vec![false; mine.requires.len()];
        if !found.pair(tables, &theirs.requires, &mine.requires, &mut taken) {
            return foreign("the requirements of the specialization are not the generic body's");
        }
        Ok(found)
    }

    /// Matches structural types under the same substitution as scalar clauses,
    /// inferring extents from concrete shapes rather than size or spelling.
    pub(super) fn structural_type(
        &mut self,
        generic_source: &Elaboration,
        module: &terminal_psi::TerminalModule,
        generic: &TerminalMachine,
        theirs: semantic_vocabulary::StructuralTypeId,
        mine: semantic_vocabulary::StructuralTypeId,
        visited: &mut Vec<(
            semantic_vocabulary::StructuralTypeId,
            semantic_vocabulary::StructuralTypeId,
        )>,
    ) -> bool {
        use terminal_psi::{ArrayExtent, StructuralMultiplicity, StructuralTypeShape as Shape};
        let generic_module = &generic_source.module;
        if visited.contains(&(theirs, mine)) {
            return true;
        }
        let (Some(theirs), Some(mine)) = (
            generic_module.structural_type(theirs),
            module.structural_type(mine),
        ) else {
            return false;
        };
        visited.push((theirs.id, mine.id));
        if matches!(theirs.shape, Shape::TypeParameter) {
            let Some(parameter) = generic_source
                .generic_storage
                .iter()
                .find(|binding| binding.storage == theirs.id)
            else {
                return false;
            };
            if matches!(mine.shape, Shape::TypeParameter)
                || (parameter.multiplicity != StructuralMultiplicity::Affine
                    && parameter.multiplicity != mine.multiplicity)
            {
                return false;
            }
            // A scalar behind a reference can also appear as a scalar formal;
            // both occurrences of the type parameter must agree.
            let argument = match mine.shape {
                Shape::PrimitiveScalar(scalar_type)
                    if mine.scalar_restriction.is_none()
                        && mine.quotient_carrier.is_none()
                        && mine.requires.is_empty() =>
                {
                    TypeArgument::Scalar {
                        scalar_type,
                        storage: Some(mine.id),
                    }
                }
                Shape::Opaque
                | Shape::BorrowingOpaque { .. }
                | Shape::Reference { .. }
                | Shape::PrimitiveScalar(_)
                | Shape::ByteSequence(_)
                | Shape::ElementView { .. }
                | Shape::Record { .. }
                | Shape::FixedArray { .. }
                | Shape::Sum { .. }
                | Shape::Mixed { .. }
                | Shape::TargetSum { .. }
                | Shape::AtomicCell(_)
                | Shape::TypeParameter => TypeArgument::Structural(mine.id),
            };
            return self.bind_type(RigidType(parameter.ordinal), argument);
        }
        if generic_module.identities.text(theirs.declaration_identity)
            != module.identities.text(mine.declaration_identity)
            || theirs.quotient_carrier.is_some()
            || mine.quotient_carrier.is_some()
            || theirs
                .scalar_restriction
                .as_ref()
                .and_then(|restriction| restriction.as_structural())
                .is_some()
            || mine
                .scalar_restriction
                .as_ref()
                .and_then(|restriction| restriction.as_structural())
                .is_some()
            || theirs.nominal_cleanup.is_some()
            || mine.nominal_cleanup.is_some()
        {
            return false;
        }
        // Ownership, cleanup, restrictions, and requirements must match
        // exactly; generated type identities may differ with const arguments.
        let mut paired = theirs.clone();
        paired.id = mine.id;
        paired.identity = mine.identity;
        paired.declaration_identity = mine.declaration_identity;
        paired.shape = mine.shape.clone();
        if paired != *mine {
            return false;
        }
        match (&theirs.shape, &mine.shape) {
            (Shape::PrimitiveScalar(theirs), Shape::PrimitiveScalar(mine)) => {
                self.scalar_type(*theirs) == Some(*mine)
            }
            (
                Shape::Reference {
                    referent: theirs,
                    access: expected_access,
                },
                Shape::Reference {
                    referent: mine,
                    access: actual_access,
                },
            ) if expected_access == actual_access => {
                self.structural_type(generic_source, module, generic, *theirs, *mine, visited)
            }
            (
                Shape::FixedArray {
                    element: theirs,
                    length,
                },
                Shape::FixedArray {
                    element: mine,
                    length: actual,
                },
            ) => {
                let same_length = match (*length, *actual) {
                    (ArrayExtent::Parameter { owner, value }, ArrayExtent::Literal(length))
                        if owner == generic.id =>
                    {
                        generic
                            .parameters
                            .iter()
                            .find(|parameter| parameter.id == value)
                            .and_then(|parameter| parameter.scalar_type.as_integer())
                            .and_then(|integer| {
                                ScalarTerm::integer(
                                    integer,
                                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(length)),
                                )
                                .ok()
                            })
                            .is_some_and(|literal| self.bind(value, literal))
                    }
                    (ArrayExtent::Literal(theirs), ArrayExtent::Literal(mine)) => theirs == mine,
                    _ => false,
                };
                same_length
                    && self.structural_type(
                        generic_source,
                        module,
                        generic,
                        *theirs,
                        *mine,
                        visited,
                    )
            }
            (Shape::Opaque | Shape::ByteSequence(_) | Shape::AtomicCell(_), _) => {
                theirs.shape == mine.shape
                    && generic_module.identities.text(theirs.identity)
                        == module.identities.text(mine.identity)
                    && generic_module.identities.text(theirs.declaration_identity)
                        == module.identities.text(mine.declaration_identity)
            }
            // Containers require recursive matching of children and nominal
            // arguments; equal local IDs are not enough.
            _ => false,
        }
    }

    pub(super) fn bind_type(&mut self, parameter: RigidType, argument: TypeArgument) -> bool {
        let Some((_, known)) = self.types.iter_mut().find(|(bound, _)| *bound == parameter) else {
            self.types.push((parameter, argument));
            return true;
        };
        match (*known, argument) {
            (
                TypeArgument::Scalar {
                    scalar_type,
                    storage,
                },
                TypeArgument::Scalar {
                    scalar_type: actual,
                    storage: actual_storage,
                },
            ) if scalar_type == actual
                && !storage.zip(actual_storage).is_some_and(
                    |(expected_storage, actual_storage)| expected_storage != actual_storage,
                ) =>
            {
                *known = TypeArgument::Scalar {
                    scalar_type,
                    storage: storage.or(actual_storage),
                };
                true
            }
            _ => *known == argument,
        }
    }

    pub(super) fn bind(&mut self, value: ValueId, literal: ScalarTerm) -> bool {
        let Some(position) = usize::try_from(value.get() - 1)
            .ok()
            .and_then(|position| position.checked_sub(self.authored))
        else {
            return false;
        };
        let Some(bound) = self.bound.get_mut(position) else {
            return false;
        };
        match bound {
            Some(previous) => *previous == literal,
            None => {
                *bound = Some(literal);
                true
            }
        }
    }

    pub(super) fn scalar_type(&self, scalar: ScalarType) -> Option<ScalarType> {
        let ScalarType::Integer(integer) = scalar else {
            return Some(scalar);
        };
        let Some(semantic_vocabulary::IntegerWidth::Parameter(parameter)) = integer.width() else {
            return Some(scalar);
        };
        if parameter.owner != self.owner {
            return None;
        }
        let Moved::Literal(semantic_vocabulary::IntegerValue::Unsigned(bits)) =
            self.moved(parameter.value)?
        else {
            return None;
        };
        let bits = u16::try_from(bits).ok()?;
        semantic_vocabulary::IntegerType::new(integer.sign(), bits)
            .ok()
            .map(ScalarType::Integer)
    }

    /// Backtracks to pair each clause in `theirs` with a distinct clause in
    /// `mine` under one instantiation, restoring `self.bound` on failure.
    pub(super) fn pair(
        &mut self,
        tables: &MachineTables,
        theirs: &[Proposition],
        mine: &[Proposition],
        taken: &mut [bool],
    ) -> bool {
        let Some((first, rest)) = theirs.split_first() else {
            return true;
        };
        for candidate in 0..mine.len() {
            if taken[candidate] {
                continue;
            }
            let saved = self.bound.clone();
            taken[candidate] = true;
            if self.unify(tables, first, &mine[candidate]) && self.pair(tables, rest, mine, taken) {
                return true;
            }
            taken[candidate] = false;
            self.bound = saved;
        }
        false
    }

    /// Checks whether `theirs` equals `mine` after substituting value
    /// parameters with literals, binding unbound parameters and checking
    /// already-bound ones for agreement.
    pub(super) fn unify(
        &mut self,
        tables: &MachineTables,
        theirs: &Proposition,
        mine: &Proposition,
    ) -> bool {
        let (mut generic_leaves, mut leaves) = (Vec::new(), Vec::new());
        if !leaf_terms(theirs, &mut generic_leaves) || !leaf_terms(mine, &mut leaves) {
            return false;
        }
        if generic_leaves.len() != leaves.len() {
            return false;
        }
        for (theirs, mine) in generic_leaves.into_iter().zip(leaves) {
            let (
                ScalarTerm::Value { id, scalar_type },
                ScalarTerm::Integer {
                    scalar_type: literal_type,
                    ..
                },
            ) = (theirs, mine)
            else {
                continue;
            };
            let Some(parameter) = usize::try_from(id.get() - 1)
                .ok()
                .and_then(|position| position.checked_sub(self.authored))
                .filter(|parameter| *parameter < self.bound.len())
            else {
                continue;
            };
            if *scalar_type != ScalarType::Integer(*literal_type) {
                return false;
            }
            match &self.bound[parameter] {
                None => self.bound[parameter] = Some(mine.clone()),
                Some(bound) if bound == mine => {}
                Some(_) => return false,
            }
        }
        // Leaf matching only proposes literals; transport the whole clause to
        // verify it actually equals `mine`.
        let moved = Transport {
            scalar_type: &|scalar| self.scalar_type(scalar),
            value: &|value, scalar_type| self.moved_as(tables, value, scalar_type),
            assumption: &|index, _| Ok(Cited::Index(index)),
            axiom: &|index| Ok(index),
        }
        .proposition(theirs);
        moved.as_ref() == Some(mine)
    }

    /// Maps a generic value ID to its specialized value ID or literal.
    pub(super) fn moved(&self, value: ValueId) -> Option<Moved> {
        let position = usize::try_from(value.get() - 1).ok()?;
        if position < self.authored {
            return Some(Moved::Value(value));
        }
        match self.bound.get(position - self.authored) {
            Some(Some(ScalarTerm::Integer { value, .. })) => Some(Moved::Literal(*value)),
            Some(_) => None,
            None => ValueId::new(value.get() - self.bound.len() as u64).map(Moved::Value),
        }
    }

    /// Like `moved`, but also checks that the target has type `scalar_type`.
    pub(super) fn moved_as(
        &self,
        tables: &MachineTables,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Option<Moved> {
        let scalar_type = self.scalar_type(scalar_type)?;
        match self.moved(value)? {
            Moved::Value(mine) => {
                (tables.values.get(mine)?.scalar_type == scalar_type).then_some(Moved::Value(mine))
            }
            Moved::Literal(literal) => {
                let position = usize::try_from(value.get() - 1).ok()? - self.authored;
                let Some(ScalarTerm::Integer {
                    scalar_type: bound_type,
                    ..
                }) = self.bound.get(position)?
                else {
                    return None;
                };
                (ScalarType::Integer(*bound_type) == scalar_type).then_some(Moved::Literal(literal))
            }
        }
    }
}

/// Collects value and literal leaf terms from a contract clause in fixed
/// structural order, returning `false` for unsupported clause forms.
pub(super) fn leaf_terms<'p>(proposition: &'p Proposition, out: &mut Vec<&'p ScalarTerm>) -> bool {
    pub(super) fn term<'p>(term: &'p ScalarTerm, out: &mut Vec<&'p ScalarTerm>) -> bool {
        match term {
            ScalarTerm::Value { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::IeeeFloatLiteral(_) => {
                out.push(term);
                true
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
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
    match proposition {
        Proposition::Truth | Proposition::Falsehood => true,
        Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
            clause.float_sources().all(|source| term(source, out))
        }
        Proposition::FloatIntegerConversion(clause) => {
            term(&clause.source, out) && term(&clause.result, out)
        }
        Proposition::IeeeFloatIntegerExact { source, .. }
        | Proposition::IntegerIeeeFloatExact { source, .. } => term(source, out),
        Proposition::Equal(left, right)
        | Proposition::LessThan(left, right)
        | Proposition::LessOrEqual(left, right) => term(left, out) && term(right, out),
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            parts.iter().all(|part| leaf_terms(part, out))
        }
        Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn elaborate_entry(source: &str) -> Elaboration {
        crate::test_pipeline::lower_generic_entry_with_core(source, "entry")
    }

    #[test]
    fn instantiation_classifies_mismatched_specializations_as_foreign_and_retains_pairing_cap() {
        let mut generic = elaborate_entry(
            r#"
machine entry(input: u32) -> u32
requires input <= 7u32
ensures result <= 7u32
{ input }
"#,
        );
        let found = crate::discharge(&mut generic, &mut Default::default()).unwrap();
        let entry_id = MachineId::new(1).unwrap();

        let carry_into = |generic: &mut Elaboration, found: &Discharge, spec_source: &str| {
            let mut consumer = elaborate_entry(spec_source);
            let mut activity = crate::ProofSearchActivity::default();
            let generic_scope = crate::prepare_contract_checking(generic, &mut activity).unwrap();
            let mut consumer_scope =
                crate::prepare_contract_checking(&mut consumer, &mut activity).unwrap();
            reverify_specialization(
                &generic_scope,
                found,
                entry_id,
                &mut consumer_scope,
                entry_id,
                &[],
                &mut activity,
            )
        };

        // Positive twin: matching specialization reuses the proof cleanly.
        assert!(
            carry_into(
                &mut generic,
                &found,
                "machine entry(input: u32) -> u32 requires input <= 7u32 ensures result <= 7u32 { input }"
            )
            .is_ok()
        );

        // Mismatched contract guarantee is refused by kernel re-verification.
        let bad_contract = carry_into(
            &mut generic,
            &found,
            "machine entry(input: u32) -> u32 requires input <= 7u32 ensures result <= 9u32 { input }",
        )
        .unwrap();
        assert!(
            bad_contract.iter().any(|(_, verdict)| verdict.is_err()),
            "mismatched guarantee must be refused: {bad_contract:?}"
        );

        // Mismatched formal count reports ForeignIdentity, not Unsupported.
        let bad_formals = carry_into(
            &mut generic,
            &found,
            "machine entry(input: u32, extra: u32) -> u32 requires input <= 7u32 ensures result <= 7u32 { input }",
        )
        .unwrap_err();
        assert_eq!(bad_formals.reason, RefusalReason::ForeignIdentity);
    }
}
