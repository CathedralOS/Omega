use super::*;

/// The implementation selected for one machine parameter of a generic body,
/// with the proof that it refines the requirement.
///
/// The proof is a conformance witness: a module whose machine 1 has the
/// requirement's formals, result and contract, and whose body is one call of
/// the implementation with those formals, returning its result. Discharging
/// it is the refinement check, by the route every machine takes: its call
/// requirements say the requirement's `requires` imply the implementation's,
/// and its guarantees say the implementation's `ensures` imply the
/// requirement's (machines.md, "Machines and contract refinement"). It is
/// found once per implementation, not once per use.
pub struct Selection<'a> {
    /// The requirement, as the generic check form names it.
    pub requirement: MachineId,
    pub witness: &'a Elaboration,
    pub refinement: &'a Discharge,
}

/// The check forms a machine stage 04 generated may take its certificates
/// from: the forms of the generic machine it specializes, one, or one per
/// alternative of a finite family. Machine 1 of each form is the generic
/// body (`crate::lowering::elaborate_generic`). The first form the
/// specialization corresponds to is the one it is; which form that is is
/// decided by the correspondence of the two lowered bodies
/// (`Carry::corresponds`), never by a type's spelling.
pub struct Carried<'a> {
    pub specialization: MachineId,
    pub forms: Vec<CarriedForm<'a>>,
}

/// One check form, discharged once against its requirements alone, and the
/// selection made for each machine parameter it names.
pub struct CarriedForm<'a> {
    pub generic: &'a Elaboration,
    pub found: &'a Discharge,
    pub selections: Vec<Selection<'a>>,
}

impl Carried<'_> {
    /// The carrier for this specialization from the first form it
    /// corresponds to; `None` when it corresponds to none. Then nothing is
    /// carried and the machine is decided as any closed machine is.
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

/// Carries the certificates of a generic body into one specialization of it
/// and has the kernel decide each again there. No search runs.
///
/// `template` is the body in `generic`, the generic check form, where it was
/// proved once against its requirements' contracts (`found`).
/// `specialization` is the same body in `consumer`, a concrete module in
/// which each machine parameter is the selected implementation. As in
/// `reverify`, each goal and its hypotheses are the consumer's own, computed
/// from its lowered program; only proofs are taken from elsewhere.
///
/// A certificate cites a judgment of the requirement's call. A routed
/// specialization keeps that public judgment, so its own identical call fact
/// is used directly. When the consumer instead exposes a different contract,
/// the existing refinement proof must derive the exact missing judgment.
/// Witness formals become this call's actuals and its result becomes this
/// call's result. Clause ordinals in different contracts are never treated as
/// correspondence; the final kernel still checks every moved conclusion and
/// assumption against this consumer's actual goal and hypotheses.
///
/// A value parameter of the generic body (`const Units: u64`) is one of its
/// formals there and a literal in the specialization, which stage 04 put
/// wherever the body named the binder. So each such formal in a carried
/// proof becomes that literal, and every other value keeps its place among
/// the values. Which literal is worked out here, from the two lowered
/// contracts alone (`Instantiation::of`): it is the one at which the generic
/// contract is the specialization's. The typed trees record the argument
/// only as its spelling, which is not read. The literal is only what the
/// proof is instantiated at: the goals and hypotheses it must then fit are
/// the specialization's own, so a wrong one yields a proof the kernel
/// refuses.
///
/// Returns only conditional mathematical evidence per obligation, not an
/// accepted compilation or proof of a selected implementation's identity.
/// `judge_compilation` independently judges every actual conformance witness
/// emitted by source preparation; carrying cannot replace that admission.
/// A proof with no matching premise refuses before kernel entry, and every
/// reconstructed candidate still reaches the consumer's actual kernel goal.
#[cfg(any(test, feature = "test-support"))]
pub fn reverify_specialization(
    generic_scope: &crate::ReplayScope<'_>,
    found: &Discharge,
    template: MachineId,
    consumer_scope: &mut crate::ReplayScope<'_>,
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
    let prepared = crate::prepare(formed, specialization, tables)?;
    let tables = &*tables;
    let lowered = crate::terminal_machine(&module.machines, specialization, specialization)?;
    let mut references = prepared.references(&module.types.structural_types);
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let storage = crate::places::Storage::new(
        specialization,
        lowered,
        module,
        formed.nominal_calls(),
        &prepared.graph,
        tables,
        &prepared.types,
        &type_index,
        &mut references,
    )?;
    let carry = Carry::new(
        generic,
        found,
        template,
        specialization,
        selections,
        tables,
        lowered,
        module,
    )?;
    let mut verdicts = Vec::new();
    for (obligation, row) in tables.obligations.iter() {
        // The ordinary ownership check accounts for loans and claims. This
        // replay only offers certificates for the proof questions.
        if row.kind.is_conserved() || matches!(row.kind, ObligationKind::PublishedGuarantee { .. })
        {
            continue;
        }
        let verdict = crate::goal(
            module,
            lowered,
            (&storage, &mut references),
            specialization,
            obligation,
            &row.kind,
            tables,
            &prepared.types,
            &prepared.ranking_bindings,
        )
        .and_then(|goal| {
            carry.certify(
                &prepared.context,
                &prepared.graph,
                obligation,
                &row.kind,
                row.created_at,
                goal,
            )
        });
        verdicts.push((obligation, verdict));
    }
    Ok(verdicts)
}

/// How the values of a generic body are the values of one specialization of
/// it. The generic body's scalar formals are the specialization's
/// (`authored` of them), then its value parameters; every value after those
/// is the specialization's value that many places earlier.
pub(super) struct Instantiation {
    pub(super) owner: MachineId,
    /// The concrete type the specialization has for each type parameter the
    /// generic body leaves rigid, read off the two machines' formals and
    /// result: each formal of a rigid type there is a formal of this type
    /// here, the same type at every one of them.
    pub(super) types: Vec<(RigidType, TypeArgument)>,
    pub(super) authored: usize,
    /// The literal each value parameter is in the specialization, in
    /// declaration order; `None` for one neither contract mentions, which
    /// no proof can then be moved through.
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
    /// Works the instantiation out from the two lowered contracts: the
    /// literals at which each `ensures` clause of `generic` is the
    /// specialization's clause at the same position, and its `requires`
    /// clauses are the specialization's, in some order (they are held in
    /// canonical order, which a literal in place of a formal can change).
    /// Refused when there is no such instantiation: `specialization` is then
    /// not that body's contract at any value of its parameters.
    #[allow(clippy::too_many_arguments)]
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
        let refuse = |detail| {
            Err(refusal(
                RefusalReason::Unsupported,
                machine,
                Construct::Machine,
                detail,
            ))
        };
        let authored = specialization.parameters.len();
        if generic.parameters.len() != authored + rigid {
            return refuse("the specialization's formals are not the generic body's");
        }
        let mut found = Self {
            owner: generic.id,
            types: Vec::new(),
            authored,
            bound: vec![None; rigid],
        };
        // The type each rigid type parameter is here: the type of the
        // specialization's value in the place of each value of it. Two
        // values of one parameter must agree, or the specialization is not
        // one application of the body.
        for (value, theirs) in generic_tables.values.iter() {
            let Some(parameter) = theirs.rigid else {
                continue;
            };
            let Some(mine) = (match found.moved(value) {
                Some(Moved::Value(mine)) => tables.values.get(mine),
                Some(Moved::Literal(_)) | None => None,
            }) else {
                return refuse("a value of a type parameter has no value in the specialization");
            };
            if !found.bind_type(
                parameter,
                TypeArgument::Scalar {
                    scalar_type: mine.scalar_type,
                    storage: None,
                },
            ) {
                return refuse("one type parameter is two types in the specialization");
            }
        }
        // A width can be absent from the textual guarantees. Bind it from
        // the paired value carriers first, then check every whole clause and
        // row under that same argument. This describes the already prepared
        // specialization; it never chooses a width for publication.
        for (value, theirs) in generic_tables.values.iter() {
            let Some(integer) = theirs.scalar_type.as_integer() else {
                continue;
            };
            let Some(semantic_vocabulary::IntegerWidth::Parameter(parameter)) = integer.width()
            else {
                continue;
            };
            if parameter.owner != generic.id {
                return refuse("a width belongs to another generic machine");
            }
            let Some(binder) = generic_tables.values.get(parameter.value) else {
                return refuse("a width has no binder in its generic machine");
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
                return refuse("a width binder is not the generic machine's u64 parameter");
            }
            let Some(Moved::Value(mine)) = found.moved(value) else {
                return refuse("a width-dependent value has no specialized value");
            };
            let Some(actual) = tables
                .values
                .get(mine)
                .and_then(|row| row.scalar_type.as_integer())
            else {
                return refuse("a width-dependent integer specializes to another carrier");
            };
            if integer.sign() != actual.sign() || integer.carrier() != actual.carrier() {
                return refuse("a width application changes the integer carrier or sign");
            }
            let Some(bits) = actual.bits() else {
                return refuse("a width application is not closed before judgment");
            };
            let literal = ScalarTerm::integer(
                u64_type,
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(bits)),
            )
            .expect("a supported width fits u64");
            if !found.bind(parameter.value, literal) {
                return refuse("a width argument is absent or disagrees across the specialization");
            }
        }
        // Borrowed inputs occupy the structural telescope, not scalar value
        // rows. Their exact shapes can be the only occurrences of an extent
        // binder, so pair those declarations before moving any certificate.
        if generic.structural_parameters.len() != specialization.structural_parameters.len() {
            return refuse("the specialization changes the structural input telescope");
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
                return refuse("a structural input does not match the instantiated generic input");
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
                    return refuse(
                        "a structural result does not match the instantiated generic result",
                    );
                }
            }
            (terminal_psi::TerminalMachineResult::Structural(_), _)
            | (_, terminal_psi::TerminalMachineResult::Structural(_)) => {
                return refuse("the specialization changes the structural result telescope");
            }
            _ => {}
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
            // Membership coordinates belong to one module. Without their exact
            // correspondence, carry nothing and prove this body normally.
            return refuse("domain memberships have no exact proof-reuse correspondence");
        }
        if rigid == 0 {
            return Ok(found);
        }
        if theirs.ensures.len() != mine.ensures.len()
            || theirs.requires.len() != mine.requires.len()
        {
            return refuse("the specialization's contract is not the generic body's");
        }
        for (theirs, mine) in theirs.ensures.iter().zip(&mine.ensures) {
            if !found.unify(tables, &theirs.proposition, &mine.proposition) {
                return refuse("a guarantee of the specialization is not the generic body's");
            }
        }
        // ponytail: tries every pairing of the `requires` clauses, which is
        // factorial in their number; contracts hold a handful.
        if theirs.requires.len() > 8 {
            return refuse("too many requires clauses to pair");
        }
        let mut taken = vec![false; mine.requires.len()];
        if !found.pair(tables, &theirs.requires, &mine.requires, &mut taken) {
            return refuse("the requirements of the specialization are not the generic body's");
        }
        Ok(found)
    }

    /// Relate structural declarations through the same substitution as scalar
    /// clauses. Extents are inferred from actual specialized shapes; neither
    /// equal storage size nor a matching type spelling supplies an argument.
    #[allow(clippy::too_many_arguments)]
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
            // A plain scalar behind a reference can also occur as a scalar
            // formal. Both uses of the binder must agree.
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
                _ => TypeArgument::Structural(mine.id),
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
        // Ownership, cleanup, restrictions and declaration requirements stay
        // exact. Generated shape identities may change with the const input.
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
                    access: a,
                },
                Shape::Reference {
                    referent: mine,
                    access: b,
                },
            ) if a == b => {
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
            // A container needs correspondence of every child and nominal
            // application. Equal local child IDs cannot establish that.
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
                && storage.zip(actual_storage).is_none_or(|(a, b)| a == b) =>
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

    /// Pairs each of `theirs` with a distinct clause of `mine` it is under
    /// one instantiation, extending `self.bound`; restores it on failure.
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

    /// Whether `theirs` is `mine` once each value parameter is a literal,
    /// binding the parameters `theirs` names to the literals `mine` has in
    /// their place. A parameter already bound must agree.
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
        // The leaves only propose the literals. That the whole clause is the
        // specialization's is decided by moving it.
        let moved = Transport {
            scalar_type: &|scalar| self.scalar_type(scalar),
            value: &|value, scalar_type| self.moved_as(tables, value, scalar_type),
            assumption: &|index, _| Ok(Cited::Index(index)),
            axiom: &|index| Ok(index),
        }
        .proposition(theirs);
        moved.as_ref() == Some(mine)
    }

    /// What the generic body's value `value` is in the specialization.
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

    /// `moved`, for a value that must have the type `scalar_type` there.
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

/// The value and literal terms of a contract clause, in one fixed order of
/// its structure; `false` for a form a contract clause of this subset does
/// not have. Two clauses of one shape list their terms position for
/// position.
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
            _ => false,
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
        _ => false,
    }
}
