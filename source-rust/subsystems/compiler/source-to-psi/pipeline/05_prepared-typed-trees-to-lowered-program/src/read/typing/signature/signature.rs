#[path = "definitions/data_types.rs"]
mod data_types;
mod expressions;
#[path = "definitions/functions.rs"]
mod functions;
#[path = "definitions/indexed_families.rs"]
mod indexed_families;
#[path = "laws/laws.rs"]
mod laws;
mod lifted_operations;
#[path = "definitions/named_data.rs"]
mod named_data;
#[path = "definitions/named_definitions.rs"]
mod named_definitions;
#[path = "laws/named_laws.rs"]
mod named_laws;
#[path = "laws/natural_order.rs"]
mod natural_order;
#[path = "definitions/quotients.rs"]
mod quotients;
mod recursion_fuel;
#[path = "laws/scripts.rs"]
mod scripts;
#[path = "laws/theorems_and_integers.rs"]
mod theorems_and_integers;
#[path = "definitions/value_types.rs"]
mod value_types;

use crate::read::refuse_at;
/*
Turns the mathematical declarations this reader has read into one kernel
signature (`terminal_check_tables::mathematics`).

Each entry refers only to earlier ones. Data becomes the declarations
`PlainData` gives it: its canonical trees, one definition per case and an
induction principle. A machine with a result becomes a definition: a body
that dispatches on one formal is that induction, whose branch for a case
binds the case's fields, and a call of the machine itself at such a field is
the recursion's result for it. A machine with no result states one law per
`ensures` equality. Its body is not a term: the calls it makes are recorded as
citations, a call of the law itself at a field of the dispatched case as the
induction hypothesis, and stage 06 builds the proof from them.

A machine that returns a value and states an equality is both: a definition,
and a law whose statement may name the machine's own result. Its citations
are every call, anywhere in the value it returns, of a machine that states a
law. A machine declared inside another that states nothing is read in place
where it is called, as a step of its parent's value or of its parent's
argument.

A record with no cases whose fields are all mathematical data is the product
of its fields' types. A record written from its fields is a tuple, a field is
a projection, in a body and in a clause alike, and a `let` in a body is the
term of its value. A clause states a field as the field's declaration applied
to a value, so the value may be a formal, a call or another field.

A `bool` formal or result is one entry equal to the kernel's `Two`, with
`false` and `true` its two values. A clause that uses a machine with a `bool`
result as a proposition states that its result is `true`.

A law's `requires` equalities are its premises. Its statement takes a proof
of each after its formals, and stage 06 proves each wherever the law is
cited.

A cited law is read before the law that cites it, and a law that reaches
itself through its citations is refused, so no statement can justify itself.
*/

use arena::IdTable;
use mathematical_kernel::{
    Declaration, GenericPlainData, GenericPlainField, IndexedCase, IndexedData, IndexedField,
    Level, PlainData, PlainField, Sort, Term, TermHandle, instantiate, shift,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ClauseCarrier, ClauseOperand, ClauseValue, IntegerMathTerm,
    IntegerValue, MachineId, Proposition, ScalarTerm, ScalarType, StructuralCaseId,
    StructuralCaseSubject, StructuralFieldId, StructuralTypeId,
};
use symbols::SymbolHandle;
use terminal_check_tables::mathematics::{
    Citation, DeclaredLaw, Evidence, FamilyLawCase, FunctionCases, IntegerPositions, Law, LawCase,
    LawProof, LawSplit, MathematicalSignature, OperandLicense, SignatureEntry, SignatureEntryKind,
    SplitSubject, operand_law,
};
use terminal_check_tables::{Checked, Construct, Refusal};

use crate::Unserved;
use crate::body::{
    AppliedHead, ArmGuard, Body, CallTarget, CaseSelector, Expression, ExpressionKind, Statement,
    Target, ValueType,
};
use crate::read::Program;
use crate::read::families::{
    EvidenceUse, FamilyDomain, FamilyRecord, FamilyTerm, FamilyTheorem, FamilyValue,
};
use crate::read::proof_stratum::TemplateField;
use crate::read::quotients::{LiftArgument, LiftedOperation};

/// The trait requirement a mathematical machine satisfies, read at the
/// trait's actual type arguments.
pub(crate) struct Satisfaction {
    machine: MachineId,
    declaring_trait: SymbolHandle,
    requirement: SymbolHandle,
    scope: Vec<ValueType>,
    /// The name after `as`, when the clause has one. Machines that satisfy
    /// one trait at the same type arguments under different names are
    /// different conformances: `combine as Nand` and `combine as And` are
    /// two operations, and a law proved for one says nothing of the other.
    group: Option<String>,
    ensures: Vec<Proposition>,
}

impl Program<'_> {
    /// Reads the requirement named by the machine's `satisfies` clause under
    /// that clause's type arguments. The requirement's equalities apply the
    /// trait's operations; the signature resolves each to its satisfier.
    pub(crate) fn satisfaction(&mut self, id: MachineId) -> Checked<Option<Satisfaction>> {
        let typed = self.typed;
        let unserved = |what| refuse_at(id, Unserved::Machine(what));
        let symbol = self.machine_symbol(id)?;
        let (machine, _) = self.declaration(id, symbol)?;
        let mut edges = typed.machine_trait_conformances(machine).into_iter();
        let Some(edge) = edges.next() else {
            return Ok(None);
        };
        if edges.next().is_some() {
            return Err(unserved(
                "mathematical machine satisfying several requirements",
            ));
        }
        if edge.external_binding.is_some()
            || edge.via_expression.is_valid()
            || !edge.trait_lifetime_arguments.is_empty()
        {
            return Err(unserved("`satisfies` clause with a binding or lifetimes"));
        }
        let Some(crate::source_state::machine::SatisfiedDeclaration::Trait {
            definition,
            requirement,
        }) = crate::source_state::machine::resolve_satisfied_declaration(typed, machine, edge)
        else {
            return Err(unserved(
                "`satisfies` clause that names no requirement of a trait",
            ));
        };
        let application =
            crate::source_state::trait_definition::AppliedTraitScope::from_machine_conformance(
                typed, machine, edge,
            )
            .ok_or_else(|| unserved("`satisfies` clause lost its trait application"))?;
        // The requirement is read as the trait wrote it, with each type
        // parameter standing for this application's argument.
        let scope = self.applied_scope(id, &application)?;
        let required = self
            .static_requirement_signature(id, requirement, scope.clone(), false, false)
            .map_err(|refusal| {
                self.read_failure_at(refusal, symbol, "the requirement it satisfies")
            })?;
        let own = self.machine_signature(id)?;
        if own.result.is_some()
            && (!required.ensures.is_empty() || required.has_structural_guarantees())
        {
            return Err(self.read_failure_at(
                unserved("operation requirement with a guarantee"),
                symbol,
                "the requirement it satisfies",
            ));
        }
        if required.parameters != own.parameters
            || required.result != own.result
            || !required.requires.is_empty()
            || !required.membership_requires.is_empty()
        {
            return Err(self.read_failure_at(
                unserved("member signature differs from its requirement's"),
                symbol,
                "the requirement it satisfies",
            ));
        }
        Ok(Some(Satisfaction {
            machine: id,
            declaring_trait: definition.symbol,
            requirement: self.requirement_template(requirement.symbol),
            scope: scope.values.into_iter().map(|(_, value)| value).collect(),
            group: edge.alias.as_ref().map(|alias| alias.as_str().to_owned()),
            ensures: required.ensures,
        }))
    }

    fn requirement_template(&self, requirement: SymbolHandle) -> SymbolHandle {
        self.typed
            .closed_requirement_application(requirement)
            .map_or(requirement, |row| row.template)
    }

    /// The signature of every mathematical machine read so far.
    pub(crate) fn mathematical_signature(
        &self,
        bodies: &IdTable<MachineId, Body>,
        satisfactions: &[Satisfaction],
        definitions: &[SymbolHandle],
    ) -> Result<MathematicalSignature, Vec<Refusal>> {
        let mut machines = IdTable::default();
        let mut functions = IdTable::default();
        for _ in self.symbols.iter() {
            machines.push(Read::Unread);
            functions.push(Read::Unread);
        }
        let mut converter = Converter {
            program: self,
            bodies,
            satisfactions,
            named_definitions: vec![Read::Unread; self.typed.mathematical_definitions().len()],
            signature: MathematicalSignature::default(),
            type_parameters: vec![None; self.mathematical_type_binders.len()],
            data: Vec::new(),
            boolean: None,
            function_types: Default::default(),
            machines,
            functions,
            fueled: Vec::new(),
            equations: Vec::new(),
            unfolding: None,
            within: None,
            result_as: None,
            callable_scope: Vec::new(),
            bound_values: Vec::new(),
            generic_premises: Vec::new(),
            held: Vec::new(),
            witness_functions: Vec::new(),
            pointwise_laws: Vec::new(),
            stating_premises: false,
            integers: None,
            families: Vec::new(),
            generic: Vec::new(),
            declaring: Vec::new(),
        };
        let mut refused = Vec::new();
        let diagnostic = MachineId::new(1).expect("1 is nonzero");
        // The kernel numbers its quotient declarations from zero, so they
        // come before everything else.
        if !self.quotients.is_empty() {
            for declaration in mathematical_kernel::quotient_scheme(&mut converter.signature.arena)
            {
                converter.push(
                    declaration,
                    SignatureEntryKind::Scheme,
                    "quotient".to_owned(),
                );
            }
        }
        // Data indexed by values needs an integer vocabulary for the indices.
        if !self.families.is_empty() {
            if let Err(refusal) = converter.declare_integers(diagnostic) {
                return Err(vec![refusal]);
            }
            for family in &self.families {
                if let Err(refusal) = converter.indexed_family(diagnostic, family) {
                    refused.push(self.read_failure_at(
                        refusal,
                        family.declaration,
                        "the mathematical declaration",
                    ));
                }
            }
        }
        for &record in &self.self_containing {
            // Data indexed by values was declared above.
            if self.families.iter().any(|family| family.record == record) {
                continue;
            }
            if let Err(refusal) = converter.data(diagnostic, record) {
                let declaration = self
                    .record_sources
                    .get(record)
                    .map_or_else(SymbolHandle::invalid, |source| source.declaration);
                refused.push(self.read_failure_at(
                    refusal,
                    declaration,
                    "the mathematical declaration",
                ));
            }
        }
        for &symbol in definitions {
            if let Err(refusal) = converter.named_definition(diagnostic, symbol) {
                refused.push(self.read_failure_at(refusal, symbol, "the mathematical definition"));
            }
        }
        // A law whose requirement states associativity or commutativity of
        // an operation is read before the other machines, and then one whose
        // requirement states distributivity of one operation over another. A
        // proof may only rest on statements that come before its own, so this
        // is what lets any other law regroup, reorder and expand under these
        // wherever the source declares them, and lets a distributivity law
        // regroup and reorder under the first ones.
        //
        // One type's laws may lean on another's: a pair of numbers adds by
        // adding its fields, so its laws need the numbers' laws first. The
        // conformances are taken in the order of the data they are about,
        // and data is declared after the data its fields hold.
        let mut ordered: Vec<(u32, &Satisfaction)> = satisfactions
            .iter()
            .map(|satisfaction| {
                let about = satisfaction
                    .scope
                    .iter()
                    .filter_map(|argument| match argument {
                        ValueType::Record(record, ..) => {
                            converter.data(satisfaction.machine, *record).ok()
                        }
                        _ => None,
                    })
                    .max();
                // A conformance about no readable data is refused where its
                // machines are declared; it sorts last here.
                (about.unwrap_or(u32::MAX), satisfaction)
            })
            .collect();
        ordered.sort_by_key(|(about, _)| *about);
        let mut first = Vec::new();
        let mut distributive: Vec<(u32, MachineId)> = Vec::new();
        let mut before = None;
        for (about, satisfaction) in ordered {
            // The distributivity laws of the conformances before this one.
            if before.is_some_and(|before| before != about) {
                for (_, id) in distributive.drain(..) {
                    let read = converter.declare(id);
                    first.push(id);
                    if let Err(refusal) = read {
                        let symbol = self
                            .symbols
                            .get(id)
                            .copied()
                            .unwrap_or_else(SymbolHandle::invalid);
                        refused.push(self.read_failure_at(
                            refusal,
                            symbol,
                            "the mathematical declaration",
                        ));
                    }
                }
            }
            before = Some(about);
            let id = satisfaction.machine;
            let read = match converter.requires_operand_law(satisfaction) {
                Ok(None) => continue,
                Ok(Some(terminal_check_tables::mathematics::OperandLaw::Distributes {
                    ..
                })) => {
                    distributive.push((about, id));
                    continue;
                }
                Ok(Some(_)) => converter.declare(id),
                Err(refusal) => {
                    if let Some(state @ Read::Unread) = converter.machines.get_mut(id) {
                        *state = Read::Refused;
                    }
                    Err(refusal)
                }
            };
            first.push(id);
            if let Err(refusal) = read {
                let symbol = self
                    .symbols
                    .get(id)
                    .copied()
                    .unwrap_or_else(SymbolHandle::invalid);
                refused.push(self.read_failure_at(refusal, symbol, "the mathematical declaration"));
            }
        }
        for (_, id) in distributive {
            let read = converter.declare(id);
            first.push(id);
            if let Err(refusal) = read {
                let symbol = self
                    .symbols
                    .get(id)
                    .copied()
                    .unwrap_or_else(SymbolHandle::invalid);
                refused.push(self.read_failure_at(refusal, symbol, "the mathematical declaration"));
            }
        }
        // An equivalence proof may use the carrier's arithmetic laws. Put
        // those statements before the quotient and its consumers.
        for quotient in &self.quotients {
            if let Err(refusal) = converter.data(diagnostic, quotient.record) {
                refused.push(self.read_failure_at(
                    refusal,
                    quotient.declaration,
                    "the mathematical declaration",
                ));
            }
        }
        for (id, symbol) in self.symbols.iter() {
            if first.contains(&id) {
                continue;
            }
            let read = converter.declare(id).map_err(|refusal| {
                self.read_failure_at(refusal, *symbol, "the mathematical declaration")
            });
            if let Err(refusal) = read {
                refused.push(refusal);
            }
        }
        // What the machines that run build of indexed data.
        for used in &self.evidence_uses {
            if let Err(refusal) = converter.evidence_laws(diagnostic, used) {
                refused.push(self.read_failure_at(refusal, used.machine, "the evidence"));
            }
        }
        // A machine that states no law means something only where a law
        // calls it. One that nothing calls would be left unread.
        for (id, symbol) in self.symbols.iter() {
            if matches!(
                converter.machines.get(id),
                Some(Read::Cites { called: false })
            ) {
                refused.push(self.read_failure_at(
                    unserved(
                        id,
                        "mathematical machine that states no law and that no law calls",
                    ),
                    *symbol,
                    "the mathematical declaration",
                ));
            }
        }
        if !refused.is_empty() {
            return Err(refused);
        }
        // The license is the declared conformance: the law and the
        // operations it speaks of satisfy requirements of one trait at the
        // same type arguments.
        let mut licenses = Vec::new();
        for satisfaction in satisfactions {
            let Some(Read::Laws(laws)) = converter.machines.get(satisfaction.machine) else {
                continue;
            };
            for &law in laws {
                let statement = converter.signature.laws[law as usize].statement;
                let stated = converter.signature.declarations[statement as usize].ty;
                let Some((operation, law)) = operand_law(&converter.signature.arena, stated) else {
                    continue;
                };
                let conforms = |operation: u32| {
                    satisfactions.iter().any(|other| {
                        other.declaring_trait == satisfaction.declaring_trait
                            && other.scope == satisfaction.scope
                            && other.group == satisfaction.group
                            && matches!(
                                converter.functions.get(other.machine),
                                Some(Read::Function(entry)) if *entry == operation
                            )
                    })
                };
                use terminal_check_tables::mathematics::OperandLaw;
                let over = match law {
                    OperandLaw::Distributes { over, .. } => Some(over),
                    OperandLaw::Commutes | OperandLaw::Associates { .. } => None,
                };
                if conforms(operation) && over.is_none_or(conforms) {
                    licenses.push(OperandLicense {
                        operation,
                        statement,
                        law,
                    });
                }
            }
        }
        licenses.sort_by_key(|license| license.statement);
        converter.signature.licenses = licenses;
        Ok(converter.signature)
    }
}

#[derive(Clone)]
enum Read {
    Unread,
    /// On the path being read: reaching it again is a cycle.
    Reading,
    Function(u32),
    /// The laws the machine states, by their index.
    Laws(Vec<u32>),
    /// A machine that states no law. Its body is read where a law calls it,
    /// with its formals standing for that call's arguments.
    Cites {
        called: bool,
    },
    /// An operation on a quotient, judged (`lifted`). A term that applies
    /// it reads its definition into `functions` (`lifted_function`).
    Lifted,
    Refused,
}

/// What a name of the body stands for, and whether it is a field of the
/// dispatched case: only such a term may carry a recursive call.
#[derive(Clone, Copy)]
struct Bound {
    term: TermHandle,
    field: Option<u32>,
    /// With `field`, a field that holds a function to the data applied to
    /// this argument: the child there, whose recursion is the field's
    /// hypothesis at the argument.
    applied: Option<TermHandle>,
}

struct Scope<'s> {
    /// What each formal stands for, by position.
    slots: &'s [Option<Bound>],
    /// The formal each slot of the body names: a dispatch reads its subject
    /// through a local bound to it.
    aliases: &'s [usize],
    /// The dispatched formal, the case being read and its fields.
    case: Option<(usize, usize, &'s [TermHandle])>,
    /// The machine whose body this is and, for each field of the case, the
    /// recursion's result for it.
    recursion: Option<Recursion<'s>>,
    /// How many fields the enclosing cases of a law bind: its terms are
    /// stated under the law's formals and then those fields.
    depth: u32,
    /// Whether `case` is the case of the recursion or induction. A case
    /// split inside one is not: the law at one of its fields is no
    /// hypothesis.
    induction: bool,
    /// Set where a body is read for its value.
    value: Option<&'s Valuing<'s>>,
}

/// A definition by cases read as the kernel's recursion: a call of the
/// machine, or of another machine of its group, at a field of the case is the
/// recursion's result at that field.
#[derive(Clone, Copy)]
struct Recursion<'s> {
    machine: MachineId,
    /// The dispatched formal.
    subject: usize,
    /// For each field of the case, the recursion's result there, if the
    /// field holds the data or another member of its block.
    results: &'s [Option<TermHandle>],
    /// For a definition by mutual recursion over a block of data: each
    /// machine defined with it, with the member it dispatches on and the
    /// formal that takes it. Empty otherwise.
    group: &'s [(MachineId, u32, usize)],
    /// For each field of the case, the member of the block it holds.
    members: &'s [Option<u32>],
}

impl Recursion<'_> {
    /// Whether a call of `callee` is the recursion, and if so, for a mutual
    /// group, the member it recurses on, and the formal of `callee` that
    /// takes the field it recurses at.
    fn calls(&self, callee: MachineId) -> Option<(Option<u32>, usize)> {
        if self.group.is_empty() {
            return (callee == self.machine).then_some((None, self.subject));
        }
        self.group
            .iter()
            .find(|(machine, ..)| *machine == callee)
            .map(|&(_, member, subject)| (Some(member), subject))
    }
}

/// How many variables `scope` binds inside the formals of the machine
/// being read, which a machine parameter, bound outside them, is past: the
/// fields of the enclosing cases of a law. A body read for its value has
/// its machine parameters in place (`by_cases` binds them in each branch).
fn callable_shift(scope: &Scope<'_>) -> u32 {
    if scope.value.is_some() {
        0
    } else {
        scope.depth
    }
}

/// What reading a body for its value needs beyond its names.
#[derive(Clone, Copy)]
struct Valuing<'s> {
    /// The machine being defined.
    owner: MachineId,
    /// The type of each variable in scope, outermost first. Each is closed.
    /// A dispatch is a definition of its own over its subject and all of
    /// these, so it needs them.
    context: &'s [TermHandle],
    /// The closed type of the value.
    result: TermHandle,
    /// How the machine being defined calls itself, when it recurses on fuel.
    fuel: Option<Fuel>,
    /// The machine's own premises, as terms of this scope.
    premises: &'s [TermHandle],
    /// For each enclosing dispatch, the equation between its subject and
    /// the case being read, as terms of this scope. A dispatch on a computed
    /// value such as `saturating_sub(b, a)` replaces the value by the case,
    /// so this is the only place the branch keeps what it knows. A call
    /// here owes its premises and descent under these as well.
    facts: &'s [TermHandle],
    /// What the bodies read so far have cited.
    cited: &'s [Citation],
}

/// A machine defined by recursion on fuel calls itself as the definition
/// with one unit less: `step` applied to the call's arguments. With no fuel
/// left there is no such definition and the call is `default`.
#[derive(Clone, Copy)]
struct Fuel {
    machine: MachineId,
    step: Option<TermHandle>,
    default: TermHandle,
    /// Set in the one reading of the body that owes each recursive call's
    /// descent: the body is read once per case of the fuel, and the
    /// obligation is the same in each.
    descent: Option<Descent>,
    /// Set where the body is read for the machine's recursive equation: a
    /// call is the definition over fuel `head` at the call's own ranked
    /// argument, the actual at `position`, which is the machine itself at
    /// the call's arguments.
    ranked: Option<(TermHandle, usize)>,
}

impl Fuel {
    /// The value of a recursive call at `actuals`, the machine parameters
    /// passed and then the arguments.
    fn call(
        &self,
        arena: &mut mathematical_kernel::TermArena,
        actuals: &[TermHandle],
    ) -> TermHandle {
        if let Some((head, position)) = self.ranked {
            let mut operands = vec![actuals[position]];
            operands.extend_from_slice(actuals);
            return arena.apply_arguments(head, &operands);
        }
        match self.step {
            Some(step) => arena.apply_arguments(step, actuals),
            None => self.default,
        }
    }
}

/// What the guard of a unit of fuel reads, as terms of the body's scope.
#[derive(Clone, Copy)]
struct Guard {
    /// The entries of the ranked formal's data and of its truncated
    /// subtraction.
    data: u32,
    order: u32,
    /// The closed result type.
    result: TermHandle,
    /// The caller's ranked formal and the rest of the fuel.
    ranked: TermHandle,
    rest: TermHandle,
    /// The definition at the rest of the fuel, over every argument.
    step: TermHandle,
    /// How many arguments it takes: machine parameters, then formals.
    all: u32,
}

/// What a recursive call cites in a script the compiler reads from a body
/// for a law of its own: the recursive equation of a machine on fuel
/// (`Converter::equation`), in one case of its ranked formal, or the
/// induction on fuel of a law that cites itself at a computed natural
/// (`Converter::within`), in one case of the fuel.
#[derive(Clone, Copy)]
struct Unfolding {
    machine: MachineId,
    /// The position of the ranked formal among the machine's formals, and
    /// how many formals it has.
    measure: usize,
    formals: usize,
    /// For the equation, the statement entry of the machine's fuel bound.
    /// The statement entries of the order's lemmas: for the equation,
    /// `not_succ_le_zero` and `le_of_succ_le_succ`; for the induction,
    /// `not_lt_of_le_zero` and `le_of_lt_of_sub_between`.
    bound: Option<u32>,
    exhausted: u32,
    step: u32,
    /// Whether this is the case of a successor: for the equation, of the
    /// ranked formal, `S p` with `p` the outermost variable the case binds;
    /// for the induction, of the fuel `S k`, with `k` that variable and the
    /// guard's `w` the next. Otherwise the case of zero.
    successor: bool,
}

/// The induction on fuel of a law that cites itself at a computed natural
/// (`Converter::within`): the entries of the ranked formal's data and its
/// truncated subtraction, the ranked formal's position, the scripts of the
/// fuel's zero and of a unit of fuel whose guard runs the body, and the
/// statement entry of `sub_self`.
struct Within {
    data: u32,
    order: u32,
    measure: usize,
    zero: LawCase,
    successor: LawCase,
    sub_self: u32,
}

/// A law of the natural order that the laws stated for a machine on fuel
/// cite: the name core gives it and its exact statement, under `formals`
/// natural formals.
struct NaturalLemma<'l> {
    name: &'static str,
    formals: usize,
    premises: &'l [TermHandle],
    goal: TermHandle,
    /// The refusal of data whose order lacks it.
    refused: &'static str,
}

/// What a recursive call at a computed natural owes: its ranked argument
/// `next` strictly below the caller's ranked formal `ranked` in natural
/// order, spelled as core spells it, `saturating_sub(Succ(next), ranked) =
/// Zero` (`wiki/spec/language/termination.md`, "Computed recursive arguments
/// in proofs").
#[derive(Clone, Copy)]
struct Descent {
    /// The position of the ranked formal among the machine's formals.
    measure: usize,
    /// The caller's ranked formal, as a term of the body's scope.
    ranked: TermHandle,
    /// The entry of the ranked formal's data.
    nat: u32,
}

/// How an operation on a quotient passes its formals to the operation on
/// representatives (`Converter::lift_shape`).
struct LiftShape {
    /// The operation on representatives.
    operation: MachineId,
    /// The type and entry of each formal of the operation on classes.
    formals: Vec<(TermHandle, u32)>,
    /// The type and entry of each parameter of the operation on
    /// representatives.
    parameters: Vec<(TermHandle, u32)>,
    /// For each formal, the parameter it is passed to, when the operation
    /// passes each formal to exactly one parameter as it is.
    receives: Option<Vec<usize>>,
    /// For each parameter, the carrier and relation of the quotient its
    /// formal is a class of, when it is one. Only a formal passed as it is
    /// may be a class.
    classes: Vec<Option<(u32, u32)>>,
    /// The result type of the operation on classes, and its entry.
    result: TermHandle,
    result_entry: u32,
    /// The quotient the result is a class of, when it is one.
    result_class: Option<(u32, u32)>,
    /// The entry of the operation on representatives' definition.
    defined: u32,
}

/// The machine a definition is being read for.
struct Defining<'d> {
    id: MachineId,
    symbol: SymbolHandle,
    name: &'d str,
    formals: &'d [(TermHandle, u32)],
    /// The type of each machine parameter of a generic machine, bound
    /// before its formals.
    callables: &'d [TermHandle],
    result: TermHandle,
    premises: &'d [TermHandle],
}

#[derive(Clone, Copy)]
struct HeldPremise {
    ty: TermHandle,
    /// Present in a definition or theorem that can use the proof as a value.
    proof: Option<TermHandle>,
}

struct Converter<'p, 't> {
    type_parameters: Vec<Option<u32>>,
    program: &'p Program<'t>,
    bodies: &'p IdTable<MachineId, Body>,
    satisfactions: &'p [Satisfaction],
    signature: MathematicalSignature,
    named_definitions: Vec<Read>,
    /// Each data record with its entry, in the order they were declared.
    data: Vec<(StructuralTypeId, u32)>,
    /// The entry of `bool`, once a machine has a Boolean formal or result.
    boolean: Option<u32>,
    /// The mathematical function fields actually declared in this signature.
    function_types: Vec<(semantic_vocabulary::CallableContractId, u32)>,
    /// Each machine as a law, or as a machine that only cites.
    machines: IdTable<MachineId, Read>,
    /// Each machine with a result as a definition. A machine that returns a
    /// value and states a law has a row in both tables.
    functions: IdTable<MachineId, Read>,
    /// Each machine defined by recursion on fuel: the entry of the
    /// definition over the fuel, the entry of the fuel's data and the
    /// formal the machine takes its fuel from.
    fueled: Vec<(MachineId, u32, u32, u32)>,
    /// Each machine defined on fuel with the statement entry of its
    /// recursive equation, which a law citing the machine cites too.
    equations: Vec<(MachineId, u32)>,
    /// While the script of a machine's recursive equation is read: what a
    /// recursive call in it cites.
    unfolding: Option<Unfolding>,
    /// Set by `script` when the law it reads cites itself at a computed
    /// natural: what `read_laws` states the law's induction on fuel with.
    within: Option<Within>,
    /// While a law is read for its induction on fuel: the machine and the
    /// term its clauses' `result` stands for.
    result_as: Option<(MachineId, TermHandle)>,
    /// The machine parameters of the generic machine being read, each as
    /// the variable it is under that machine's formals.
    callable_scope: Vec<(SymbolHandle, TermHandle)>,
    /// The values the for-every propositions being read bind, each with the
    /// place its clause names it by and the variable it is under the
    /// formals (`Proposition::Universal`).
    bound_values: Vec<(semantic_vocabulary::PlaceId, TermHandle)>,
    /// The premises of each generic machine read so far, as terms under
    /// its machine parameters and formals: what a call of it owes.
    generic_premises: Vec<(MachineId, Vec<TermHandle>)>,
    /// The premises of the machine being read that are read so far, as
    /// terms under its formals: what a clause of it may rest a call on.
    held: Vec<HeldPremise>,
    witness_functions: Vec<MachineId>,
    /// Each theorem law sealed as pointwise, with the entry of the statement
    /// it was sealed to (`pointwise`): the statement its users cite.
    pointwise_laws: Vec<(u32, u32)>,
    /// Set while a called machine's premises are stated at a call's
    /// arguments: what those premises themselves call was owed where that
    /// machine was declared.
    stating_premises: bool,
    /// The integer vocabulary, declared when the program has data indexed
    /// by values.
    integers: Option<proof_admission::SourceIntegerTheory>,
    /// Each data declaration indexed by values, as it was declared.
    families: Vec<FamilyDeclared>,
    /// Each generic data declaration declared so far: its symbol, the entry
    /// of its inductive former and its fields.
    generic: Vec<(SymbolHandle, u32, GenericPlainData)>,
    /// The data records being declared, outermost first, while their
    /// payload types are read.
    declaring: Vec<StructuralTypeId>,
}

/// Data indexed by values in the signature: where its family is, and what
/// each case requires and holds, under one binder per index and then one
/// per payload value.
#[derive(Clone)]
struct FamilyDeclared {
    record: StructuralTypeId,
    /// Its position in `MathematicalSignature::families`.
    family: u32,
    cases: Vec<FamilyCaseTerms>,
}

#[derive(Clone)]
struct FamilyCaseTerms {
    payload: u32,
    constraints: Vec<TermHandle>,
    /// For each child, the index it sits at, one term per index.
    children: Vec<Vec<TermHandle>>,
}

/// What the scalars of a clause over indexed data stand for: index `i` is
/// the value numbered `i + 1`, and a payload value is a field of the one
/// case in scope.
struct Integers<'e> {
    indices: &'e [TermHandle],
    payload: Option<(StructuralCaseId, &'e [(StructuralFieldId, TermHandle)])>,
    /// Each index or payload value that is data, as the input a clause
    /// names it by and the term it is.
    inputs: &'e [(StructuralCaseSubject, TermHandle)],
}

fn unserved(id: MachineId, what: &'static str) -> Refusal {
    refuse_at(id, Unserved::Machine(what))
}

/// The slot each slot of a body stands for, following every local bound to
/// another slot, and the statements that remain.
fn spine(body: &Body) -> (Vec<usize>, Vec<&Statement>) {
    let mut aliases: Vec<usize> = (0..body.slots.len()).collect();
    let mut statements = Vec::with_capacity(body.statements.len());
    for statement in &body.statements {
        match statement {
            Statement::Bind { slot, value }
                if matches!(value.kind, ExpressionKind::Slot(source) if source < aliases.len())
                    && *slot < aliases.len() =>
            {
                let ExpressionKind::Slot(source) = value.kind else {
                    unreachable!("matched above")
                };
                aliases[*slot] = aliases[source];
            }
            other => statements.push(other),
        }
    }
    (aliases, statements)
}

fn index(id: MachineId, length: usize) -> Checked<u32> {
    u32::try_from(length).map_err(|_| unserved(id, "mathematical signature index overflow"))
}

impl<'p> Converter<'p, '_> {
    /// The body `read_bodies` read for `machine`. A row whose signature was
    /// refused has none, so the reader refuses it here, once.
    fn body(&self, machine: MachineId) -> Checked<&'p Body> {
        self.bodies
            .get(machine)
            .ok_or_else(|| unserved(machine, "mathematical machine has no read body"))
    }

    fn constant(&mut self, declaration: u32) -> TermHandle {
        self.signature.arena.insert(Term::Constant {
            declaration,
            levels: Vec::new(),
        })
    }

    fn variables(&mut self, count: usize) -> Vec<TermHandle> {
        (0..count)
            .rev()
            .map(|index| self.variable(index as u32))
            .collect()
    }

    /// While reading a term, keep its ordinary formals at their source
    /// positions. Proof variables are outside them until the complete term
    /// tells us which functions actually take proof arguments.
    fn witness_variables(&mut self, values: usize, proofs: usize) -> Vec<TermHandle> {
        (0..proofs)
            .rev()
            .map(|at| self.variable((values + at) as u32))
            .collect()
    }

    fn uses_witness(&self, term: TermHandle, values: usize, proofs: usize) -> bool {
        (0..proofs).any(|at| {
            self.signature
                .arena
                .contains_free_variable(term, (values + at) as u32)
        })
    }

    /// Put the proofs after the values, where their dependent types can
    /// name all the operands. The resulting body is under both telescopes.
    fn under_premises(
        &mut self,
        term: TermHandle,
        values: usize,
        proofs: usize,
        available: usize,
    ) -> TermHandle {
        if !self.uses_witness(term, values, proofs) {
            return shift(&mut self.signature.arena, term, 0, available as u32);
        }
        let mut actuals = self.variables(available);
        // Only earlier requires clauses have witnesses at this point.
        // A reference to any later witness must fail kernel checking.
        actuals.resize(proofs, self.signature.arena.insert(Term::Dummy));
        actuals.extend(self.witness_variables(available, values));
        instantiate(&mut self.signature.arena, term, &actuals)
    }

    fn premise_witness(&self, id: MachineId, goal: TermHandle) -> Checked<TermHandle> {
        self.held
            .iter()
            .find(|held| self.signature.arena.structurally_equal(held.ty, goal))
            .and_then(|held| held.proof)
            .ok_or_else(|| unserved(id, "record evidence requires a proof of this exact premise"))
    }

    fn variable(&mut self, index: u32) -> TermHandle {
        self.signature.arena.insert(Term::Variable(index))
    }

    fn name(&self, symbol: SymbolHandle) -> String {
        self.program.typed.symbols.name(symbol).to_owned()
    }

    fn push(&mut self, declaration: Declaration, kind: SignatureEntryKind, name: String) -> u32 {
        let position = self.signature.declarations.len() as u32;
        self.signature.declarations.push(declaration);
        self.signature.entries.push(SignatureEntry { kind, name });
        position
    }
}
