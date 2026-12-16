/*
We keep the requests a whole-program pass could not serve as rows on the
declarations that hold them (`DeferredRefusal`, `record_deferred_refusal`), and
answer whether a declaration holds one (`deferred_refusal`).
*/

/*
Typing and typed preparation see a program together with every bundled
library. A request neither can serve yet (a call selected by the value it is
called on, for one) is very often written in a library declaration the program
never reaches. Refusing the program there would stop every program for a
construct nobody asked for, so the pass records the refusal on the declaration
instead and goes on.

The row is raised by whoever demands the declaration: the reader of a machine
reached from an entry or a Build selection, and the full check of a package,
which demands every declaration of its subject whether or not anything uses
it. A declaration with a row was never served, so no reader may treat it as
checked, published or callable, and none may read through it.
*/

use crate::source_state::TypedTrees;
use source_text::SourceSpan;
use symbols::{SymbolHandle, SymbolKind};

/*
Most rows are requests no pass serves yet: the program may be valid, and the
reader says it is not supported. A few are errors in every program of their
form, found where the whole program is seen but raised, like the others, only
where a reader demands the declaration. Such a row is a violation, and the
reader rejects the program for it (`DeferredRequest::is_violation`).

A violation row is raised even where the construct is never lowered, as a
statement after a call that never returns is not:
`wiki/spec/language/state_contracts.md`, "Statements after a call that never
returns": "Unreachable statements are still source ... an unknown machine name
or malformed type is an error wherever it appears."
*/

/// What a pass was asked for and does not serve yet, or a form that is an
/// error in every program (`is_violation`). Closed: a pass that starts
/// recording a new kind of refusal names it here.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, record_storage::Record)]
pub enum DeferredRequest {
    /// A call on a value, `value.method(..)`: which machine it enters is
    /// chosen from the receiver's type, and no pass makes that choice yet.
    ReceiverCallSelection,
    /// A call whose written name no declaration in scope answers, though
    /// something in the program has that name (a local holding a callable,
    /// an ambiguous import, a qualified path resolution does not follow).
    UnresolvedCallTarget,
    /// A call naming something that is not called this way: a machine reached
    /// through a value, or a declaration of a kind with no call form.
    UncallableCallTarget,
    /// An already resolved ordinary machine has a different complete result
    /// domain set from its receiving context (or the default empty set).
    CallResultDomainMismatch,
    /// A literal assigned to a place whose declared type typing does not
    /// compute: the literal is left without the type it must be built at.
    AssignmentLiteralDestination,
    /// A constructor whose field types typing does not select, such as one
    /// of generic data applied at arguments before that data is specialized.
    ConstructorFieldSelection,
    /// A type applied through the sealed layout-storage declaration: its
    /// layout is the result of evaluating a policy, and nothing evaluates
    /// one yet.
    LayoutPolicyStorage,
    /// A type written as an expression to evaluate.
    TypeExpressionEvaluation,
    /// An array whose extent is an expression or a compile-time call.
    ArrayExtentEvaluation,
    /// An expression that stands for the evaluated form of another one.
    MaterializedExpression,
    /// A call that applies static arguments (`relay::<u8>(..)`) which typed
    /// preparation's specialization pass does not bind or does not generate
    /// a machine for yet.
    StaticApplication,
    /// A domain cast, `value as =A -B +C`, whose operand's declared type
    /// typing does not read: a call result, a match or an unannotated local.
    DomainCastOperandType,
    /// A domain cast whose operand carries a compiler-owned domain or a
    /// constraint no declaration answered, which no entry can name yet.
    DomainCastUnnamedConstraint,
    /// A call of a mathematical definition with an argument built at its
    /// parameter's type (a constructor, string, array or match): the
    /// parameter has a mathematical type, and no pass lands a value there.
    MathematicalCallDestination,
    /// A call with an argument built at its parameter's type, whose callee's
    /// parameters typing does not select: a machine with no state, or a name
    /// several trait requirements share.
    CallParameterSelection,
    /// A membership fact, `value in Domain`, whose domain was written as a
    /// selection resolution left late-bound and typing does not bind yet.
    ContractMembershipSelection,
    /// A const argument of a type application that typing does not admit
    /// yet: the applied declaration's parameters are not ones typing finds
    /// for that many arguments, or the argument is a record or case value
    /// that is not typed against its declared data type.
    ConstArgumentAdmission,
    /// A call whose scoped source lookup found no visible declaration. A
    /// violation: "an unknown machine name ... is an error wherever it
    /// appears" (`state_contracts.md`).
    UndeclaredCallName,
    /// A value name, in a constant's initializer or a body, that resolution
    /// left unbound because its scoped lookup found no visible declaration.
    /// A violation, as for a call:
    /// resolution looks through locals, parameters, imports and qualified
    /// paths (`modules.md`, "Resolution"), and "name resolution ... [is]
    /// checked as usual" even where a statement never executes
    /// (`state_contracts.md`), so a name none of them answers is an error.
    UndeclaredValueName,
    /// A call written `Sum::Case(..)`, whose name is a case of the sum it is
    /// qualified by. A violation: "A sum value is written as a case
    /// literal", and "Cases, nested data and attached domains share their
    /// owner's member namespace; data does not own machine declarations.
    /// Collisions reject rather than selecting by priority"
    /// (`data_and_literals.md`), so no machine can have that name.
    CaseCalledAsMachine,
    /// A call written `Data::name(..)`, qualified by a data declaration,
    /// whose name resolves to nothing. A violation: "data does not own
    /// machine declarations" (`data_and_literals.md`), and codecs are
    /// "ordinary checked library-machine requirements" rather than
    /// compiler-synthesized members (`codecs.md`), so no machine can be
    /// reached through the data name.
    MachineCalledOnData,
    /// Applying these static arguments violates the selected declaration.
    InvalidStaticApplication,
    /// A written type name that selects no declaration of any kind where it
    /// is written. A violation, as for a call or value name: a name selects
    /// from the declarations visible at its use (`modules.md`, "Names and
    /// imports"), and none answers this one.
    UndeclaredTypeName,
}

impl DeferredRequest {
    /// Whether the row is an error in every program of its form, so the
    /// reader that demands its declaration rejects the program rather than
    /// calling it unsupported.
    pub const fn is_violation(self) -> bool {
        matches!(
            self,
            Self::UndeclaredCallName
                | Self::UndeclaredValueName
                | Self::UndeclaredTypeName
                | Self::CaseCalledAsMachine
                | Self::MachineCalledOnData
                | Self::CallResultDomainMismatch
                | Self::InvalidStaticApplication
        )
    }

    /// The construct as a refusal names it, after the word "declaration";
    /// for a violation, the rule the program breaks.
    pub const fn construct(self) -> &'static str {
        match self {
            Self::ReceiverCallSelection => {
                "holding a call selected by its receiver's type, which no pass serves yet"
            }
            Self::UnresolvedCallTarget => "holding a call whose name resolves to no declaration",
            Self::UncallableCallTarget => "holding a call of a target that is not called this way",
            Self::AssignmentLiteralDestination => {
                "holding a literal assigned to a place whose declared type is not computed yet"
            }
            Self::ConstructorFieldSelection => {
                "holding a constructor whose field types no pass selects yet"
            }
            Self::LayoutPolicyStorage => {
                "using a layout-policy storage type, which no pass evaluates yet"
            }
            Self::TypeExpressionEvaluation => {
                "using a type written as an expression, which no pass evaluates yet"
            }
            Self::ArrayExtentEvaluation => {
                "using an array with a computed extent, which no pass evaluates yet"
            }
            Self::MaterializedExpression => {
                "holding a materialized expression, whose evaluation no pass records yet"
            }
            Self::StaticApplication => {
                "holding a call whose static arguments no pass specializes yet"
            }
            Self::InvalidStaticApplication => "invalid static application",
            Self::DomainCastOperandType => {
                "holding a domain cast whose operand's declared type typing does not read yet"
            }
            Self::DomainCastUnnamedConstraint => {
                "holding a domain cast over a compiler-owned or unresolved domain, which no pass accounts for yet"
            }
            Self::MathematicalCallDestination => {
                "holding a mathematical call with an argument no pass builds at its parameter's type yet"
            }
            Self::CallParameterSelection => {
                "holding a call without selected call parameter types for argument construction"
            }
            Self::ContractMembershipSelection => {
                "holding a membership fact whose domain typing does not select yet"
            }
            Self::ConstArgumentAdmission => {
                "using a type application whose const argument typing does not admit yet"
            }
            Self::CallResultDomainMismatch => {
                "this call's declared result-domain set does not equal its expected result-domain set; without an expected result, a call selects the empty set"
            }
            Self::UndeclaredCallName => {
                "this call has no visible declaration in its source scope: an unknown machine name is an \
                 error wherever it appears, in a statement that never executes as in any other"
            }
            Self::UndeclaredValueName => {
                "this expression has no visible value declaration in its source scope: an unknown name is \
                 an error wherever it appears"
            }
            Self::UndeclaredTypeName => {
                "this type name has no visible declaration in its source scope, and an unknown \
                 type name is an error wherever it appears"
            }
            Self::CaseCalledAsMachine => {
                "this call names a case of a sum, and a case is not a machine: a sum value is \
                 written as a case literal, `Sum::Case { .. }`"
            }
            Self::MachineCalledOnData => {
                "this call is qualified by a data declaration, and data does not own machine \
                 declarations: call the machine through the module or package that declares it, \
                 such as a codec library's `encode`"
            }
        }
    }
}

/// One unserved request and the declaration that holds it.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct DeferredRefusal {
    /// The machine, trait requirement, data type or other declaration a
    /// reader demands as one unit.
    pub declaration: SymbolHandle,
    pub request: DeferredRequest,
    /// Where the request is written.
    pub source_span: SourceSpan,
    /// Diagnostic context only; admission still depends on `request`.
    pub detail: String,
    /// Every occurrence for which ordinary scoped lookup found no declaration.
    /// A diagnostic reports the first refusal, but source can acquire declarations
    /// between two occurrences in the same machine.
    missing_names: Vec<SourceSpan>,
    /// A qualified call for which this occurrence's ordinary lookup reported
    /// no visible declaration. Its requester can explain an unavailable import.
    pub unresolved_call_path: Option<Box<str>>,
}

// Recording and lookup must partition by the same complete symbol identity.
fn declaration_key(declaration: SymbolHandle) -> (u32, u32) {
    (declaration.arena_index(), declaration.generation())
}

impl TypedTrees {
    /// Records that `lexical_owner` holds a request no pass served. The row
    /// lands on the declaration a reader demands: a machine for anything
    /// inside one of its states, the lexical owner itself otherwise. Rows
    /// stay ordered by declaration, and a declaration keeps one row per kind
    /// of request, the first one recorded.
    pub fn record_deferred_refusal(
        &mut self,
        lexical_owner: SymbolHandle,
        request: DeferredRequest,
        source_span: SourceSpan,
    ) {
        self.record_deferred_refusal_with_detail(lexical_owner, request, source_span, "");
    }

    /// Retain a preparation failure beside its original owning declaration.
    /// An unused request remains data; demanding it reports the same cause.
    pub fn record_deferred_refusal_with_detail(
        &mut self,
        lexical_owner: SymbolHandle,
        request: DeferredRequest,
        source_span: SourceSpan,
        detail: impl Into<String>,
    ) {
        self.retain_refusal(lexical_owner, request, source_span, detail);
    }

    /// Retain the lookup result independently of how a reader diagnoses the request.
    pub fn record_missing_name(
        &mut self,
        lexical_owner: SymbolHandle,
        request: DeferredRequest,
        occurrence: SourceSpan,
        call_path: Option<Box<str>>,
    ) {
        let index = self.retain_refusal(lexical_owner, request, occurrence, "");
        let refusal = &mut self.deferred_refusals[index];
        if request == DeferredRequest::UndeclaredCallName && refusal.source_span == occurrence {
            refusal.unresolved_call_path = call_path;
        }
        let uses = &mut refusal.missing_names;
        let key = |site: &SourceSpan| (site.source_id.0, site.span.start, site.span.end);
        let target_key = key(&occurrence);
        if let Some(last_site) = uses.last() {
            match key(last_site).cmp(&target_key) {
                std::cmp::Ordering::Less => {
                    uses.push(occurrence);
                    return;
                }
                std::cmp::Ordering::Equal => return,
                std::cmp::Ordering::Greater => {}
            }
        }
        if let Err(position) = uses.binary_search_by_key(&target_key, key) {
            uses.insert(position, occurrence);
        }
    }

    #[cfg(test)]
    pub fn missing_name_uses(&self) -> impl Iterator<Item = (Option<SourceSpan>, SourceSpan)> + '_ {
        self.deferred_refusals
            .iter()
            .filter(|row| !row.missing_names.is_empty())
            .flat_map(|row| {
                let owner = self
                    .symbols
                    .symbols()
                    .nodes()
                    .is_valid(row.declaration)
                    .then(|| self.symbols.symbol_source_span(row.declaration))
                    .flatten();
                row.missing_names.iter().map(move |&site| (owner, site))
            })
    }

    fn retain_refusal(
        &mut self,
        lexical_owner: SymbolHandle,
        request: DeferredRequest,
        source_span: SourceSpan,
        detail: impl Into<String>,
    ) -> usize {
        let declaration = self.refusal_declaration(lexical_owner);
        let key = (declaration_key(declaration), request);
        let position = self
            .deferred_refusals
            .binary_search_by_key(&key, |row| (declaration_key(row.declaration), row.request));
        position.unwrap_or_else(|position| {
            self.deferred_refusals.insert(
                position,
                DeferredRefusal {
                    declaration,
                    request,
                    source_span,
                    detail: detail.into(),
                    missing_names: Vec::new(),
                    unresolved_call_path: None,
                },
            );
            position
        })
    }

    /// The row a reader raises for `declaration`, if it holds any: a
    /// violation when it holds one, because the program is then wrong
    /// whatever else is not served, else the first refusal in request order.
    pub fn deferred_refusal(&self, declaration: SymbolHandle) -> Option<&DeferredRefusal> {
        let mut rows = self.deferred_refusals_of(declaration);
        let first = rows.next()?;
        if first.request.is_violation() {
            return Some(first);
        }
        rows.find(|row| row.request.is_violation()).or(Some(first))
    }

    /// Every refusal recorded on `declaration`, ordered by request.
    pub fn deferred_refusals_of(
        &self,
        declaration: SymbolHandle,
    ) -> impl Iterator<Item = &DeferredRefusal> {
        let key = declaration_key(declaration);
        let start = self
            .deferred_refusals
            .partition_point(|row| declaration_key(row.declaration) < key);
        self.deferred_refusals
            .iter()
            .skip(start)
            .take_while(move |row| row.declaration == declaration)
    }

    /// The declaration a reader demands as one unit for anything owned by
    /// `lexical_owner`: the machine of a state, the owner itself otherwise.
    pub fn refusal_declaration(&self, lexical_owner: SymbolHandle) -> SymbolHandle {
        if !lexical_owner.is_valid() {
            return lexical_owner;
        }
        let symbol = self.symbols.get(lexical_owner);
        if symbol.kind == SymbolKind::State
            && symbol.parent.is_valid()
            && self.symbols.get(symbol.parent).kind == SymbolKind::Machine
        {
            return symbol.parent;
        }
        lexical_owner
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::SymbolNameRef;

    fn program() -> (TypedTrees, [SymbolHandle; 4]) {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("served")),
                (SymbolKind::Machine, SymbolNameRef::Static("holder")),
                (SymbolKind::Trait, SymbolNameRef::Static("Api")),
            ],
        );
        let holder = declarations.handle_at(1);
        let state = symbols
            .insert_children(holder, [(SymbolKind::State, SymbolNameRef::Static("run"))])
            .handle_at(0);
        let requirement = symbols
            .insert_children(
                declarations.handle_at(2),
                [(SymbolKind::State, SymbolNameRef::Static("call"))],
            )
            .handle_at(0);
        let program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        (
            program,
            [declarations.handle_at(0), holder, state, requirement],
        )
    }

    #[test]
    fn a_request_inside_a_state_refuses_its_machine_and_no_other_declaration() {
        let (mut program, [served, holder, state, _]) = program();
        program.record_deferred_refusal(
            state,
            DeferredRequest::ReceiverCallSelection,
            SourceSpan::default(),
        );
        let row = program.deferred_refusal(holder).expect("the holder's row");
        assert_eq!(row.request, DeferredRequest::ReceiverCallSelection);
        assert_eq!(row.declaration, holder);
        // The failing twin: a declaration without a request stays served,
        // and the state is not a declaration of its own.
        assert!(program.deferred_refusal(served).is_none());
        assert!(program.deferred_refusal(state).is_none());
    }

    #[test]
    fn a_requirement_keeps_its_own_row_and_repeats_record_once() {
        let (mut program, [_, holder, state, requirement]) = program();
        for _ in 0..2 {
            program.record_deferred_refusal(
                requirement,
                DeferredRequest::UnresolvedCallTarget,
                SourceSpan::default(),
            );
            program.record_deferred_refusal(
                state,
                DeferredRequest::UnresolvedCallTarget,
                SourceSpan::default(),
            );
            program.record_deferred_refusal(
                holder,
                DeferredRequest::ReceiverCallSelection,
                SourceSpan::default(),
            );
        }
        assert_eq!(program.deferred_refusals.len(), 3);
        assert_eq!(
            program.deferred_refusal(requirement).map(|row| row.request),
            Some(DeferredRequest::UnresolvedCallTarget)
        );
        // Rows of one declaration are ordered by request; the first is raised.
        assert_eq!(
            program.deferred_refusal(holder).map(|row| row.request),
            Some(DeferredRequest::ReceiverCallSelection)
        );
    }

    #[test]
    fn refusals_keep_the_first_source_and_request_order_across_many_declarations() {
        use source_text::{SourceId, Span};

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            (0..70).map(|position| {
                let name = SourceSpan::new(SourceId(1), Span::new(position, position + 1));
                (SymbolKind::Machine, SymbolNameRef::Source(name))
            }),
        );
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let original = SourceSpan::new(SourceId(1), Span::new(10, 20));
        let repeated = SourceSpan::new(SourceId(2), Span::new(10, 20));
        for position in (0..70).rev() {
            program.record_deferred_refusal(
                declarations.handle_at(position),
                DeferredRequest::StaticApplication,
                original,
            );
        }
        let selected = declarations.handle_at(65);
        for request in [
            DeferredRequest::StaticApplication,
            DeferredRequest::ReceiverCallSelection,
            DeferredRequest::UndeclaredTypeName,
            DeferredRequest::UndeclaredCallName,
        ] {
            program.record_deferred_refusal(selected, request, repeated);
        }
        assert_eq!(program.deferred_refusals.len(), 73);
        assert!(
            program
                .deferred_refusals_of(selected)
                .map(|row| (row.request, row.source_span))
                .eq([
                    (DeferredRequest::ReceiverCallSelection, repeated),
                    (DeferredRequest::StaticApplication, original),
                    (DeferredRequest::UndeclaredCallName, repeated),
                    (DeferredRequest::UndeclaredTypeName, repeated),
                ])
        );
        assert_eq!(
            program.deferred_refusal(selected).unwrap().request,
            DeferredRequest::UndeclaredCallName
        );
        for position in [0, 64, 66, 69] {
            let adjacent = program
                .deferred_refusal(declarations.handle_at(position))
                .unwrap();
            assert_eq!(adjacent.request, DeferredRequest::StaticApplication);
            assert_eq!(adjacent.source_span, original);
        }
        let reused = SymbolHandle::from_parts(selected.arena_index(), selected.generation() + 1);
        assert!(program.deferred_refusal(reused).is_none());
    }

    #[test]
    fn repeated_missing_names_keep_every_scoped_occurrence_and_one_diagnostic() {
        use source_text::{SourceId, Span};

        let span = |start| SourceSpan::new(SourceId(1), Span::new(start, start + 1));
        let mut symbols = SymbolTableBuilder::default();
        let owner = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Source(span(0)));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let request = DeferredRequest::UndeclaredCallName;
        // A refusal alone supplies no evidence that scoped lookup missed a name.
        program.record_deferred_refusal(owner, DeferredRequest::UnresolvedCallTarget, span(2));
        for site in [span(4), span(8), span(4)] {
            program.record_missing_name(owner, request, site, None);
        }

        assert_eq!(
            program.missing_name_uses().collect::<Vec<_>>(),
            [(Some(span(0)), span(4)), (Some(span(0)), span(8))]
        );
        let first = program.deferred_refusal(owner).unwrap();
        assert_eq!((first.request, first.source_span), (request, span(4)));
    }

    #[test]
    fn a_violation_is_raised_before_any_unserved_request_of_its_declaration() {
        let (mut program, [served, holder, state, _]) = program();
        for request in [
            DeferredRequest::ReceiverCallSelection,
            DeferredRequest::UndeclaredCallName,
            DeferredRequest::StaticApplication,
        ] {
            program.record_deferred_refusal(state, request, SourceSpan::default());
        }
        let raised = program.deferred_refusal(holder).expect("the holder's row");
        assert_eq!(raised.request, DeferredRequest::UndeclaredCallName);
        assert!(raised.request.is_violation());
        // The twin: a declaration holding only unserved requests raises the
        // first, which is no violation.
        program.record_deferred_refusal(
            served,
            DeferredRequest::UnresolvedCallTarget,
            SourceSpan::default(),
        );
        let unserved = program.deferred_refusal(served).expect("the served row");
        assert_eq!(unserved.request, DeferredRequest::UnresolvedCallTarget);
        assert!(!unserved.request.is_violation());

        program.record_deferred_refusal_with_detail(
            served,
            DeferredRequest::InvalidStaticApplication,
            SourceSpan::default(),
            "callback needs mutable access",
        );
        let invalid = program
            .deferred_refusal(served)
            .expect("the selected callback");
        assert!(invalid.request.is_violation());
        assert_eq!(invalid.detail, "callback needs mutable access");
    }
}
