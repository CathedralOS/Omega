/*
    Semantic-home and owner-local duplicate checks for direct machine token
    bindings.

    One declaration binds at most one fixed token, and distinct operand shapes
    may share a token; a second direct binding of the same token for the same
    owner and operand shape rejects at that second declaration
    ([expressions: machine token binding](../../../../../../../../../wiki/spec/language/expressions.md)).
    The owner is the attached data declaration, or the declaring module for a
    free machine. Shapes compare by resolved symbol identity, so the check runs
    after every selection has settled and a same-leaf type from another module
    never collides.

    A closed direct family is published only by its semantic-home owner
    ([operator families](../../../../../../../../../wiki/spec/language/expressions.md#operator-families)).
    Use sites select by operand types alone, so every binding that survives
    this module must carry its home in its operand tuple: an attached binding
    (`machine + Vec2::add`) must take `Vec2` somewhere in its telescope, and a
    free binding must name at least one declared type or domain. A telescope
    of bare compiler-owned primitives has no declaration-owned home, so
    `machine + add(left: u8, right: u8)` would inject into `u8`'s closed
    family and rejects here rather than becoming a candidate at every `u8 +`.
    That primitive-family rule binds every introducer -- direct machines,
    `operator` declarations and `boundary` requirement slots -- because each
    becomes a candidate for the token at a use site, and a provider-supplied
    slot replaces the primitive meaning just as a checked body would. Only
    the core semantic-home owner, the toolchain sources, publishes primitive
    operator meanings; compiler policy qualifiers such as `Wrapping` are not
    declared domains and supply no home.

    Ownership is package-scoped, not merely program-local: a closed direct
    family is published only by its semantic-home owner's package
    ([operator families](../../../../../../../../../wiki/spec/language/expressions.md#operator-families)),
    so a `machine <token>` binding whose home is owned by another package
    rejects at its own declaration rather than entering that family's
    candidate set to collide at a use. The home for an attached binding is
    the attached declaration; for a domain-homed binding the domain; for a
    free binding every declared type or domain the operand tuple names.
    Package identity comes from each declaration's checked source owner, so
    symbols without one (toolchain, source-free, or unmanaged inputs) cannot
    prove a foreign owner and keep the owner-local rule.

    A binding attached to a domain (`machine + Quantity::Additive::add`) is a
    domain-family meaning ([domains: semantic roles and operators](../../../../../../../../../wiki/spec/language/domains.md#semantic-roles-and-operators)):
    it participates only where an operand binding selects that domain, so its
    semantic home is the exact domain. At least one operand must carry that
    qualification. Association changes neither the domain's independent
    membership/access rules nor the machine's lexical body context.
*/

use crate::tables::body_expressions;

use crate::names::domain_attachments::domain_named;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::data::TypeParameter;
use crate::source_resolved::machine::Machine;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::signature::StateParameter;
use crate::source_resolved::types::TypeConstraint;
use crate::source_resolved::types::TypeReference;
use std::fmt::Write as _;
use std::ops::ControlFlow;

use arena::HandleSpan;
use diagnostics::Diagnostic;
use source_text::SourceSpan;
use std::borrow::Borrow;
use std::hash::{BuildHasher, Hash};
use symbols::{SymbolHandle, SymbolKind};
use syntax_trees::operator_spelling::OperatorSpelling;

struct FlatBucketMap<K, V> {
    slots: Vec<Option<(K, V)>>,
    len: usize,
}

impl<K, V> Default for FlatBucketMap<K, V> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }
}

impl<K, V> FlatBucketMap<K, V> {
    fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(key) as usize) & mask;
        loop {
            match &self.slots[slot] {
                Some((existing_key, value)) if existing_key.borrow() == key => return Some(value),
                Some(_) => slot = (slot + 1) & mask,
                None => return None,
            }
        }
    }

    fn get_or_default_mut(&mut self, key: K) -> &mut V
    where
        K: Hash + Eq,
        V: Default,
    {
        if (self.len + 1) * 10 > self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(&key) as usize) & mask;
        loop {
            match &self.slots[slot] {
                Some((existing_key, _)) if *existing_key == key => {
                    return &mut self.slots[slot].as_mut().expect("occupied slot").1;
                }
                Some(_) => slot = (slot + 1) & mask,
                None => {
                    self.slots[slot] = Some((key, V::default()));
                    self.len += 1;
                    return &mut self.slots[slot].as_mut().expect("inserted slot").1;
                }
            }
        }
    }

    fn grow(&mut self)
    where
        K: Hash + Eq,
    {
        let new_capacity = (self.slots.len() * 2).max(4);
        let mut new_slots: Vec<Option<(K, V)>> = Vec::with_capacity(new_capacity);
        new_slots.resize_with(new_capacity, || None);
        let mask = new_capacity - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot = (arena::BuildIndexHasher.hash_one(&entry.0) as usize) & mask;
            while new_slots[slot].is_some() {
                slot = (slot + 1) & mask;
            }
            new_slots[slot] = Some(entry);
        }
        self.slots = new_slots;
    }
}

#[derive(Default)]
struct OwnerSpellingBucket {
    all: Vec<usize>,
    unshaped: Vec<usize>,
    shaped: FlatBucketMap<String, Vec<usize>>,
}

/*
    Reject every direct machine whose operand tuple omits its semantic home,
    then every spelling-bearing declaration whose fixed token, owner, and
    normalized operand shape repeat an earlier direct machine binding. Each
    rejection reports at its own declaration; a duplicate names the binding it
    repeats.

    `machine <token>` and `operator <token>` are one binding space while both
    introducers parse: the second declaration of an already-bound
    token/owner/shape triple rejects regardless of which introducer spelled
    it. Operator declarations are checked only against machine bindings here;
    an `operator` repeating another `operator` still rejects at the typed
    stage, which owns the same-name and spelling-overlap rules for the family
    it keeps while the introducer is being retired. `boundary` signatures are
    requirement slots, not supply, but they occupy the same token space at a
    use site, so a boundary row repeating a machine binding rejects here too.

    The semantic-home rule stays machine-only: attached `operator` spells like
    `Slice::index<T>(items: @[T], ...)` attach to a namespace that never joins
    the operand tuple, and trait-homed operators participate through
    conformance, not operand selection. Whether the operator form keeps that
    looser admission or retires behind the machine rule is an
    OPERATOR-MACHINE-SUPPLY question, not one this check settles. The one
    home rule every form answers is the primitive-family rule
    ([`TokenBinding::primitive_family_binding`]): no authored declaration of
    any introducer may bind a token over operands that name no declared type
    or domain.
*/
pub(crate) fn reject_duplicate_direct_token_bindings(
    program: &mut SymbolResolvedTrees,
) -> Result<(), Vec<Diagnostic>> {
    // A retained forest also contains declarations excluded from this
    // activation. Only the selected frontier supplies token bindings; an
    // inactive Build declaration cannot reacquire a home in Product scope.
    let mut bindings: Vec<TokenBinding<'_>> = Vec::new();
    let mut buckets: FlatBucketMap<(OperatorSpelling, BindingOwner), OwnerSpellingBucket> =
        FlatBucketMap::default();
    let mut binders_scratch: Vec<(SymbolHandle, Option<usize>)> = Vec::new();
    let mut shape_scratch = String::new();
    let mut diagnostics = Vec::new();
    let mut pending = Vec::new();
    for machine in &program.machines {
        let Some(spelling) = machine.spelling else {
            continue;
        };
        if !program.symbols.symbol_source_is_selected(machine.symbol) {
            continue;
        }
        let binding = machine_token_binding(program, machine, spelling);
        if let Some(diagnostic) = binding.missing_semantic_home(program) {
            diagnostics.push(diagnostic);
            continue;
        }
        if let Some(diagnostic) = binding.foreign_semantic_home(program) {
            diagnostics.push(diagnostic);
            continue;
        }
        if let Some(diagnostic) = binding.primitive_family_binding(program) {
            diagnostics.push(diagnostic);
            continue;
        }
        shape_scratch.clear();
        let has_shape =
            ShapeNormalizer::with_scratch(program, machine.type_parameters, &mut binders_scratch)
                .write_operand_shape(binding.parameters, &mut shape_scratch);
        let bucket = buckets.get_or_default_mut((binding.spelling, binding.owner));
        let pending_candidates = if !has_shape {
            bucket.all.as_slice()
        } else {
            bucket.unshaped.as_slice()
        };
        for &earlier_index in pending_candidates {
            let earlier = &bindings[earlier_index];
            if earlier.same_owner(program, &binding) {
                pending.push(crate::source_resolved::PendingTokenShapeComparison {
                    earlier: earlier.symbol,
                    later: binding.symbol,
                });
            }
        }
        if has_shape
            && let Some(earlier_indices) = bucket.shaped.get(shape_scratch.as_str())
            && let Some(earlier) = earlier_indices
                .iter()
                .map(|&index| &bindings[index])
                .find(|earlier| earlier.same_owner(program, &binding))
        {
            diagnostics.push(duplicate_diagnostic(program, &binding, earlier));
            continue;
        }
        let index = bindings.len();
        bucket.all.push(index);
        if has_shape {
            bucket
                .shaped
                .get_or_default_mut(shape_scratch.clone())
                .push(index);
        } else {
            bucket.unshaped.push(index);
        }
        bindings.push(binding);
    }
    if diagnostics.is_empty() {
        program.pending_token_shape_comparisons.extend(pending);
        Ok(())
    } else {
        Err(diagnostics)
    }
}

/* Build the binding identity of a `machine <token>` declaration. */
fn machine_token_binding<'program>(
    program: &'program SymbolResolvedTrees,
    machine: &'program Machine,
    spelling: OperatorSpelling,
) -> TokenBinding<'program> {
    TokenBinding {
        machine,
        symbol: machine.symbol,
        parameters: entry_parameters(program, machine),
        name: machine.name.as_str(),
        name_span: machine.name.source_span(),
        owner_spelling: machine
            .attached_data
            .as_ref()
            .map_or("", |attached| attached.as_str()),
        spelling,
        owner: binding_owner(program, machine),
    }
}

fn duplicate_diagnostic(
    program: &SymbolResolvedTrees,
    binding: &TokenBinding<'_>,
    earlier: &TokenBinding<'_>,
) -> Diagnostic {
    Diagnostic::error(format!(
        "`{}` rebinds operator `{}` already bound by `{}` for shape ({}); use another operand shape or owner",
        binding.name,
        binding.spelling.symbol(),
        earlier.name,
        binding.operand_display(program)
    ))
    .with_refusal_kind(diagnostics::ResolutionRefusalKind::DuplicateOperatorBinding)
    .with_source_span(binding.name_span)
}

struct TokenBinding<'program> {
    machine: &'program Machine,
    /*
        The declaring machine symbol, whose source custody decides whether it
        may publish a primitive operator meaning.
    */
    symbol: SymbolHandle,
    /* The entry state's parameters in telescope order. */
    parameters: &'program [StateParameter],
    /*
        The declaration's display path (`Vec2::add`, or the leaf for a
        domain-homed operator).
    */
    name: &'program str,
    name_span: SourceSpan,
    /*
        The authored owner path (`Vec2`, `Quantity::Additive`, empty for a
        free binding). Breaks the tie between two owners whose paths resolved
        to no declaration symbol.
    */
    owner_spelling: &'program str,
    spelling: OperatorSpelling,
    owner: BindingOwner,
}

impl TokenBinding<'_> {
    fn operand_display(&self, program: &SymbolResolvedTrees) -> String {
        let mut binders = Vec::new();
        ShapeNormalizer::for_display(program, &mut binders).operand_display(self.parameters)
    }

    fn same_owner(&self, program: &SymbolResolvedTrees, other: &Self) -> bool {
        match (self.owner, other.owner) {
            (BindingOwner::AttachedData(left), BindingOwner::AttachedData(right))
                if !(left.is_valid() && right.is_valid()) =>
            {
                left == right
                    && self.owner_spelling == other.owner_spelling
                    && program
                        .symbols
                        .same_source_package(self.name_span, other.name_span)
            }
            (BindingOwner::Module(left), BindingOwner::Module(right)) => {
                left == right
                    && program
                        .symbols
                        .same_source_package(self.name_span, other.name_span)
            }
            _ => self.owner == other.owner,
        }
    }

    /*
        Whether the declaration comes from a toolchain source; `None` for
        source-free trees, which cannot prove custody either way.
    */
    fn is_toolchain_declaration(&self, program: &SymbolResolvedTrees) -> Option<bool> {
        program
            .symbols
            .symbol_source_origin(self.symbol)
            .map(|origin| origin == source_admission::SourceOrigin::Toolchain)
    }

    /*
        The rejection for an authored binding whose operands name no declared
        type or domain, or `None` otherwise. Such a binding joins a primitive
        operator family (`u32 -`, `i32 ==`), which only the core semantic-home
        owner publishes; its spelled path cannot supply a home, since use sites
        select by operand types alone. A domain-homed binding participates only
        through operands its domain qualifies and keeps its own carrier rule.
        Toolchain declarations are the core owner; source-free trees cannot
        prove custody and are left to the remaining rules.
    */
    fn primitive_family_binding(&self, program: &SymbolResolvedTrees) -> Option<Diagnostic> {
        if matches!(self.owner, BindingOwner::Domain { .. })
            || self.is_toolchain_declaration(program)?
        {
            return None;
        }
        if self
            .parameters
            .iter()
            .any(|parameter| names_declaration(program, &parameter.type_reference))
        {
            return None;
        }
        Some(
            Diagnostic::error(format!(
                "`{}` binds operator `{}` on primitive operands ({}); only the core library can define primitive operators -- include a declared type or domain in its operands",
                self.name,
                self.spelling.symbol(),
                self.operand_display(program),
            ))
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::PrimitiveOperatorFamilyReserved)
            .with_source_span(self.name_span),
        )
    }

    /*
        The rejection for a binding whose operand tuple carries no semantic
        home, or `None` when some operand names it.
    */
    fn missing_semantic_home(&self, program: &SymbolResolvedTrees) -> Option<Diagnostic> {
        if self.machine.supply_mode == source_declarations::MachineSupplyMode::TopLevelRequirement {
            return None;
        }
        let message = match self.owner {
            BindingOwner::AttachedData(home) => {
                if self
                    .parameters
                    .iter()
                    .any(|parameter| names_symbol(program, &parameter.type_reference, home))
                {
                    return None;
                }
                format!(
                    "`{}` binds the fixed operator token `{}` but no operand names its semantic \
                 home `{}` ({}); a closed family's direct token bindings belong to the owner \
                 of a participating operand",
                    self.name,
                    self.spelling.symbol(),
                    self.owner_spelling,
                    self.operand_display(program)
                )
            }
            BindingOwner::Domain { domain, .. } => {
                if self.parameters.iter().any(|parameter| {
                    qualified_by_domain(program, &parameter.type_reference, domain)
                }) {
                    return None;
                }
                format!(
                    "`{}` binds the fixed operator token `{}` but no operand carries \
                 its home domain `{}` ({}); a domain-family binding participates only through \
                 operands qualified by that domain",
                    self.name,
                    self.spelling.symbol(),
                    self.owner_spelling,
                    self.operand_display(program)
                )
            }
            BindingOwner::Module(_) => return None,
        };
        Some(
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::MissingOperatorDomainHome)
                .with_source_span(self.name_span),
        )
    }

    /*
        The rejection for a binding whose semantic home is owned by another
        package, or `None` when every home resolves inside the binding's own
        package. Only `machine <token>` declarations answer this rule (the
        same machine-only scope as [`TokenBinding::missing_semantic_home`]):
        `operator`-form and `boundary` slots occupy the token space but the
        introducer's retirement owns their admission change.

        A home owned by another package rejects the whole binding -- a
        package that owns one operand still injects the binding into the
        foreign operand's closed family. Declarations without a reconciled
        package identity cannot prove a foreign owner and are left to the
        owner-local rules.
    */
    fn foreign_semantic_home(&self, program: &SymbolResolvedTrees) -> Option<Diagnostic> {
        if self.machine.supply_mode == source_declarations::MachineSupplyMode::TopLevelRequirement {
            return None;
        }
        let binding_package = program
            .symbols
            .symbol_package_identity(self.machine.symbol)?;
        let foreign = |home: SymbolHandle| {
            program
                .symbols
                .symbol_package_identity(home)
                .is_some_and(|owner| owner != binding_package)
        };
        let (home, participant) = match self.owner {
            BindingOwner::AttachedData(home) => {
                (home.is_valid() && foreign(home)).then_some((home, "attached declaration"))
            }
            BindingOwner::Domain { domain, .. } => {
                (domain.is_valid() && foreign(domain)).then_some((domain, "home domain"))
            }
            BindingOwner::Module(_) => self
                .parameters
                .iter()
                .find_map(|parameter| {
                    find_foreign_declared_operand_symbol(
                        program,
                        &parameter.type_reference,
                        &foreign,
                    )
                })
                .map(|symbol| (symbol, "operand declaration")),
        }?;
        Some(
            Diagnostic::error(format!(
                "`{}` cannot bind operator `{}` for foreign {participant} `{}` in a closed operator family",
                self.name,
                self.spelling.symbol(),
                program.symbols.display_path(home, "::"),
            ))
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ForeignOperatorBinding)
            .with_source_span(self.name_span),
        )
    }
}

/* The entry state's parameters, empty when the machine has no entry state. */
fn entry_parameters<'program>(
    program: &'program SymbolResolvedTrees,
    machine: &Machine,
) -> &'program [StateParameter] {
    let Some(entry) = program.machine_state_handles(machine.states).first() else {
        return &[];
    };
    program.state_parameters(program.machine_state(*entry).parameters)
}

/*
    One name position of an operand's resolved type reference.

    [`visit_name_positions`] owns the inventory; a rule states which positions
    it reads and how deep its reading reaches.
*/
enum TypePosition<'a> {
    /* A `Named` type or a generic application's base (`Vec2` in `Vec2<T>`). */
    Declaration { symbol: SymbolHandle },
    /*
        A domain constraint's spelling (`i32 in Degrees`). A constraint is
        still a name here; [`domain_named`] is the one place that joins a
        spelling to the declarations it selects.
    */
    Domain { name: &'a DiagnosticName },
}

/*
    How deep a rule's reading reaches. The operand-telescope rules ask
    different questions, so their reading depths genuinely differ.
*/
#[derive(Clone, Copy, PartialEq, Eq)]
enum ReadingScope {
    /* The complete generic argument telescope. */
    EveryArgument,
    /*
        The reference, constrained-base, array and slice chain, with no
        application arguments.
    */
    Chain,
}

/*
    Visit every name position of one operand's resolved type reference, in
    operand order, stopping early when `visit` returns `ControlFlow::Break`.

    Every operand-telescope rule in this module reads the same closed
    inventory: a `Named` slot, a generic application's base and arguments,
    a domain constraint's spelling, and the reference, constrained-base, array
    and slice chains. This is the one owner of that inventory; a new position
    is one edit here rather than five recursions kept in step by comment. Two
    facts are structural, not scope: a constraint reports its spelling without
    resolving it, and a constraint's own arguments parameterize the indexed
    family rather than joining the operand tuple, so they are never positions.
*/
fn visit_name_positions<'program, T>(
    program: &'program SymbolResolvedTrees,
    reference: &'program TypeReference,
    scope: ReadingScope,
    visit: &mut impl FnMut(TypePosition<'program>) -> ControlFlow<T>,
) -> ControlFlow<T> {
    match reference {
        TypeReference::AliasUse { expansion, .. } => {
            visit_name_positions(program, expansion, scope, visit)
        }
        TypeReference::Named { symbol, .. } => visit(TypePosition::Declaration { symbol: *symbol }),
        TypeReference::Generic(generic) => {
            visit(TypePosition::Declaration {
                symbol: generic.base_symbol,
            })?;
            if scope == ReadingScope::EveryArgument {
                for argument in program.child_type_references(generic.arguments) {
                    visit_name_positions(program, argument, scope, visit)?;
                }
            }
            ControlFlow::Continue(())
        }
        TypeReference::Callable { contract, .. } => {
            if scope == ReadingScope::EveryArgument {
                let signature = &program
                    .tables
                    .declarations
                    .runtime_callable_contracts
                    .get(*contract)
                    .signature;
                for parameter in program.state_parameters(signature.parameters) {
                    visit_name_positions(program, &parameter.type_reference, scope, visit)?;
                }
                if let Some(result) = &signature.return_type {
                    visit_name_positions(program, result, scope, visit)?;
                }
            }
            ControlFlow::Continue(())
        }
        TypeReference::Reference(inner) => visit_name_positions(
            program,
            program.child_type_reference(inner.referee),
            scope,
            visit,
        ),
        TypeReference::Constrained(constrained) => {
            for constraint in program
                .tables
                .types
                .constraints
                .span_or_empty(constrained.constraints)
            {
                if let TypeConstraint::Domain(domain) = constraint {
                    visit(TypePosition::Domain { name: &domain.name })?;
                }
            }
            visit_name_positions(
                program,
                program.child_type_reference(constrained.base_type),
                scope,
                visit,
            )
        }
        TypeReference::FixedArray(fixed_array) => visit_name_positions(
            program,
            program.child_type_reference(fixed_array.element_type),
            scope,
            visit,
        ),
        TypeReference::Slice(slice) => visit_name_positions(
            program,
            program.child_type_reference(slice.element_type),
            scope,
            visit,
        ),
        TypeReference::ConstExpression(_) | TypeReference::Unit => ControlFlow::Continue(()),
    }
}

/*
    Whether `symbol` is an authored declaration that can own a closed
    family.
*/
fn is_declaration(program: &SymbolResolvedTrees, symbol: SymbolHandle) -> bool {
    symbol.is_valid()
        && matches!(
            program.symbols.get(symbol).kind,
            SymbolKind::Data | SymbolKind::Domain | SymbolKind::Trait
        )
}

/*
    Whether `type_reference` names the declaration `home` anywhere in its
    structure: directly, behind a reference, as a generic base, as the
    constrained carrier, or as an array or slice element. Every argument
    position is read, including an instantiated `dyn` requirement's.
*/
fn names_symbol(
    program: &SymbolResolvedTrees,
    type_reference: &TypeReference,
    home: SymbolHandle,
) -> bool {
    visit_name_positions(
        program,
        type_reference,
        ReadingScope::EveryArgument,
        &mut |position| match position {
            TypePosition::Declaration { symbol } if symbol == home => ControlFlow::Break(()),
            _ => ControlFlow::Continue(()),
        },
    )
    .is_break()
}

/*
    Whether a constraint selects the exact home domain, behind references,
    constrained bases, arrays and slices. A same-spelled constraint in another
    checked package or scope does not participate in this family's home.
    An application's arguments are not constraint positions.
*/
fn qualified_by_domain(
    program: &SymbolResolvedTrees,
    type_reference: &TypeReference,
    domain: SymbolHandle,
) -> bool {
    visit_name_positions(
        program,
        type_reference,
        ReadingScope::Chain,
        &mut |position| match position {
            TypePosition::Domain { name } if domain_named(program, name) == Some(domain) => {
                ControlFlow::Break(())
            }
            _ => ControlFlow::Continue(()),
        },
    )
    .is_break()
}

/*
    Whether `type_reference` names any authored declaration or a declared
    domain constraint. Builtin primitives resolve to `BuiltinType` symbols and
    generic binders to `TypeParameter` symbols; neither is a declaration that
    can own a family, so a telescope of only those has no home. Generic
    application arguments are read.
*/
fn names_declaration(program: &SymbolResolvedTrees, type_reference: &TypeReference) -> bool {
    visit_name_positions(
        program,
        type_reference,
        ReadingScope::EveryArgument,
        &mut |position| {
            let found = match position {
                TypePosition::Declaration { symbol } => is_declaration(program, symbol),
                TypePosition::Domain { name } => domain_named(program, name).is_some(),
            };
            if found {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        },
    )
    .is_break()
}

/*
    First foreign declaration-owned symbol a type reference participates in,
    over the walk [`names_declaration`] reads: named data/domain/trait
    declarations, the declarations behind references, generic bases and
    arguments, array and slice elements, constrained bases, and the declared
    domains named by domain constraints. Domain constraint arguments
    parameterize the indexed family rather than joining it, so they are not
    homes.
*/
fn find_foreign_declared_operand_symbol(
    program: &SymbolResolvedTrees,
    type_reference: &TypeReference,
    is_foreign: &impl Fn(SymbolHandle) -> bool,
) -> Option<SymbolHandle> {
    match visit_name_positions(
        program,
        type_reference,
        ReadingScope::EveryArgument,
        &mut |position| match position {
            TypePosition::Declaration { symbol }
                if is_declaration(program, symbol) && is_foreign(symbol) =>
            {
                ControlFlow::Break(symbol)
            }
            TypePosition::Domain { name } => match domain_named(program, name) {
                Some(symbol) if is_foreign(symbol) => ControlFlow::Break(symbol),
                _ => ControlFlow::Continue(()),
            },
            _ => ControlFlow::Continue(()),
        },
    ) {
        ControlFlow::Break(symbol) => Some(symbol),
        ControlFlow::Continue(()) => None,
    }
}

/*
    Two unsourced `Quantity` rows are different symbols. A shared display
    path does not choose one of them.
*/
#[test]
fn domain_home_lookup_keeps_unsourced_ambiguity() {
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::SymbolNameRef;

    for count in [1, 2] {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let domains = builder.insert_children(
            root,
            (0..count).map(|_| (SymbolKind::Domain, SymbolNameRef::Static("Quantity"))),
        );
        let program = SymbolResolvedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        assert_eq!(
            domain_named(&program, &DiagnosticName::generated_static("Quantity")),
            (count == 1).then_some(domains.start()),
        );
    }
}

/*
    Ordinary lookup and the exposure scan can both name one domain. That
    repeated handle is one candidate.
*/
#[test]
fn one_domain_symbol_reached_through_two_routes_is_one_candidate() {
    use std::path::PathBuf;
    use std::sync::Arc;

    use crate::source_inputs::SourceMap;
    use crate::source_symbols::{SymbolLookup, SymbolTableBuilder};
    use source_text::{SourceSpan, Span};
    use symbols::{SymbolKind, SymbolNameRef};

    let mut sources = SourceMap::default();
    let local = sources
        .add(PathBuf::from("pkg/local.omg"), "Quantity".to_owned())
        .source_id;
    let sources = Arc::new(sources);
    let reference = SourceSpan::new(local, Span::new(0, 8));
    let mut builder = SymbolTableBuilder::with_sources(Some(sources));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let quantity = builder.insert_children(
        root,
        [(
            SymbolKind::Domain,
            SymbolNameRef::OwnedSource {
                value: "Quantity",
                source_span: reference,
            },
        )],
    );
    let quantity = SymbolTableBuilder::child_handles(quantity)
        .next()
        .expect("one domain");
    let mut symbols = builder.finish();
    symbols
        .register_source_module(local, [("here", reference)])
        .expect("one module");
    assert_eq!(
        symbols.lookup_top_level_by_name_and_kinds_from_source_matching(
            "Quantity",
            &[SymbolKind::Domain],
            reference,
            |_| true,
        ),
        SymbolLookup::Unique(quantity),
    );
    assert!(symbols.domain_name_reaches(quantity, "Quantity", reference));
    assert!(matches!(
        crate::names::membership_domain_lookup(&symbols, "Quantity", reference),
        crate::names::DomainMembership::Unique(symbol) if symbol == quantity
    ));
}

/*
    A signature-free lookup can see one exact `Quantity` and stop. The
    membership lookup still scans the module and also reaches the local leaf
    `Widget::Quantity`. Two visible domains compete, and neither the local
    module nor the signature-free hit wins, so the token home stays
    unresolved (`wiki/spec/language/modules.md#resolution`).
*/
#[test]
fn signature_free_unique_domain_does_not_hide_a_competing_local_domain() {
    use std::path::PathBuf;
    use std::sync::Arc;

    use crate::source_inputs::SourceMap;
    use crate::source_symbols::SymbolTableBuilder;
    use source_text::{SourceSpan, Span};
    use symbols::{SymbolKind, SymbolNameRef};

    let mut sources = SourceMap::default();
    let local = sources
        .add(PathBuf::from("pkg/local.omg"), "Quantity".to_owned())
        .source_id;
    let sources = Arc::new(sources);
    let reference = SourceSpan::new(local, Span::new(0, 8));
    let mut builder = SymbolTableBuilder::with_sources(Some(sources));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let mut handles = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [
            (SymbolKind::Domain, SymbolNameRef::Static("Quantity")),
            (
                SymbolKind::Domain,
                SymbolNameRef::OwnedSource {
                    value: "Widget::Quantity",
                    source_span: reference,
                },
            ),
        ],
    ));
    let signature_free = handles.next().expect("exact Quantity");
    let module_local = handles.next().expect("module-local leaf");
    let mut symbols = builder.finish();
    symbols
        .register_source_module(local, [("here", reference)])
        .expect("one module");
    let program = SymbolResolvedTrees {
        symbols,
        ..Default::default()
    };
    let selected = domain_named(&program, &DiagnosticName::from_str("Quantity", reference));
    assert_eq!(
        selected.map(|symbol| program.symbols.display_path(symbol, "::")),
        None,
        "competing {} and {} must not select a home",
        program.symbols.display_path(signature_free, "::"),
        program.symbols.display_path(module_local, "::"),
    );
}

/* The declaration set a direct binding is validated against. */
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum BindingOwner {
    /* `machine + Vec2::add(...)`: the exact attached data declaration. */
    AttachedData(SymbolHandle),
    /* `machine + Quantity::Additive::add(...)`: the exact domain owner. */
    Domain { domain: SymbolHandle },
    /* A free machine: its declaring module (invalid for root scope). */
    Module(SymbolHandle),
}

fn binding_owner(program: &SymbolResolvedTrees, machine: &Machine) -> BindingOwner {
    if machine.attached_data.is_none() {
        return BindingOwner::Module(program.symbols.symbol_module(machine.symbol));
    }
    if let Some(domain) = attached_domain(program, machine) {
        return BindingOwner::Domain {
            domain: domain.symbol,
        };
    }
    BindingOwner::AttachedData(machine.attached_data_symbol)
}

/*
    The domain resolved in the machine's authored source context. A semantic
    association is separate from data attachment and from lexical scope.
*/
fn attached_domain<'program>(
    program: &'program SymbolResolvedTrees,
    machine: &Machine,
) -> Option<&'program crate::source_resolved::domain::DomainDefinition> {
    if !machine.attached_domain_symbol.is_valid() {
        return None;
    }
    program.domain_definition_by_symbol(machine.attached_domain_symbol)
}

/*
    Renders the complete operand telescope by resolved identity: symbols
    where resolution assigned them, authored spelling only for the remaining
    unsymbolled leaves, and the declaration's own generic binders as
    first-occurrence positions across the telescope. Reference lifetimes are
    borrow-region tags and never distinguish operand shapes.
*/
struct ShapeNormalizer<'program, 'scratch> {
    program: &'program SymbolResolvedTrees,
    /// Only this declaration's binders, sorted by full generational symbol identity.
    /// An encountered binder carries its first-use ordinal in the operand telescope.
    binders: &'scratch mut Vec<(SymbolHandle, Option<usize>)>,
    next_ordinal: usize,
    /*
        Render authored spellings instead of identities: a diagnostic names
        `Wrapped`, not the arena slot that tells two same-spelled types apart.
    */
    display: bool,
    callable_depth: usize,
    has_dependent_callable_operand: bool,
}

impl<'program, 'scratch> ShapeNormalizer<'program, 'scratch> {
    fn with_scratch(
        program: &'program SymbolResolvedTrees,
        type_parameters: HandleSpan<TypeParameter>,
        binders: &'scratch mut Vec<(SymbolHandle, Option<usize>)>,
    ) -> Self {
        binders.clear();
        let mut normalizer = Self {
            program,
            binders,
            next_ordinal: 0,
            display: false,
            callable_depth: 0,
            has_dependent_callable_operand: false,
        };
        normalizer.include_binders(type_parameters);
        normalizer
    }

    fn binder_slot(&self, symbol: SymbolHandle) -> Result<usize, usize> {
        self.binders.binary_search_by_key(
            &(symbol.generation(), symbol.arena_index()),
            |(binder, _)| (binder.generation(), binder.arena_index()),
        )
    }

    fn include_binders(&mut self, type_parameters: HandleSpan<TypeParameter>) {
        if self.display || type_parameters.is_empty() {
            return;
        }
        let parameters = self.program.data_type_parameters(type_parameters);
        self.binders.reserve(parameters.len());
        for parameter in parameters {
            self.binders.push((parameter.symbol, None));
        }
        if self.binders.len() > 1
            && !self
                .binders
                .is_sorted_by_key(|(binder, _)| (binder.generation(), binder.arena_index()))
        {
            self.binders
                .sort_by_key(|(binder, _)| (binder.generation(), binder.arena_index()));
        }
        self.binders.dedup_by_key(|(binder, _)| *binder);
    }

    fn for_display(
        program: &'program SymbolResolvedTrees,
        binders: &'scratch mut Vec<(SymbolHandle, Option<usize>)>,
    ) -> Self {
        binders.clear();
        Self {
            program,
            binders,
            next_ordinal: 0,
            display: true,
            callable_depth: 0,
            has_dependent_callable_operand: false,
        }
    }

    fn write_operand_shape(&mut self, parameters: &[StateParameter], out: &mut String) -> bool {
        self.write_operands(parameters, out);
        !self.has_dependent_callable_operand
    }

    fn operand_display(&mut self, parameters: &[StateParameter]) -> String {
        let mut out = String::with_capacity(parameters.len() * 16);
        self.write_operands(parameters, &mut out);
        out
    }

    fn write_operands(&mut self, parameters: &[StateParameter], out: &mut String) {
        for (index, parameter) in parameters.iter().enumerate() {
            if index > 0 {
                out.push_str(", ");
            }
            self.write_parameter_shape(parameter, out);
        }
    }

    fn write_parameter_shape(&mut self, parameter: &StateParameter, out: &mut String) {
        if parameter.is_mutable {
            out.push_str("mutable ");
        }
        if parameter.is_const {
            out.push_str("const ");
        }
        self.write_type_shape(&parameter.type_reference, out);
    }

    /*
        Render `symbol` as the position where it first occurs in the
        telescope when the declaring signature owns it, else by resolved
        identity or authored spelling.
    */
    fn write_binder_or_symbol(&mut self, symbol: SymbolHandle, spelling: &str, out: &mut String) {
        if self.display {
            out.push_str(spelling);
            return;
        }
        if let Ok(slot) = self.binder_slot(symbol) {
            let ordinal = *self.binders[slot].1.get_or_insert_with(|| {
                let ordinal = self.next_ordinal;
                self.next_ordinal += 1;
                ordinal
            });
            let _ = write!(out, "binder{ordinal}");
            return;
        }
        write_symbol_or_spelling(symbol, spelling, out);
    }

    fn write_callable_shape(
        &mut self,
        signature: &crate::source_resolved::signature::StateSignature,
        out: &mut String,
    ) {
        // This key distinguishes operand shapes, so the nested callable's
        // parameters and result participate. Predicates and effects remain
        // in its contract; they cannot distinguish enclosing token overloads.
        let save_binders =
            !self.display && (!self.binders.is_empty() || !signature.type_parameters.is_empty());
        let outer_binders = save_binders.then(|| self.binders.clone());
        let outer_ordinal = self.next_ordinal;
        self.include_binders(signature.type_parameters);
        self.callable_depth += 1;
        out.push_str("machine<");
        for (index, parameter) in self
            .program
            .data_type_parameters(signature.type_parameters)
            .iter()
            .enumerate()
        {
            use crate::source_resolved::data::{MachineParameterContract, TypeParameterKind};
            if index > 0 {
                out.push(',');
            }
            self.write_binder_or_symbol(parameter.symbol, parameter.name.as_str(), out);
            out.push(':');
            match &parameter.kind {
                TypeParameterKind::Type => out.push_str("type"),
                TypeParameterKind::SomeType => out.push_str("some type"),
                TypeParameterKind::Implementation => out.push_str("implementation"),
                TypeParameterKind::Const { type_reference } => {
                    out.push_str("const ");
                    self.write_type_shape(type_reference, out);
                }
                TypeParameterKind::Value { type_reference } => {
                    out.push_str("value ");
                    self.write_type_shape(type_reference, out);
                }
                TypeParameterKind::Proof { contract } => {
                    out.push_str("proof ");
                    self.write_callable_shape(contract, out);
                }
                TypeParameterKind::Machine {
                    contract: MachineParameterContract::Structural(signature),
                } => self.write_callable_shape(signature, out),
                TypeParameterKind::Machine {
                    contract:
                        MachineParameterContract::Nominal {
                            requirement,
                            trait_arguments,
                            ..
                        },
                } => {
                    let _ = write!(out, "nominal#{}<", requirement.arena_index());
                    for (arg_index, argument) in self
                        .program
                        .child_type_references(*trait_arguments)
                        .iter()
                        .enumerate()
                    {
                        if arg_index > 0 {
                            out.push(',');
                        }
                        self.write_type_shape(argument, out);
                    }
                    out.push('>');
                }
                TypeParameterKind::Machine { .. } => {
                    self.has_dependent_callable_operand = true;
                    out.push_str("pending machine");
                }
                TypeParameterKind::Proposition { contract } => {
                    out.push_str("proposition(");
                    self.write_operands(self.program.state_parameters(contract.parameters), out);
                    out.push(')');
                }
            }
        }
        out.push_str(">(");
        self.write_operands(self.program.state_parameters(signature.parameters), out);
        out.push_str(")->");
        match signature.return_type.as_ref() {
            Some(result) => self.write_type_shape(result, out),
            None => out.push_str("()"),
        }
        self.callable_depth -= 1;
        if let Some(outer_binders) = outer_binders {
            *self.binders = outer_binders;
        }
        self.next_ordinal = outer_ordinal;
    }

    fn write_type_shape(&mut self, type_reference: &TypeReference, out: &mut String) {
        match type_reference {
            TypeReference::AliasUse { expansion, .. } => self.write_type_shape(expansion, out),
            TypeReference::Callable { contract, .. } => {
                let signature = &self
                    .program
                    .tables
                    .declarations
                    .runtime_callable_contracts
                    .get(*contract)
                    .signature;
                self.write_callable_shape(signature, out);
            }
            TypeReference::Reference(reference) => {
                out.push_str(reference.access.borrow_prefix());
                let referee = self.program.child_type_reference(reference.referee);
                self.write_type_shape(referee, out);
            }
            TypeReference::Constrained(constrained) => {
                let base_type = self.program.child_type_reference(constrained.base_type);
                self.write_type_shape(base_type, out);
                out.push('[');
                for (index, constraint) in self
                    .program
                    .tables
                    .types
                    .constraints
                    .span_or_empty(constrained.constraints)
                    .iter()
                    .enumerate()
                {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    match constraint {
                        TypeConstraint::Domain(domain) if !domain.arguments.is_empty() => {
                            out.push_str(domain.name.as_str());
                            out.push('<');
                            for (arg_index, argument) in self
                                .program
                                .child_type_references(domain.arguments)
                                .iter()
                                .enumerate()
                            {
                                if arg_index > 0 {
                                    out.push_str(", ");
                                }
                                self.write_type_shape(argument, out);
                            }
                            out.push('>');
                        }
                        _ => out.push_str(&constraint.display_name()),
                    }
                }
                out.push(']');
            }
            TypeReference::FixedArray(fixed_array) => {
                let element_type = self.program.child_type_reference(fixed_array.element_type);
                out.push('[');
                self.write_type_shape(element_type, out);
                out.push_str("; ");
                match &fixed_array.length {
                    crate::source_resolved::types::FixedArrayLength::Literal(value) => {
                        let _ = write!(out, "{value}");
                    }
                    crate::source_resolved::types::FixedArrayLength::ConstParameter {
                        symbol,
                        name,
                    } => self.write_binder_or_symbol(*symbol, name.as_str(), out),
                    crate::source_resolved::types::FixedArrayLength::ConstCall {
                        machine,
                        name,
                    } => self.write_binder_or_symbol(*machine, name.as_str(), out),
                    crate::source_resolved::types::FixedArrayLength::Expression(reference) => {
                        self.write_type_shape(self.program.child_type_reference(*reference), out);
                    }
                }
                out.push(']');
            }
            TypeReference::Slice(slice) => {
                let element_type = self.program.child_type_reference(slice.element_type);
                out.push('[');
                self.write_type_shape(element_type, out);
                out.push(']');
            }
            TypeReference::Generic(generic) => {
                self.write_binder_or_symbol(generic.base_symbol, generic.base_name.as_str(), out);
                out.push('<');
                for (index, argument) in self
                    .program
                    .child_type_references(generic.arguments)
                    .iter()
                    .enumerate()
                {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    self.write_type_shape(argument, out);
                }
                out.push('>');
            }
            TypeReference::ConstExpression(expression) => {
                if self.callable_depth != 0 && !self.display {
                    // No source rendering or placeholder is a dependent type
                    // identity. The stored pair must be checked after lowering.
                    self.has_dependent_callable_operand = true;
                }
                out.push_str("const(");
                out.push_str(&body_expressions(self.program).display_name(expression.expression));
                out.push(')');
            }
            TypeReference::Named { symbol, name, .. } => {
                self.write_binder_or_symbol(*symbol, name.as_str(), out);
            }
            TypeReference::Unit => out.push_str("()"),
        }
    }
}

fn write_symbol_or_spelling(symbol: SymbolHandle, spelling: &str, out: &mut String) {
    out.push_str(spelling);
    if symbol.is_valid() {
        let _ = write!(out, "#{}", symbol.arena_index());
    }
}
