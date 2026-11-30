/*
    Symbol assignment for top-level declarations.

    `assign_top_level_symbols` is the first assignment pass that
    `assign_symbols` and `assign_symbols_against_resolved_base` (in
    `symbols`) run after the symbol table is built. Each declaration
    already owns the handle published by its allocator. Current roots can be a
    selection of the backing graph; they never rejoin the global child stream
    by position or spelling. Child-assignment steps run in this order:

    1. domains (`domains`), then data (`data`);
    2. named conformances, done here: each takes its symbol, then
       `assign_conformance_parameter_symbols` assigns every conformance's type
       parameters and their signatures. Owned rows retain their own invocation
       telescope and read map captures through their exact row association;
    3. machines, propositions, mathematical definitions, root operators,
       measures and traits, each in its own child module;
    4. wire schemas, done here.

    A declaration that already holds a valid symbol keeps it. Every step except
    wire schemas also assigns the declaration's own children (parameters,
    fields, states) by the same positional walk over that declaration's
    children, and several resolve the type references in those children's
    signatures. Machine and trait assignment return diagnostics, which this
    function returns.

    Shared by the child modules and the conformance step rather than steps of
    their own: `next_child_of_kind` takes
    the next child and returns the invalid handle when its kind is not the
    expected one; `assign_callable_signature_symbols` and
    `assign_proposition_parameter_signature_symbols` assign the parameter
    symbols and type references of machine-parameter and proposition-parameter
    signatures.
*/

mod data;
mod domains;
mod machines;
mod mathematical;
mod measures;
mod operators;
mod propositions;
mod traits;
mod type_aliases;

use crate::resolution::tables::resolved_declarations;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTable;
use arena::Arena;
use symbols::{SymbolHandle, SymbolKind};

use crate::resolution::names::lookup::top_level_symbol_for_source;
use crate::resolution::names::top_level::data::assign_data_symbols;
use crate::resolution::names::top_level::domains::assign_domain_symbols;
use crate::resolution::names::top_level::machines::assign_machine_symbols;
use crate::resolution::names::top_level::mathematical::assign_mathematical_symbols;
use crate::resolution::names::top_level::operators::assign_root_operator_symbols;
use crate::resolution::names::top_level::propositions::assign_proposition_symbols;
use crate::resolution::names::top_level::traits::assign_trait_symbols;
use crate::source_resolved::data::MachineParameterContract;
use crate::source_resolved::data::PropositionParameterSignature;
use crate::source_resolved::data::TypeParameter;
use crate::source_resolved::data::TypeParameterKind;
use crate::source_resolved::machine::GenericConformanceBound;
use crate::source_resolved::signature::StateParameter;
use crate::source_resolved::signature::StateSignature;
use crate::source_resolved::types::TypeConstraint;
use std::collections::HashSet;

/*
    Trait-side tables both machine and trait assignment consult: which
    traits are transparent refinements, and each trait's per-parameter
    proposition/machine-identity kind slots keyed by its top-level symbol.
*/
pub(in crate::resolution::names) fn trait_parameter_tables(
    program: &SymbolResolvedTrees,
) -> (
    HashSet<SymbolHandle>,
    Vec<(SymbolHandle, Vec<bool>)>,
    Vec<(SymbolHandle, Vec<bool>)>,
) {
    let refinement_symbols = program
        .roots
        .traits
        .iter()
        .filter(|definition| definition.refines.is_some())
        .map(|definition| definition.symbol)
        .collect();
    let trait_proposition_slots = program
        .roots
        .traits
        .iter()
        .map(|trait_definition| {
            (
                trait_definition.symbol,
                resolved_declarations(program)
                    .data_type_parameters
                    .span_or_empty(trait_definition.type_parameters)
                    .iter()
                    .map(|parameter| {
                        matches!(parameter.kind, TypeParameterKind::Proposition { .. })
                    })
                    .collect::<Vec<_>>(),
            )
        })
        .collect::<Vec<_>>();
    let trait_machine_identity_slots = program
        .roots
        .traits
        .iter()
        .map(|definition| {
            (
                definition.symbol,
                resolved_declarations(program)
                    .data_type_parameters
                    .span_or_empty(definition.type_parameters)
                    .iter()
                    .map(|parameter| {
                        matches!(
                            parameter.kind,
                            TypeParameterKind::Machine { .. } | TypeParameterKind::Proof { .. }
                        )
                    })
                    .collect::<Vec<_>>(),
            )
        })
        .collect::<Vec<_>>();
    (
        refinement_symbols,
        trait_proposition_slots,
        trait_machine_identity_slots,
    )
}

pub(in crate::resolution::names) fn assign_top_level_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
) -> Vec<diagnostics::Diagnostic> {
    let mut diagnostics = Vec::new();
    assign_domain_symbols(program, symbols);
    assign_data_symbols(program, symbols);
    type_aliases::assign_type_alias_symbols(program, symbols);
    assign_conformance_parameter_symbols(program, symbols);
    diagnostics.extend(assign_machine_symbols(program, symbols));
    assign_proposition_symbols(program, symbols);
    assign_mathematical_symbols(program, symbols);
    assign_root_operator_symbols(program, symbols);
    measures::assign_measure_symbols(program, symbols);
    diagnostics.extend(assign_trait_symbols(program, symbols));

    diagnostics
}

fn assign_conformance_parameter_symbols(program: &mut SymbolResolvedTrees, symbols: &SymbolTable) {
    let (_, trait_proposition_slots, trait_machine_identity_slots) =
        trait_parameter_tables(program);
    let type_constraints = &program.tables.types.constraints;
    let declarations = &mut program.tables.declarations;
    let data_type_parameters = &mut declarations.data_type_parameters;
    let state_parameters = &mut declarations.state_parameters;
    let child_type_references = &mut declarations.child_type_references;

    program.roots.conformances.for_each_mut(|conformance| {
        let mut children = symbols
            .child_handles(conformance.symbol)
            .into_iter()
            .flatten();
        for parameter in data_type_parameters.span_mut_or_empty(conformance.type_parameters) {
            let kind = match parameter.kind {
                TypeParameterKind::Machine { .. } => SymbolKind::MachineParameter,
                TypeParameterKind::Proposition { .. } => SymbolKind::PropositionParameter,
                _ => SymbolKind::TypeParameter,
            };
            parameter.symbol = next_child_of_kind(&mut children, symbols, kind);
        }
        let mut local_type_parameters = data_type_parameters
            .span_or_empty(conformance.type_parameters)
            .to_vec();

        SignatureSymbolTables {
            symbols,
            data_type_parameters,
            state_parameters,
            child_type_references,
            type_constraints,
            trait_proposition_slots: &trait_proposition_slots,
            trait_machine_identity_slots: &trait_machine_identity_slots,
        }
        .resolve_type_parameter_kind_symbols(
            conformance.type_parameters,
            &mut local_type_parameters,
            MachineParameterArm::ResolveWithAuthoredTraitArguments,
            false,
        );
    });
}

pub(in crate::resolution::names) fn next_child_of_kind(
    children: &mut impl Iterator<Item = SymbolHandle>,
    symbols: &SymbolTable,
    kind: SymbolKind,
) -> SymbolHandle {
    let Some(child) = children.next() else {
        return SymbolHandle::invalid();
    };

    if symbols.get(child).kind == kind {
        child
    } else {
        SymbolHandle::invalid()
    }
}

/*
    The symbol table plus the four arenas every machine-parameter signature
    walk borrows together; the bundle never splits between callers, so the
    walk takes it as one context instead of a nine-position argument list.
*/
pub(in crate::resolution::names) struct SignatureSymbolTables<'a> {
    pub symbols: &'a SymbolTable,
    pub data_type_parameters: &'a mut Arena<TypeParameter>,
    pub state_parameters: &'a mut Arena<StateParameter>,
    pub child_type_references: &'a mut crate::source_resolved::types::TypeReferenceArena,
    pub type_constraints: &'a Arena<TypeConstraint>,
    pub trait_proposition_slots: &'a [(SymbolHandle, Vec<bool>)],
    pub trait_machine_identity_slots: &'a [(SymbolHandle, Vec<bool>)],
}

impl SignatureSymbolTables<'_> {
    /*
        Assigns a machine parameter's structural contract signature, when the
        contract carries one — the guard every parameter-kind site performs.
    */
    pub(in crate::resolution::names) fn assign_parameter_contract_symbols(
        &mut self,
        contract: &mut MachineParameterContract,
        owner_symbol: SymbolHandle,
        inherited_type_parameters: &[TypeParameter],
    ) {
        if let Some(signature) = contract.structural_mut() {
            assign_callable_signature_symbols(
                self,
                signature,
                owner_symbol,
                inherited_type_parameters,
            );
        }
    }

    /*
        Resolves each type parameter's kind payload in place: Const and Value
        type references, Machine and Proposition contract signatures. Machines,
        traits, and conformances run the identical pass over
        `type_parameters`; their Machine-arm coverage differs
        (`machine_parameter_arm`), and conformances skip the Const/Value arms
        entirely (`resolve_reference_arms`).
    */
    pub(in crate::resolution::names) fn resolve_type_parameter_kind_symbols(
        &mut self,
        span: arena::HandleSpan<TypeParameter>,
        local_type_parameters: &mut [TypeParameter],
        machine_parameter_arm: MachineParameterArm,
        resolve_reference_arms: bool,
    ) {
        let symbols = self.symbols;
        for index in 0..span.len() {
            let (parameter_symbol, kind) = {
                let parameter = &self.data_type_parameters.span_or_empty(span)[index];
                (parameter.symbol, parameter.kind.clone())
            };
            let resolved_kind = match kind {
                TypeParameterKind::Const { mut type_reference } if resolve_reference_arms => {
                    crate::resolution::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
                        symbols,
                        self.child_type_references,
                        self.type_constraints,
                        local_type_parameters,
                        &mut type_reference,
                    );
                    TypeParameterKind::Const { type_reference }
                }
                TypeParameterKind::Value { mut type_reference } if resolve_reference_arms => {
                    crate::resolution::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
                        symbols,
                        self.child_type_references,
                        self.type_constraints,
                        local_type_parameters,
                        &mut type_reference,
                    );
                    TypeParameterKind::Value { type_reference }
                }
                TypeParameterKind::Proof { mut contract } => {
                    assign_callable_signature_symbols(
                        self,
                        &mut contract,
                        parameter_symbol,
                        local_type_parameters,
                    );
                    TypeParameterKind::Proof { contract }
                }
                TypeParameterKind::Machine { mut contract } => {
                    if matches!(
                        machine_parameter_arm,
                        MachineParameterArm::ResolveWithAuthoredTraitArguments
                    ) && let MachineParameterContract::AuthoredNominal {
                        trait_arguments, ..
                    } = &contract
                    {
                        crate::resolution::names::type_references::assign_type_reference_argument_symbols_with_constraints(
                            symbols,
                            self.child_type_references,
                            self.type_constraints,
                            local_type_parameters,
                            *trait_arguments,
                        );
                    }
                    self.assign_parameter_contract_symbols(
                        &mut contract,
                        parameter_symbol,
                        local_type_parameters,
                    );
                    TypeParameterKind::Machine { contract }
                }
                TypeParameterKind::Proposition { mut contract } => {
                    assign_proposition_parameter_signature_symbols(
                        symbols,
                        self.state_parameters,
                        self.child_type_references,
                        self.type_constraints,
                        &mut contract,
                        parameter_symbol,
                        local_type_parameters,
                    );
                    TypeParameterKind::Proposition { contract }
                }
                other => other,
            };
            // The declaration's own binders lead its lexical scope. A later
            // type use can only see A: Type<u> after the sort is resolved.
            local_type_parameters[index].kind.clone_from(&resolved_kind);
            self.data_type_parameters.span_mut_or_empty(span)[index].kind = resolved_kind;
        }
    }
}

/*
    How much of the shared type-parameter pass a site's Machine arm performs:
    every current site resolves the contract plus its authored-nominal
    trait-argument symbols.
*/
#[derive(Clone, Copy)]
pub(in crate::resolution::names) enum MachineParameterArm {
    ResolveWithAuthoredTraitArguments,
}

pub(in crate::resolution::names) fn assign_callable_signature_symbols(
    tables: &mut SignatureSymbolTables<'_>,
    contract: &mut StateSignature,
    owner_symbol: SymbolHandle,
    inherited_type_parameters: &[TypeParameter],
) {
    use crate::source_resolved::data::TypeParameterKind;

    contract.symbol = owner_symbol;
    let mut children = tables
        .symbols
        .child_handles(owner_symbol)
        .into_iter()
        .flatten();

    for parameter in tables
        .data_type_parameters
        .span_mut_or_empty(contract.type_parameters)
    {
        let kind = match parameter.kind {
            TypeParameterKind::Implementation => SymbolKind::ConformanceParameter,
            TypeParameterKind::Machine { .. } => SymbolKind::MachineParameter,
            TypeParameterKind::Proposition { .. } => SymbolKind::PropositionParameter,
            _ => SymbolKind::TypeParameter,
        };
        parameter.symbol = next_child_of_kind(&mut children, tables.symbols, kind);
    }

    // A callable signature's own binders shadow same-spelled enclosing binders
    // (`Visitor = machine<T>(item: T)` inside a declaration with outer `T`),
    // while remaining at indices `0..contract.type_parameters.len()` for
    // `resolve_type_parameter_kind_symbols`.
    let mut local_type_parameters = crate::resolution::names::scopes::declaration_type_scope(
        tables
            .data_type_parameters
            .span_or_empty(contract.type_parameters),
        inherited_type_parameters,
    );

    for bound in &mut contract.conformance_bounds {
        bound.binder = local_type_parameters
            .iter()
            .find(|parameter| {
                parameter.kind == TypeParameterKind::Implementation
                    && parameter.name == bound.binder_name
            })
            .map_or(SymbolHandle::invalid(), |parameter| parameter.symbol);
    }
    assign_conformance_bound_symbols(
        tables.symbols,
        tables.child_type_references,
        tables.type_constraints,
        &local_type_parameters,
        &mut contract.conformance_bounds,
        tables.trait_proposition_slots,
        tables.trait_machine_identity_slots,
    );

    tables.resolve_type_parameter_kind_symbols(
        contract.type_parameters,
        &mut local_type_parameters,
        MachineParameterArm::ResolveWithAuthoredTraitArguments,
        true,
    );

    for parameter in tables
        .state_parameters
        .span_mut_or_empty(contract.parameters)
    {
        parameter.symbol = next_child_of_kind(&mut children, tables.symbols, SymbolKind::Parameter);
        crate::resolution::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
            tables.symbols,
            tables.child_type_references,
            tables.type_constraints,
            &local_type_parameters,
            &mut parameter.type_reference,
        );
    }
    if let Some(return_type) = &mut contract.return_type {
        crate::resolution::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
            tables.symbols,
            tables.child_type_references,
            tables.type_constraints,
            &local_type_parameters,
            return_type,
        );
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::resolution::names) fn assign_proposition_parameter_signature_symbols(
    symbols: &SymbolTable,
    state_parameters: &mut Arena<StateParameter>,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &Arena<TypeConstraint>,
    contract: &mut PropositionParameterSignature,
    owner_symbol: SymbolHandle,
    inherited_type_parameters: &[TypeParameter],
) {
    let mut children = symbols.child_handles(owner_symbol).into_iter().flatten();
    for parameter in state_parameters.span_mut_or_empty(contract.parameters) {
        parameter.symbol = next_child_of_kind(&mut children, symbols, SymbolKind::Parameter);
        crate::resolution::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
            symbols,
            child_type_references,
            type_constraints,
            inherited_type_parameters,
            &mut parameter.type_reference,
        );
    }
    crate::resolution::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
        symbols,
        child_type_references,
        type_constraints,
        inherited_type_parameters,
        &mut contract.result,
    );
}

/*
    Assigns every conformance bound's trait symbol plus its type-reference
    and bound-slot argument symbols; machine and trait declarations run the
    identical pass over `conformance_bounds`.
*/
pub(in crate::resolution::names) fn assign_conformance_bound_symbols(
    symbols: &SymbolTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &Arena<TypeConstraint>,
    local_type_parameters: &[TypeParameter],
    bounds: &mut [GenericConformanceBound],
    trait_proposition_slots: &[(SymbolHandle, Vec<bool>)],
    trait_machine_identity_slots: &[(SymbolHandle, Vec<bool>)],
) {
    for bound in bounds {
        bound.trait_symbol =
            top_level_symbol_for_source(symbols, SymbolKind::Trait, &bound.trait_name);
        crate::resolution::names::type_references::assign_type_reference_argument_symbols_with_constraints(
            symbols,
            child_type_references,
            type_constraints,
            local_type_parameters,
            bound.arguments,
        );
        crate::resolution::names::type_references::assign_trait_bound_slot_argument_symbols(
            symbols,
            child_type_references,
            local_type_parameters,
            bound.trait_symbol,
            bound.arguments,
            trait_proposition_slots,
            trait_machine_identity_slots,
        );
    }
}
