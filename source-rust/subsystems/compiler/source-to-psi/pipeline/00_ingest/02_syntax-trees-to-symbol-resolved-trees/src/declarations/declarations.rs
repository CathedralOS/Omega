/*
    Syntax to syntax, before any symbol exists.

    `declaration_selection` owns the partial namespace used to select constants,
    nominal carriers, domains and traits before complete symbol assignment.
    Preparation and resolution retain that shared selection while their own
    consumers synthesize defaults and close applications.

    `generic_data` closes eligible generic data applications, and
    `trait_defaults` materializes default trait machines as ordinary attached
    machines. Both consume syntax and return syntax; their templates,
    substitutions, and evaluation scratch are not program representations.
*/

pub(in crate::declarations) mod callable_signatures;

#[path = "assembly/assembly.rs"]
pub(crate) mod assembly;
mod builtin_type_names;
mod callable_types;
mod constructor_aliases;
pub(crate) mod declaration_selection;
#[path = "declared_types/declared_types.rs"]
pub(crate) mod declared_types;
pub(super) mod dispatches;
#[path = "generic_data/generic_data.rs"]
pub(crate) mod generic_data;
pub(crate) mod integer_widths;
#[path = "machine_equations/machine_equations.rs"]
pub(crate) mod machine_equations;
mod nested_data_types;
mod static_type_arguments;
pub(crate) mod trait_defaults;
#[path = "type_equations/type_equations.rs"]
pub(crate) mod type_equations;

use crate::source_inputs::SourceMap;
use declaration_selection::ConstantSelection;
use diagnostics::Diagnostic;
use std::sync::Arc;
use syntax_trees::SyntaxTrees;
use trait_defaults::synthesize_trait_defaults_with_selection;

/// Expand source statements before any path can resolve machine bodies.
pub(crate) fn prepare_statement_bodies(syntax: &mut SyntaxTrees) -> Result<(), Vec<Diagnostic>> {
    assembly::prepare(syntax)?;
    dispatches::prepare(syntax);
    Ok(())
}

/*
    A forest ready to lower, with the constant selector its declarations
    resolved under.
*/
pub(crate) struct Prepared {
    pub(crate) syntax: SyntaxTrees,
    pub(crate) constant_selection: ConstantSelection<'static>,
}

/*
    Select constants, validate the forest for the requested constant
    resolution, and materialize default trait machines. Generic data
    normalization is the caller's earlier step, not part of this one.

    The forest arrives by value and is rewritten in place. Preparation used to
    clone the whole forest it was handed by reference, which charged every
    resolution one arena copy of the entire program to reach the same
    rewritten syntax the caller then stopped reading.
*/
pub(crate) fn prepare(
    mut syntax: SyntaxTrees,
    sources: Option<Arc<SourceMap>>,
    top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    base: Option<Arc<crate::source_resolved::SymbolResolvedTrees>>,
) -> Result<Prepared, Vec<Diagnostic>> {
    prepare_statement_bodies(&mut syntax)?;
    builtin_type_names::validate(&syntax)?;
    let mut constant_selection = declaration_selection::ConstantSelection::with_shared_base(
        &syntax,
        sources,
        top_level_bindings,
        base,
    )?;
    declared_types::normalize(&mut syntax, &constant_selection)?;
    // Closed literal widths must name carriers before constants land in them.
    // Named widths remain for resolution in their lexical scope.
    constant_selection.install_integer_types(integer_widths::normalize(&mut syntax)?);
    generic_data::domain_heads::normalize(&mut syntax, &constant_selection)?;
    generic_data::normalize_machine_domain_heads(&mut syntax, &constant_selection);
    generic_data::fold_closed_scalar_initializers(&mut syntax, &constant_selection)?;
    let integer_types = integer_widths::normalize(&mut syntax)?;
    let new_integer_types = !integer_types.is_empty();
    constant_selection.install_integer_types(integer_types);
    if new_integer_types {
        // Rewritten literal widths can make another initializer's carrier
        // available without resolving named widths outside their lexical scope.
        generic_data::fold_closed_scalar_initializers(&mut syntax, &constant_selection)?;
    }
    generic_data::materialize_authored_equations(&mut syntax, &constant_selection)?;
    synthesize_trait_defaults_with_selection(&mut syntax, &constant_selection)?;
    Ok(Prepared {
        syntax,
        constant_selection,
    })
}
