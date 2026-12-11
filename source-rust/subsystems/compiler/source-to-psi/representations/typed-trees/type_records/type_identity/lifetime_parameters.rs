use super::constraint_identity::{atom, compound};
use crate::source_state::TypedTrees;
use application_identity::type_identity::vocabulary::Label;
use application_identity::type_identity::vocabulary::RegionForm;
use symbols::SymbolHandle;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, record_storage::Record)]
pub struct LifetimeParameterIdentity {
    pub declaration: SymbolHandle,
    pub ordinal: usize,
}

pub fn portable_lifetime_parameter_identity(
    program: &TypedTrees,
    region: LifetimeParameterIdentity,
) -> Option<String> {
    portable_lifetime_parameter_identity_in_context(
        program,
        region,
        &super::identity_context::TypeIdentityContext {
            qualification: super::TypeIdentityQualification::PackageQualified,
            ..Default::default()
        },
    )
}

pub(crate) fn portable_lifetime_parameter_identity_in_context(
    program: &TypedTrees,
    region: LifetimeParameterIdentity,
    context: &super::identity_context::TypeIdentityContext<'_>,
) -> Option<String> {
    lifetime_parameter_name(program, region)?;
    let owner = region.declaration;
    let (kind, declaration) =
        if let Some(machine) = program.machine_declaration_for_lexical_scope(owner) {
            ("machine", program.machine_callable_identity_text(machine)?)
        } else if let Some((declaration, requirement)) = program.trait_machine_signature(owner) {
            (
                "requirement",
                program.trait_requirement_callable_identity_text(declaration, requirement),
            )
        } else if program.conformance_by_symbol(owner).is_some() {
            ("implementation", program.symbols.display_path(owner, "::"))
        } else if let Some(declaration) = program.trait_definition_by_symbol(owner) {
            ("trait", program.trait_declaration_path(declaration))
        } else if program.data_definition_by_symbol(owner).is_some() {
            ("data", program.symbols.display_path(owner, "::"))
        } else if program
            .type_aliases()
            .iter()
            .any(|alias| alias.symbol == owner)
        {
            (
                "type-alias-parameter",
                program.symbols.display_path(owner, "::"),
            )
        } else {
            return None;
        };
    if declaration.is_empty() {
        return None;
    }
    let coordinate = context.qualify_non_binder_name(program, owner, declaration);
    Some(compound(
        RegionForm::Region,
        [
            atom(Label::Kind, kind),
            atom(Label::Declaration, &coordinate),
            atom(Label::Ordinal, &region.ordinal.to_string()),
        ],
    ))
}

pub fn applied_lifetime_parameter_identity_with_supplier(
    program: &TypedTrees,
    lexical_owner: SymbolHandle,
    name: &str,
    scopes: &[super::AppliedTypeIdentityScope<'_>],
) -> Option<(LifetimeParameterIdentity, bool)> {
    let lexical_region = lifetime_parameter_identity(program, lexical_owner, name);
    if scopes.is_empty() {
        return lexical_region.map(|identity| (identity, false));
    }
    let lexical_declaration = program.lifetime_declaration_owner(lexical_owner);
    if let Some(region) = lexical_region
        && region.declaration == lexical_declaration
        && !scopes.iter().any(|scope| {
            program.lifetime_declaration_owner(scope.declaration) == lexical_declaration
        })
    {
        return Some((region, false));
    }
    for (ordinal, scope) in scopes.iter().enumerate().rev() {
        if let Some((_, argument)) = scope
            .lifetimes
            .iter()
            .find(|(parameter, _)| parameter == name)
        {
            return supplied_lifetime_parameter(program, scope, argument, &scopes[..ordinal]);
        }
        if let Some(region) = lifetime_parameter_identity(program, scope.declaration, name)
            && region.declaration == program.lifetime_declaration_owner(scope.declaration)
        {
            return Some((region, false));
        }
    }
    lexical_region.map(|identity| (identity, false))
}

pub fn apply_resolved_lifetime_parameter_identity(
    program: &TypedTrees,
    region: LifetimeParameterIdentity,
    scopes: &[super::AppliedTypeIdentityScope<'_>],
) -> Option<(LifetimeParameterIdentity, bool)> {
    let parameter = lifetime_parameter_name(program, region)?;
    for (ordinal, scope) in scopes.iter().enumerate().rev() {
        if program.lifetime_declaration_owner(scope.declaration) != region.declaration {
            continue;
        }
        let Some((_, argument)) = scope
            .lifetimes
            .iter()
            .find(|(name, _)| name == parameter.as_str())
        else {
            return Some((region, false));
        };
        return supplied_lifetime_parameter(program, scope, argument, &scopes[..ordinal]);
    }
    Some((region, false))
}

fn supplied_lifetime_parameter(
    program: &TypedTrees,
    frame: &super::AppliedTypeIdentityScope<'_>,
    argument: &str,
    outer: &[super::AppliedTypeIdentityScope<'_>],
) -> Option<(LifetimeParameterIdentity, bool)> {
    let actual = lifetime_parameter_identity(program, frame.argument_owner, argument)?;
    apply_resolved_lifetime_parameter_identity(program, actual, outer)
        .map(|(region, _)| (region, true))
}

pub fn lifetime_parameter_identity(
    program: &TypedTrees,
    lexical_owner: SymbolHandle,
    name: &str,
) -> Option<LifetimeParameterIdentity> {
    let mut owner = program.lifetime_declaration_owner(lexical_owner);
    if lexical_owner != owner
        && let Some(formals) = program
            .machine_by_symbol(lexical_owner)
            .map(|machine| machine.lifetime_parameters.as_slice())
            .or_else(|| {
                program
                    .closed_requirement_application(lexical_owner)
                    .map(|closed| closed.signature.lifetime_parameters.as_slice())
            })
        && let Some(declared) = declaration_lifetime_parameters(program, owner)
        && let Some(extra) = formals.get(declared.len()..)
        && let Some(slot) = extra.iter().position(|formal| formal.as_str() == name)
    {
        return Some(LifetimeParameterIdentity {
            declaration: lexical_owner,
            ordinal: declared.len() + slot,
        });
    }
    while owner.is_valid() {
        let parameters = declaration_lifetime_parameters(program, owner);
        if let Some(ordinal) = parameters.and_then(|parameters| {
            parameters
                .iter()
                .position(|parameter| parameter.as_str() == name)
        }) {
            return Some(LifetimeParameterIdentity {
                declaration: owner,
                ordinal,
            });
        }
        owner = program.lifetime_declaration_owner(program.declaration_scope_parent(owner));
    }
    None
}

pub fn lifetime_parameter_name(
    program: &TypedTrees,
    region: LifetimeParameterIdentity,
) -> Option<&crate::source_state::name::Identifier> {
    program
        .machine_by_symbol(region.declaration)
        .and_then(|machine| machine.lifetime_parameters.get(region.ordinal))
        .or_else(|| {
            program
                .closed_requirement_application(region.declaration)
                .and_then(|closed| closed.signature.lifetime_parameters.get(region.ordinal))
        })
        .or_else(|| {
            declaration_lifetime_parameters(program, region.declaration)?.get(region.ordinal)
        })
}

pub fn declaration_lifetime_parameters(
    program: &TypedTrees,
    owner: SymbolHandle,
) -> Option<&[crate::source_state::name::Identifier]> {
    program
        .machine_declaration_for_lexical_scope(owner)
        .map(|owner| owner.lifetime_parameters.as_slice())
        .or_else(|| {
            program
                .conformance_by_symbol(owner)
                .map(|owner| owner.lifetime_parameters.as_slice())
        })
        .or_else(|| {
            program
                .trait_definition_by_symbol(owner)
                .map(|owner| owner.lifetime_parameters.as_slice())
        })
        .or_else(|| {
            program
                .data_definition_by_symbol(owner)
                .map(|owner| owner.lifetime_parameters.as_slice())
        })
        .or_else(|| {
            program
                .trait_machine_signature(owner)
                .map(|(_, signature)| signature.lifetime_parameters.as_slice())
        })
        .or_else(|| {
            program
                .type_aliases()
                .iter()
                .find(|alias| alias.symbol == owner)
                .map(|alias| alias.lifetime_parameters.as_slice())
        })
        .or_else(|| {
            let mut rows = program
                .runtime_callable_contracts
                .iter()
                .filter(|(_, contract)| contract.signature.symbol == owner)
                .map(|(_, contract)| contract.signature.lifetime_parameters.as_slice());
            let roster = rows.next()?;
            rows.all(|other| other == roster).then_some(roster)
        })
        .or_else(|| {
            program
                .retained_static_machine_contract(owner)
                .map(|contract| contract.signature().lifetime_parameters.as_slice())
        })
}
