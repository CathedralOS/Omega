//! A closed layout may be shared by uses at different lifetimes. Carry the
//! declared region of each borrowed operand, following its supplying scope.
use super::*;
use crate::source_state::data::{DataDefinition, DataField, DataMember};
use crate::source_state::type_identity::{
    LifetimeParameterIdentity, lifetime_parameter_identity, lifetime_parameter_name,
};
use crate::source_state::types::TypeConstraintNode;
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum RetainedRegion {
    Named(LifetimeParameterIdentity),
    /// An elided reference or data-application lifetime at this retained
    /// occurrence handle and slot index. In locals/signatures it receives a
    /// fresh elided region; inside the instantiated record's own members it
    /// binds to the synthetic region parameter minted for the substituted type
    /// binder.
    Elided(TypeReferenceHandle, usize),
}

pub(in crate::read) fn retained_regions(
    typed: &crate::source_state::TypedTrees,
    scope: &Arc<crate::source_state::SourceTypeScope>,
    reference: TypeReferenceHandle,
) -> Option<Vec<RetainedRegion>> {
    let root = scope.supplied_type_reference(typed, reference).ok()?;
    if root
        .scope
        .region_free_type_identity(typed, root.reference)
        .is_some()
    {
        return Some(Vec::new());
    }
    let mut output = Vec::new();
    let mut ancestors = Vec::new();
    let mut pending = vec![(scope.clone(), reference, 0usize)];
    let table = &typed.type_reference_table;
    while let Some((scope, reference, depth)) = pending.pop() {
        let supplied = scope.supplied_type_reference(typed, reference).ok()?;
        let scope = supplied.scope;
        let reference = supplied.reference;
        ancestors.truncate(depth);
        if ancestors
            .iter()
            .any(|(frame, parent)| *parent == reference && Arc::ptr_eq(frame, &scope))
        {
            return None;
        }
        if scope.region_free_type_identity(typed, reference).is_some() {
            continue;
        }
        ancestors.push((scope.clone(), reference));
        let node = table.type_reference(reference);
        let (tags, elided_count) = match node {
            TypeReferenceNode::Reference {
                lifetime: Some(tag),
                referee,
                ..
            } => {
                let pointee = scope.supplied_type_reference(typed, *referee).ok()?;
                if !pointee.scope.admits_argument(typed, pointee.reference) {
                    return None;
                }
                (std::slice::from_ref(tag), 0usize)
            }
            TypeReferenceNode::Reference {
                lifetime: None,
                referee,
                ..
            } => {
                let pointee = scope.supplied_type_reference(typed, *referee).ok()?;
                if !pointee.scope.admits_argument(typed, pointee.reference) {
                    return None;
                }
                (&[][..], 1usize)
            }
            TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                ..
            } => {
                // An implementation applied as a static argument, such as
                // `Choice<'environment, 7>`, carries its regions as data does.
                let declared = match typed.unique_data_definition_by_symbol(*base_symbol) {
                    Some(data) => data.lifetime_parameters.len(),
                    None => typed
                        .conformance_by_symbol(*base_symbol)?
                        .lifetime_parameters
                        .len(),
                };
                if lifetime_arguments.is_empty() && declared != 0 {
                    (&[][..], declared)
                } else if lifetime_arguments.len() == declared {
                    (lifetime_arguments.as_slice(), 0usize)
                } else {
                    return None;
                }
            }
            TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::FixedArray { .. } => (&[][..], 0usize),
            _ => return None,
        };
        if !tags.is_empty() {
            let owner = table.operand_lifetime_owner(reference);
            let actuals = table.operand_lifetimes(reference);
            if !actuals.is_empty() && actuals.len() != tags.len() {
                return None;
            }
            for (ordinal, tag) in tags.iter().enumerate() {
                let named = owner
                    .is_valid()
                    .then(|| lifetime_parameter_identity(typed, owner, tag.as_str()))
                    .flatten();
                // Specialization can retain a lexical tag and owner in a slot
                // whose declaration is still supplied by that owner.
                let parameter = actuals
                    .get(ordinal)
                    .copied()
                    .filter(|parameter| parameter.declaration.is_valid())
                    .or(named)?;
                if owner.is_valid() && named != Some(parameter)
                    || lifetime_parameter_name(typed, parameter)?.as_str() != tag.as_str()
                {
                    return None;
                }
                output.push(RetainedRegion::Named(parameter));
            }
        }
        for slot in 0..elided_count {
            output.push(RetainedRegion::Elided(reference, slot));
        }
        let next_depth = depth + 1;
        match node {
            TypeReferenceNode::Reference { referee, .. } => {
                pending.push((scope, *referee, next_depth));
            }
            TypeReferenceNode::Generic { arguments, .. } => {
                for &child in table.type_reference_handles(*arguments).iter().rev() {
                    pending.push((scope.clone(), child, next_depth));
                }
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                for constraint in table.constraints(*constraints).iter().rev() {
                    if let TypeConstraintNode::Domain(domain) = constraint {
                        for &arg in domain.arguments.iter().rev() {
                            pending.push((scope.clone(), arg, next_depth));
                        }
                    }
                }
                pending.push((scope, *base_type, next_depth));
            }
            TypeReferenceNode::Slice { element_type }
            | TypeReferenceNode::FixedArray { element_type, .. } => {
                pending.push((scope, *element_type, next_depth));
            }
            _ => unreachable!("handled above"),
        }
    }
    Some(output)
}

/// Bind elided reference handles inside an instantiated generic record's members
/// to the synthetic region parameters minted for its substituted type binders.
/// Authored elided lifetimes on the template's own fields are never bound here,
/// so `Elision::Members` still rejects them.
pub(in crate::read) fn bind_elided_member_regions(
    typed: &crate::source_state::TypedTrees,
    data: &DataDefinition,
    application: &crate::source_state::SourceTypeApplication,
    own_count: usize,
) -> Vec<(TypeReferenceHandle, usize, crate::read::regions::Region)> {
    if application.substitutions.is_empty() {
        return Vec::new();
    }
    let Some(origin) = data.generic_instance else {
        return Vec::new();
    };
    let TypeReferenceNode::Generic { base_symbol, .. } =
        typed.type_reference_table.type_reference(origin)
    else {
        return Vec::new();
    };
    let Some(template) = typed.unique_data_definition_by_symbol(*base_symbol) else {
        return Vec::new();
    };
    let mut synthetic_by_binder: Vec<(SymbolHandle, Vec<crate::read::regions::Region>)> =
        Vec::new();
    let mut next_ordinal = own_count;
    let mut has_elided = false;
    for (binder, argument) in &application.substitutions {
        let Some(regions) = retained_regions(typed, &application.scope, *argument) else {
            return Vec::new();
        };
        let mut elided_regions = Vec::new();
        for region in regions {
            if matches!(region, RetainedRegion::Elided(_, _)) {
                has_elided = true;
                elided_regions.push(crate::read::regions::Region::Parameter(
                    LifetimeParameterIdentity {
                        declaration: data.symbol,
                        ordinal: next_ordinal,
                    },
                ));
                next_ordinal += 1;
            }
        }
        if !elided_regions.is_empty() {
            synthetic_by_binder.push((*binder, elided_regions));
        }
    }
    if !has_elided {
        return Vec::new();
    }
    let mut bindings = Vec::new();
    let mut map_field = |expected: &DataField, actual: &DataField| {
        map_substituted_elided_regions(
            typed,
            &application.scope,
            expected.type_reference,
            actual.type_reference,
            &synthetic_by_binder,
            &mut bindings,
        );
    };
    for (expected, actual) in typed
        .data_members(template)
        .iter()
        .zip(typed.data_members(data))
    {
        match (expected, actual) {
            (DataMember::Field(expected), DataMember::Field(actual)) => {
                map_field(expected, actual);
            }
            (DataMember::Variant(expected), DataMember::Variant(actual)) => {
                for (expected, actual) in typed
                    .data_payload_fields(expected)
                    .iter()
                    .zip(typed.data_payload_fields(actual))
                {
                    map_field(expected, actual);
                }
            }
            _ => {}
        }
    }
    bindings
}

fn map_substituted_elided_regions(
    typed: &crate::source_state::TypedTrees,
    scope: &Arc<crate::source_state::SourceTypeScope>,
    template_ref: TypeReferenceHandle,
    actual_ref: TypeReferenceHandle,
    synthetic_by_binder: &[(SymbolHandle, Vec<crate::read::regions::Region>)],
    out: &mut Vec<(TypeReferenceHandle, usize, crate::read::regions::Region)>,
) {
    let table = &typed.type_reference_table;
    match (
        table.type_reference(template_ref),
        table.type_reference(actual_ref),
    ) {
        (TypeReferenceNode::Named { symbol, .. }, _) => {
            if let Some((_, regions)) = synthetic_by_binder
                .iter()
                .find(|(binder, _)| *binder == *symbol)
                && let Some(actual_regions) = retained_regions(typed, scope, actual_ref)
            {
                let elided_handles = actual_regions
                    .into_iter()
                    .filter_map(|region| match region {
                        RetainedRegion::Elided(handle, slot) => Some((handle, slot)),
                        RetainedRegion::Named(_) => None,
                    });
                for ((handle, slot), region) in elided_handles.zip(regions.iter().copied()) {
                    out.push((handle, slot, region));
                }
            }
        }
        (
            TypeReferenceNode::Reference {
                referee: expected, ..
            },
            TypeReferenceNode::Reference {
                referee: actual, ..
            },
        ) => {
            map_substituted_elided_regions(
                typed,
                scope,
                *expected,
                *actual,
                synthetic_by_binder,
                out,
            );
        }
        (
            TypeReferenceNode::Slice {
                element_type: expected,
            },
            TypeReferenceNode::Slice {
                element_type: actual,
            },
        )
        | (
            TypeReferenceNode::FixedArray {
                element_type: expected,
                ..
            },
            TypeReferenceNode::FixedArray {
                element_type: actual,
                ..
            },
        ) => {
            map_substituted_elided_regions(
                typed,
                scope,
                *expected,
                *actual,
                synthetic_by_binder,
                out,
            );
        }
        (
            TypeReferenceNode::Constrained {
                base_type: expected,
                ..
            },
            TypeReferenceNode::Constrained {
                base_type: actual, ..
            },
        ) => {
            map_substituted_elided_regions(
                typed,
                scope,
                *expected,
                *actual,
                synthetic_by_binder,
                out,
            );
        }
        (
            TypeReferenceNode::Generic {
                arguments: expected,
                ..
            },
            TypeReferenceNode::Generic {
                arguments: actual, ..
            },
        ) => {
            for (&expected, &actual) in table
                .type_reference_handles(*expected)
                .iter()
                .zip(table.type_reference_handles(*actual))
            {
                map_substituted_elided_regions(
                    typed,
                    scope,
                    expected,
                    actual,
                    synthetic_by_binder,
                    out,
                );
            }
        }
        _ => {}
    }
}
