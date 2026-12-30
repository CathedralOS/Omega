// Walks original canonical type-identity strings to derive declared result lifetime groups from schema region binders and verify reference access consistency.

use application_identity::type_identity::TypeIdentityPackageOwnerVisitor;
use application_identity::type_identity::TypeIdentityVisitError;
use application_identity::type_identity::visit_type_identity_package_owners;
use application_identity::type_identity::vocabulary::TypeForm;
use application_identity::type_identity::vocabulary::Unadmitted;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    BoundaryLifetimeDependency, ClosedConformanceSchema, DeclaredResultLifetime, MachineContract,
    StructuralAccess, StructuralPathSegment, StructuralTypeShape, TerminalModule,
};

type Occurrence = (u32, Vec<StructuralPathSegment>, StructuralAccess, bool);

pub(super) fn result_lifetimes(
    module: &TerminalModule,
    contract: &MachineContract,
    schema: &ClosedConformanceSchema,
) -> Result<Vec<DeclaredResultLifetime>, &'static str> {
    let (lifetimes, parameters, result) = crate::closed_conformances::definition_types(schema)?
        .ok_or("selected result has no complete original declared types")?;
    let result_type = contract
        .result
        .structural()
        .ok_or("selected reference has no original structural result")?
        .structural_type;
    signature_result_lifetimes(
        module,
        lifetimes,
        &parameters,
        result,
        result_type,
        contract.structural_parameters.iter().map(|formal| {
            (
                formal.position as usize,
                formal.structural_type,
                formal.access,
            )
        }),
    )
}

/// Recover the declared groups from signature binder ordinals and the lowered storage
/// of each formal. The input positions refer to the signature before scalar and
/// structural formals were separated into their respective lanes.
pub(super) fn signature_result_lifetimes(
    module: &TerminalModule,
    lifetimes: u32,
    parameters: &[impl AsRef<str>],
    result: &str,
    result_type: StructuralTypeId,
    structural_formals: impl Iterator<Item = (usize, StructuralTypeId, StructuralAccess)>,
) -> Result<Vec<DeclaredResultLifetime>, &'static str> {
    let types = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let results = occurrences(&types, result_type, result, lifetimes, false)?;
    let mut inputs = Vec::new();
    for (lane, (position, formal_type, formal_access)) in structural_formals.enumerate() {
        let declared = parameters
            .get(position)
            .map(AsRef::as_ref)
            .ok_or("public structural formal has no original declared type")?;
        let lane = u32::try_from(lane).map_err(|_| "public structural input roster exceeds u32")?;
        let stored_view_carrier = types.find(formal_type).is_some_and(|decl| {
            matches!(
                decl.shape,
                StructuralTypeShape::ElementView {
                    access: Some(_),
                    ..
                } | StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { access: Some(_) }
                        | terminal_psi::ByteSequenceCarrier::BoundedView {
                            access: Some(_),
                            ..
                        }
                )
            )
        });
        for (lifetime, path, access, referent) in occurrences(
            &types,
            formal_type,
            declared,
            lifetimes,
            formal_access != StructuralAccess::Owned && !stored_view_carrier,
        )? {
            let input = if referent {
                if access != formal_access {
                    return Err("public borrowed formal differs from its declared access");
                }
                BoundaryLifetimeDependency::Referent {
                    argument_index: lane,
                    access,
                }
            } else {
                BoundaryLifetimeDependency::Stored {
                    argument_index: lane,
                    path,
                    access,
                }
            };
            inputs.push((lifetime, input));
        }
    }
    if inputs.len() > 1 && !inputs.is_sorted() {
        inputs.sort_unstable();
    }
    let mut results = results;
    if results.len() > 1 && !results.is_sorted() {
        results.sort_unstable();
    }
    let mut groups: Vec<(u32, DeclaredResultLifetime)> = Vec::new();
    let mut input_cursor = 0;
    for (lifetime, path, _, _) in results {
        if !groups
            .last()
            .is_some_and(|(known, _)| !(*known != lifetime))
        {
            while input_cursor < inputs.len() && inputs[input_cursor].0 < lifetime {
                input_cursor += 1;
            }
            let start = input_cursor;
            while input_cursor < inputs.len() && inputs[input_cursor].0 == lifetime {
                input_cursor += 1;
            }
            let mut sources = Vec::with_capacity(input_cursor - start);
            for (_, input) in &inputs[start..input_cursor] {
                if sources.last() != Some(input) {
                    sources.push(input.clone());
                }
            }
            groups.push((
                lifetime,
                DeclaredResultLifetime {
                    inputs: sources,
                    results: Vec::new(),
                },
            ));
        }
        let target = &mut groups
            .last_mut()
            .expect("the declared lifetime group was just installed")
            .1
            .results;
        if target.last() != Some(&path) {
            target.push(path);
        }
    }
    let mut groups = groups
        .into_iter()
        .map(|(_, group)| group)
        .collect::<Vec<_>>();
    if groups.len() > 1 && !groups.is_sorted() {
        groups.sort_unstable();
    }
    Ok(groups)
}

fn occurrences(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    identity: &str,
    lifetimes: u32,
    borrowed_formal: bool,
) -> Result<Vec<Occurrence>, &'static str> {
    let mut visitor = DeclaredTypeWalk {
        types,
        root,
        lifetimes,
        borrowed_formal,
        depth: 0,
        metadata_depth: 0,
        callable_depth: 0,
        remaining: identity.len().saturating_mul(2),
        stack: Vec::new(),
        path: Vec::new(),
        occurrences: Vec::new(),
    };
    visit_type_identity_package_owners(identity, &mut visitor).map_err(|reason| match reason {
        TypeIdentityVisitError::MalformedIdentity => "original public type identity is malformed",
        TypeIdentityVisitError::ResourceLimitExceeded => {
            "original public type exceeds the declared frontier resource budget"
        }
        TypeIdentityVisitError::AllocationFailed => "original public type allocation failed",
        TypeIdentityVisitError::UnknownPackage => "original public type has an unknown package",
        TypeIdentityVisitError::UnsupportedEmbeddedName => {
            "original public type has an unserved embedded declaration"
        }
        TypeIdentityVisitError::Unadmitted(Unadmitted::InvalidIdentity) => {
            "original public type has no admitted nominal identity"
        }
        TypeIdentityVisitError::Unadmitted(Unadmitted::ApplicationScope) => {
            "original public type has an unserved declared lifetime frontier"
        }
    })?;
    // Lifetime groups omit access, so compare each original reference with
    // its current storage before grouping. Otherwise a rewritten result
    // could retain every lifetime while gaining write permission.
    for (_, path, access, referent) in &visitor.occurrences {
        if *referent {
            continue; // The caller checks the formal's separate access column.
        }
        let actual = family_path_tip(types, root, path)
            .and_then(|tip| crate::stored_reference_access(&tip.shape));
        if actual != Some(*access) {
            return Err("public reference path or access differs from its original declared type");
        }
    }
    // Distinct nested references cannot collapse to the same current leaf.
    // A borrowed formal's outer referent and its stored child are separate
    // observations even when both have an empty projected path.
    if visitor.occurrences.len() > 1
        && !visitor
            .occurrences
            .windows(2)
            .all(|pair| (pair[0].3, &pair[0].1) < (pair[1].3, &pair[1].1))
    {
        visitor
            .occurrences
            .sort_unstable_by(|left, right| (left.3, &left.1).cmp(&(right.3, &right.1)));
        if visitor
            .occurrences
            .windows(2)
            .any(|pair| (pair[0].3, &pair[0].1) == (pair[1].3, &pair[1].1))
        {
            return Err("original public references collapse to the same current storage path");
        }
    }
    Ok(visitor.occurrences)
}

/// The declaration a declared path reaches. `AllElements` names every element
/// of a fixed array or element view, so it steps to the one element type they
/// share; a byte sequence has no element declaration and reaches none.
fn family_path_tip<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    mut root: StructuralTypeId,
    mut path: &[StructuralPathSegment],
) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
    loop {
        let Some(family) = path
            .iter()
            .position(|segment| *segment == StructuralPathSegment::AllElements)
        else {
            return crate::runtime_structural_path_tip(types, root, path);
        };
        let parent = crate::runtime_structural_path_tip(types.clone(), root, &path[..family])?;
        match parent.shape {
            StructuralTypeShape::FixedArray { element, .. }
            | StructuralTypeShape::ElementView { element, .. } => {
                root = element;
                path = &path[family + 1..];
            }
            _ => return None,
        }
    }
}

struct DeclaredTypeWalk<'index, 'module> {
    types: &'index crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'module>,
    root: StructuralTypeId,
    lifetimes: u32, // Upper bound on valid schema region ordinals (`0..lifetimes`).
    borrowed_formal: bool, // True when walking a borrowed formal whose outermost reference is the parameter's own referent.
    depth: usize,          // Nesting guard, capped at 128 in `enter`.
    metadata_depth: usize, // Non-zero inside type metadata; region occurrences there are ignored.
    callable_depth: usize, // Non-zero inside callable types; inner regions belong to the callable, not this signature.
    remaining: usize, // Byte budget (`identity.len() * 2`) against adversarial type-identity expansion.
    stack: Vec<(TypeForm, usize)>, // Active type forms paired with `path.len()` on entry for truncation on leave.
    path: Vec<StructuralPathSegment>,
    occurrences: Vec<Occurrence>,
}

impl TypeIdentityPackageOwnerVisitor for DeclaredTypeWalk<'_, '_> {
    fn enter(&mut self) -> Result<(), TypeIdentityVisitError> {
        if self.depth == 128 {
            return Err(TypeIdentityVisitError::ResourceLimitExceeded);
        }
        self.depth += 1;
        Ok(())
    }

    fn leave(&mut self) {
        self.depth -= 1;
    }

    fn reserve(&mut self, bytes: usize) -> Result<(), TypeIdentityVisitError> {
        self.remaining = self
            .remaining
            .checked_sub(bytes)
            .ok_or(TypeIdentityVisitError::ResourceLimitExceeded)?;
        Ok(())
    }

    fn package_owner(&mut self, _: [u8; 32]) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn embedded_name(&mut self, _: &str) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn enter_type_metadata(&mut self) {
        self.metadata_depth += 1;
    }

    fn leave_type_metadata(&mut self) {
        self.metadata_depth -= 1;
    }

    fn enter_type(&mut self, form: TypeForm) -> Result<(), TypeIdentityVisitError> {
        let previous = self.path.len();
        if self.metadata_depth == 0
            && self.callable_depth == 0
            && let Some((parent, _)) = self.stack.last()
        {
            match parent {
                TypeForm::Reference | TypeForm::MutableReference | TypeForm::WriteOnlyReference
                    if !(self.borrowed_formal && self.outer_reference()) =>
                {
                    let tip = family_path_tip(self.types, self.root, &self.path)
                        .ok_or(TypeIdentityVisitError::MalformedIdentity)?;
                    if matches!(tip.shape, StructuralTypeShape::Reference { .. }) {
                        self.path.push(StructuralPathSegment::Referent);
                    }
                }
                TypeForm::Slice | TypeForm::Array => {
                    self.path.push(StructuralPathSegment::AllElements);
                }
                TypeForm::Unit
                | TypeForm::Nominal
                | TypeForm::CompilerType
                | TypeForm::Reference
                | TypeForm::MutableReference
                | TypeForm::WriteOnlyReference
                | TypeForm::Constrained
                | TypeForm::Generic
                | TypeForm::Named
                | TypeForm::IndexExpression
                | TypeForm::Callable => {}
            }
        }
        if self.metadata_depth == 0
            && self.callable_depth == 0
            && matches!(
                form,
                TypeForm::Nominal | TypeForm::Named | TypeForm::Generic
            )
        {
            let tip = family_path_tip(self.types, self.root, &self.path);
            let is_byte_element = tip.is_none()
                && self.path.last() == Some(&StructuralPathSegment::AllElements)
                && family_path_tip(self.types, self.root, &self.path[..self.path.len() - 1])
                    .is_some_and(|parent| {
                        matches!(parent.shape, StructuralTypeShape::ByteSequence(..))
                    });
            if !is_byte_element {
                let tip = tip.ok_or(TypeIdentityVisitError::MalformedIdentity)?;
                // A nominal application's lifetime arguments do not identify
                // its fields. Missing declaration-owned field correspondence
                // cannot be interpreted as an empty borrowed frontier, including
                // behind an outer reference that stops an ordinary leaf walk.
                if !crate::descriptors::descriptor_results::owned_shape::plain_owned_shape_indexed(
                    self.types, tip.id,
                ) {
                    return Err(TypeIdentityVisitError::UnsupportedEmbeddedName);
                }
            }
        }
        if form == TypeForm::Callable {
            self.callable_depth += 1;
        }
        self.stack.push((form, previous));
        Ok(())
    }

    fn leave_type(&mut self, form: TypeForm) {
        if form == TypeForm::Callable {
            self.callable_depth -= 1;
        }
        let (_, previous) = self.stack.pop().expect("the canonical type walk is nested");
        self.path.truncate(previous);
    }

    fn schema_region(&mut self, ordinal: u32) -> Result<(), TypeIdentityVisitError> {
        if self.callable_depth != 0 {
            return Ok(());
        }
        if ordinal >= self.lifetimes {
            return Err(TypeIdentityVisitError::MalformedIdentity);
        }
        if self.metadata_depth != 0 {
            return Ok(());
        }
        // Type arguments describe the nominal application, not the fields
        // it stores. Its declaration-owned frontier must be available before
        // those occurrences can supply any result lifetime.
        if self
            .stack
            .iter()
            .any(|(form, _)| matches!(form, TypeForm::Generic))
        {
            return Err(TypeIdentityVisitError::Unadmitted(
                Unadmitted::ApplicationScope,
            ));
        }
        let access = match self.stack.last().map(|(form, _)| *form) {
            Some(TypeForm::Reference) => StructuralAccess::SharedBorrow,
            Some(TypeForm::MutableReference) => StructuralAccess::MutableBorrow,
            Some(TypeForm::WriteOnlyReference) => StructuralAccess::WriteOnlyBorrow,
            _ => return Err(TypeIdentityVisitError::MalformedIdentity),
        };
        self.occurrences.push((
            ordinal,
            self.path.clone(),
            access,
            self.borrowed_formal && self.outer_reference(),
        ));
        Ok(())
    }
}

impl DeclaredTypeWalk<'_, '_> {
    fn outer_reference(&self) -> bool {
        self.stack
            .iter()
            .filter(|(form, _)| *form != TypeForm::Constrained)
            .count()
            == 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{ScalarType, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
        StructuralTypeDeclaration, TerminalIdentityIndex,
    };

    fn id(value: u64) -> StructuralTypeId {
        StructuralTypeId::new(value).unwrap()
    }

    fn module() -> TerminalModule {
        let declaration = |value, shape| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: id(value),
            identity: TerminalIdentityIndex(value as u32),
            shape,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let mut module = TerminalModule::declarations();
        module.types.structural_types = vec![
            declaration(
                1,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            declaration(
                2,
                StructuralTypeShape::Reference {
                    referent: id(1),
                    access: StructuralAccess::MutableBorrow,
                },
            ),
            declaration(
                3,
                StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::Packed,
                    fields: (1..=2)
                        .map(|value| StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralFieldId::new(value).unwrap(),
                            identity: TerminalIdentityIndex(value as u32),
                            field_type: StructuralFieldType::Structural(id(2)),
                            relevance: BindingRelevance::Relevant,
                            inline_carrier: None,
                            storage: None,
                        })
                        .collect(),
                },
            ),
            declaration(
                4,
                StructuralTypeShape::Reference {
                    referent: id(3),
                    access: StructuralAccess::MutableBorrow,
                },
            ),
        ];
        module.types.structural_types.push(declaration(
            5,
            StructuralTypeShape::Reference {
                referent: id(2),
                access: StructuralAccess::MutableBorrow,
            },
        ));
        module
    }

    #[test]
    fn reference_access_and_nested_paths_match_the_original_declaration() {
        let module = module();
        let types = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let scalar = "compiler-type(atom(bool))";
        let reference = format!("ref-mut({scalar},region(owner(schema),ordinal(0)))");
        assert_eq!(
            occurrences(&types, id(2), &reference, 1, false).unwrap(),
            vec![(0, Vec::new(), StructuralAccess::MutableBorrow, false)],
        );
        let nested = format!("ref-mut({reference},region(owner(schema),ordinal(0)))");
        assert_eq!(
            occurrences(&types, id(5), &nested, 1, false).unwrap(),
            vec![
                (0, Vec::new(), StructuralAccess::MutableBorrow, false),
                (
                    0,
                    vec![StructuralPathSegment::Referent],
                    StructuralAccess::MutableBorrow,
                    false
                ),
            ],
        );
        assert_eq!(
            occurrences(
                &types,
                id(2),
                &reference.replace("ref-mut(", "ref("),
                1,
                false
            ),
            Err("public reference path or access differs from its original declared type"),
        );
        assert_eq!(
            occurrences(&types, id(2), &nested, 1, false),
            Err("public reference path or access differs from its original declared type"),
            "flattening a nested result cannot retain its original paths",
        );
    }

    #[test]
    fn result_binder_distinguishes_borrowed_input_from_caller_choice() {
        let module = module();
        let scalar = "compiler-type(atom(bool))";
        let input = "ref-mut(compiler-type(atom(bool)),region(owner(schema),ordinal(0)))";
        let independent = input.replace("ordinal(0)", "ordinal(1)");
        let groups = |result: &str| {
            signature_result_lifetimes(
                &module,
                2,
                &[scalar, input],
                result,
                id(2),
                [(1, id(1), StructuralAccess::MutableBorrow)].into_iter(),
            )
            .unwrap()
        };

        assert_eq!(
            groups(input),
            [DeclaredResultLifetime {
                inputs: vec![BoundaryLifetimeDependency::Referent {
                    argument_index: 0,
                    access: StructuralAccess::MutableBorrow
                }],
                results: vec![Vec::new()],
            }]
        );
        assert_eq!(
            groups(&independent),
            [DeclaredResultLifetime {
                inputs: Vec::new(),
                results: vec![Vec::new()],
            }]
        );
    }

    #[test]
    fn a_nominal_reference_frontier_needs_its_field_definition() {
        let module = module();
        let types = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let nominal = format!("nominal(package-owner(32:{}),path(Pair))", "11".repeat(32));
        let outer = format!("ref-mut({nominal},region(owner(schema),ordinal(0)))");
        for (root, identity) in [(id(3), nominal.as_str()), (id(4), outer.as_str())] {
            assert_eq!(
                occurrences(&types, root, identity, 2, false),
                Err("original public type has an unserved embedded declaration"),
                "neither missing fields nor an outer reference may hide the inner lifetimes",
            );
        }
    }
}
