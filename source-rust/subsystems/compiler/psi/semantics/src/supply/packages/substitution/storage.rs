// Support file for `packages::substitution`: checks structural storage types
// (references, fixed arrays, and witness-indexed records) against a witness
// substitution while forbidding bare inline abstract witnesses.
use super::*;

impl Substitution<'_> {
    pub(super) fn storage(
        &self,
        module: &TerminalModule,
        from: StructuralTypeId,
        to: StructuralTypeId,
        nested: &mut Vec<Comparison>,
    ) -> bool {
        use application_identity::type_identity::package_applications;
        let (Some(public), Some(actual)) = (self.type_index.find(from), self.type_index.find(to))
        else {
            return false;
        };
        // An abstract type may be named behind a reference, never stored inline.
        if self.witness(from).is_some() {
            return false;
        }
        let mut replace_declaration_identity = false;
        let mut replace_requires = false;
        match (&public.shape, &actual.shape) {
            (
                StructuralTypeShape::Reference { referent, access },
                StructuralTypeShape::Reference {
                    referent: supplied,
                    access: mode,
                },
            ) => {
                if access != mode {
                    return false;
                }
                if let Some(witness) = self.witness(*referent) {
                    if witness != *supplied {
                        return false;
                    }
                } else if referent == supplied {
                    return from == to;
                } else {
                    nested.push(Comparison::Storage(*referent, *supplied));
                }
                replace_declaration_identity = true;
            }
            (
                StructuralTypeShape::FixedArray { element, length },
                StructuralTypeShape::FixedArray {
                    element: supplied,
                    length: extent,
                },
            ) => {
                if length != extent || (from != to && element == supplied) {
                    return false;
                }
                nested.push(Comparison::Storage(*element, *supplied));
            }
            (
                StructuralTypeShape::Record { fields, storage },
                StructuralTypeShape::Record {
                    fields: supplied,
                    storage: representation,
                },
            ) => {
                if !self
                    .public
                    .iter()
                    .any(|&witness| fields::nominal_uses(module, self.type_index, from, witness))
                {
                    return from == to;
                }
                let (Some(name), Some(application), Some(witnesses)) = (
                    module.identities.text(public.identity),
                    module.identities.text(actual.identity),
                    self.identities(module),
                ) else {
                    return false;
                };
                if public.declaration_identity.is_absent()
                    || public.declaration_identity != actual.declaration_identity
                    || !package_applications::substituted(name, application, &witnesses)
                    || storage != representation
                    || fields.len() != supplied.len()
                    || !crate::packages::requirements::same(
                        module,
                        self.public,
                        self.actual,
                        &public.requires,
                        &actual.requires,
                        fields,
                        supplied,
                    )
                {
                    return false;
                }
                for (field, supplied) in fields.iter().zip(supplied) {
                    if field.declaration_identity.is_absent() {
                        return false;
                    }
                    let field_matches = match (&field.field_type, &supplied.field_type) {
                        (
                            StructuralFieldType::Erased {
                                type_identity: from_ty,
                                scalar: from_scalar,
                            },
                            StructuralFieldType::Erased {
                                type_identity: to_ty,
                                scalar: to_scalar,
                            },
                        ) if from_ty != to_ty || from_scalar != to_scalar => {
                            (*from_scalar == *to_scalar || from_scalar.is_none())
                                && module
                                    .identities
                                    .text(*from_ty)
                                    .zip(module.identities.text(*to_ty))
                                    .is_some_and(|(from_text, to_text)| {
                                        self.identity_application_matches(
                                            from_text, to_text, &witnesses,
                                        ) || witnesses.iter().any(|&(w_from, w_to)| {
                                            w_from == from_text && w_to == to_text
                                        })
                                    })
                        }
                        _ => Self::field(&field.field_type, &supplied.field_type, nested),
                    };
                    if !field_matches {
                        return false;
                    }
                    if field != supplied {
                        let mut expected = field.clone();
                        expected.id = supplied.id;
                        expected.field_type = supplied.field_type.clone();
                        if expected != *supplied {
                            return false;
                        }
                    }
                }
                replace_requires = true;
            }
            _ => return from == to,
        }
        let mut expected = public.clone();
        if replace_declaration_identity {
            expected.declaration_identity = actual.declaration_identity;
        }
        if replace_requires {
            expected.requires.clone_from(&actual.requires);
        }
        expected.id = actual.id;
        expected.identity = actual.identity;
        expected.shape = actual.shape.clone();
        expected == *actual
    }
}
