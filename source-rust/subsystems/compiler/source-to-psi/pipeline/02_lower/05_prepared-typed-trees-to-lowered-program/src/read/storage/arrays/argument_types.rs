//! Compare array types at a call using the scalar arguments that supply their lengths.

use super::Program;
use crate::body::{Signature, StorageShape, ValueType};
use semantic_vocabulary::{MachineId, StructuralTypeId};
use terminal_psi::ArrayExtent;

impl Program<'_> {
    pub(in crate::read) fn array_argument_storage_matches(
        &self,
        actual: StructuralTypeId,
        expected: StructuralTypeId,
        length_matches: impl FnMut(&ArrayExtent, &ArrayExtent) -> bool,
    ) -> bool {
        self.array_storage_matches_by(actual, expected, length_matches, |a, b| a == b)
    }

    /// Compare successive array dimensions (and records containing them), then
    /// compare the storage at their leaf.
    pub(in crate::read) fn array_storage_matches_by(
        &self,
        actual: StructuralTypeId,
        expected: StructuralTypeId,
        mut length_matches: impl FnMut(&ArrayExtent, &ArrayExtent) -> bool,
        leaf_matches: impl Fn(StructuralTypeId, StructuralTypeId) -> bool,
    ) -> bool {
        self.array_storage_matches_depth(actual, expected, &mut length_matches, &leaf_matches, 0)
    }

    fn array_storage_matches_depth(
        &self,
        mut actual: StructuralTypeId,
        mut expected: StructuralTypeId,
        length_matches: &mut impl FnMut(&ArrayExtent, &ArrayExtent) -> bool,
        leaf_matches: &impl Fn(StructuralTypeId, StructuralTypeId) -> bool,
        depth: usize,
    ) -> bool {
        for step in depth..=self.records.len() {
            if leaf_matches(actual, expected) {
                return true;
            }
            let (Some(left), Some(right)) = (self.records.get(actual), self.records.get(expected))
            else {
                return false;
            };
            match (&left.shape, &right.shape) {
                (
                    StorageShape::FixedArray {
                        element: actual_element,
                        qualification: actual_qualification,
                        length: actual_length,
                    },
                    StorageShape::FixedArray {
                        element: expected_element,
                        qualification: expected_qualification,
                        length: expected_length,
                    },
                ) => {
                    if actual_qualification != expected_qualification
                        || left.multiplicity != right.multiplicity
                        || !left.requires.is_empty()
                        || !right.requires.is_empty()
                        || left.cleanup.is_some()
                        || right.cleanup.is_some()
                        || (actual_length != expected_length
                            && !length_matches(actual_length, expected_length))
                    {
                        return false;
                    }
                    actual = *actual_element;
                    expected = *expected_element;
                }
                (StorageShape::Record(actual_fields), StorageShape::Record(expected_fields)) => {
                    let same_declaration = self
                        .record_sources
                        .get(actual)
                        .zip(self.record_sources.get(expected))
                        .is_some_and(|(a, e)| {
                            a.declaration.is_valid() && a.declaration == e.declaration
                        });
                    if !same_declaration
                        || left.multiplicity != right.multiplicity
                        || !left.requires.is_empty()
                        || !right.requires.is_empty()
                        || left.cleanup.is_some()
                        || right.cleanup.is_some()
                        || left.authored_layout != right.authored_layout
                        || left.has_erased_lifetimes != right.has_erased_lifetimes
                        || left.erased != right.erased
                        || actual_fields.len() != expected_fields.len()
                    {
                        return false;
                    }
                    let mut matched_descendant = false;
                    for (af, ef) in actual_fields.iter().zip(expected_fields) {
                        if af.identity != ef.identity || af.byte_predicates != ef.byte_predicates {
                            return false;
                        }
                        if af.value_type == ef.value_type {
                            continue;
                        }
                        match (af.value_type, ef.value_type) {
                            (
                                ValueType::Record(a_st, a_qual, a_reg),
                                ValueType::Record(e_st, e_qual, e_reg),
                            ) if a_qual == e_qual
                                && a_reg == e_reg
                                && self.array_storage_matches_depth(
                                    a_st,
                                    e_st,
                                    length_matches,
                                    leaf_matches,
                                    step + 1,
                                ) =>
                            {
                                matched_descendant = true;
                            }
                            _ => return false,
                        }
                    }
                    // Records with identical field types (such as phantom-indexed data
                    // like `Bucket<M>` vs `Bucket<N>`) differ only in nominal indices,
                    // not array extents; leave them to nominal/same-family checking.
                    return matched_descendant;
                }
                _ => return false,
            }
        }
        false
    }

    /// The refinement call forwards every public input to the same position
    /// in the implementation. An array sized by one of those inputs therefore
    /// has the caller's length at this call. Each declaration still owns its
    /// original storage types and checks its body with its own const inputs.
    pub(crate) fn apply_forwarded_array_lengths(
        &self,
        caller: MachineId,
        callee: MachineId,
        required: &Signature,
        supplied: &mut Signature,
    ) {
        if !self.rigid {
            return;
        }
        let has_candidate = required
            .parameters
            .iter()
            .zip(&supplied.parameters)
            .chain(required.result.iter().zip(supplied.result.iter()))
            .any(|(actual, expected)| {
                matches!(
                    (actual, expected),
                    (ValueType::Record(a, ..), ValueType::Record(e, ..)) if a != e
                )
            });
        if !has_candidate {
            return;
        }
        let inputs = required.formal_values();
        let formals = supplied.formal_values();
        let forwarded = |actual_length: &ArrayExtent, expected_length: &ArrayExtent| {
            let (
                ArrayExtent::Parameter {
                    owner: from,
                    value: input,
                },
                ArrayExtent::Parameter {
                    owner: to,
                    value: formal,
                },
            ) = (actual_length, expected_length)
            else {
                return false;
            };
            *from == caller
                && *to == callee
                && inputs.iter().zip(&formals).any(|(actual, expected)| {
                    actual.as_ref() == Some(input) && expected.as_ref() == Some(formal)
                })
        };
        for (actual, expected) in required
            .parameters
            .iter()
            .zip(&mut supplied.parameters)
            .chain(required.result.iter().zip(supplied.result.iter_mut()))
        {
            let (ValueType::Record(actual, ..), ValueType::Record(expected, ..)) =
                (actual, expected)
            else {
                continue;
            };
            if *actual != *expected
                && self.array_argument_storage_matches(*actual, *expected, forwarded)
            {
                *expected = *actual;
            }
        }
    }
}
