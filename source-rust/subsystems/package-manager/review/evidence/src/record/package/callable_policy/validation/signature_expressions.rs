// Structural validation of contract expressions and static arguments within a signature scope.

use crate::record::package::callable_policy::validation::signature::Scope;
use crate::record::package::callable_policy::validation::signature::{
    BinderKind, Result, depth, lifetimes, operator, owned_pair, text, value_type,
};
use crate::record::{
    PackageReviewContractCallTarget, PackageReviewContractExpression,
    PackageReviewContractOperatorMeaning, PackageReviewContractStaticArgument,
    PackageReviewMatchFieldAction, PackageReviewMatchPattern,
};
// Open-addressed linear-probing set over nominal field identities (50% max load
// factor) allocated lazily only when an unsorted constructor has >16 fields.
struct FlatFieldSet<'a> {
    entries: Vec<&'a crate::record::PackageReviewNominalIdentity>,
    buckets: Vec<usize>, // Indices into `entries`, or `Self::EMPTY`.
}

impl<'a> FlatFieldSet<'a> {
    const EMPTY: usize = usize::MAX;

    fn hash_identity(identity: &crate::record::PackageReviewNominalIdentity) -> usize {
        let mut state: u64 = 0xcbf2_9ce4_8422_2325;
        for &byte in identity.path.as_bytes() {
            state ^= u64::from(byte);
            state = state.wrapping_mul(0x0000_0100_0000_01b3);
        }
        (state ^ (state >> 33)) as usize
    }

    fn from_prefix(
        prefix: impl Iterator<Item = &'a crate::record::PackageReviewNominalIdentity>,
        total_len: usize,
    ) -> Self {
        let mut set = Self {
            entries: Vec::with_capacity(total_len),
            buckets: Vec::new(),
        };
        set.rebuild_buckets(total_len.saturating_mul(2));
        for item in prefix {
            let _ = set.insert(item);
        }
        set
    }

    fn rebuild_buckets(&mut self, min_buckets: usize) {
        let bucket_count = min_buckets.next_power_of_two().max(16);
        let mask = bucket_count - 1;
        self.buckets.clear();
        self.buckets.resize(bucket_count, Self::EMPTY);
        for (entry_index, &entry) in self.entries.iter().enumerate() {
            let mut slot = Self::hash_identity(entry) & mask;
            while self.buckets[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
        }
    }

    fn insert(&mut self, identity: &'a crate::record::PackageReviewNominalIdentity) -> bool {
        if (self.entries.len() + 1).saturating_mul(2) > self.buckets.len() {
            self.rebuild_buckets(self.buckets.len().saturating_mul(2));
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_identity(identity) & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == Self::EMPTY {
                let entry_index = self.entries.len();
                self.entries.push(identity);
                self.buckets[slot] = entry_index;
                return true;
            }
            if self.entries[existing_index] == identity {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

pub(in crate::record) fn expression(
    value: &PackageReviewContractExpression,
    scope: &Scope<'_>,
    nesting: usize,
) -> Result {
    expression_in_match(value, scope, 0, nesting)
}

fn expression_in_match(
    value: &PackageReviewContractExpression,
    scope: &Scope<'_>,
    match_subjects: usize,
    nesting: usize,
) -> Result {
    depth(nesting)?;
    use PackageReviewContractExpression as Expression;
    match value {
        Expression::Boolean(_)
        | Expression::Float(_)
        | Expression::ByteSequence(_)
        | Expression::BuiltinTypeMember(_) => {}
        Expression::Integer(value) => text(value)?,
        Expression::Constant {
            declared_type,
            meaning,
        } => {
            value_type(declared_type)?;
            crate::record::public_policy::validation::validate_const_meaning(meaning, nesting + 1)?;
        }
        Expression::DomainSubject => {
            if !scope.domain_subject {
                return Err("expression has no domain or data subject binder");
            }
        }
        Expression::Parameter(ordinal) => {
            if *ordinal as usize >= scope.parameters {
                return Err("contract parameter escapes its value telescope");
            }
        }
        Expression::Result => {
            if !scope.result {
                return Err("contract result has no result value in this scope");
            }
        }
        Expression::CallbackResultRelation { binder, arguments } => {
            if !matches!(scope.static_kind(*binder), Some(BinderKind::Machine)) {
                return Err("callback result relation does not name a machine binder");
            }
            for argument in arguments {
                expression_in_match(argument, scope, match_subjects, nesting + 1)?;
            }
        }
        Expression::GenericBinder(ordinal) => {
            if scope.static_kind(*ordinal).is_none() {
                return Err("contract generic binder escapes its static telescope");
            }
        }
        Expression::Nominal(value) => value.validate_resolved()?,
        Expression::CaseMembership { subject, case } => {
            expression_in_match(subject, scope, match_subjects, nesting + 1)?;
            case.validate_resolved()?;
        }
        Expression::ZeroValue(value) | Expression::LayoutQuery { operand: value, .. } => {
            value_type(value)?
        }
        Expression::TypeEquality { left, right, .. } => {
            value_type(left)?;
            value_type(right)?;
        }
        Expression::Array(elements) => {
            for element in elements {
                expression_in_match(element, scope, match_subjects, nesting + 1)?;
            }
        }
        Expression::Constructor { data, case, fields } => {
            data.validate_resolved()?;
            if let Some(case) = case {
                owned_pair(data, case)?;
            }
            // Most constructors arrive with fields in canonical ascending order,
            // letting us prove uniqueness in one comparison per field. If order
            // breaks, small constructors (<=16 fields) do a linear prefix scan and
            // larger ones lazily build `FlatFieldSet` to avoid O(n^2) checks.
            let mut fields_strictly_ascending = true;
            let mut seen_fields: Option<FlatFieldSet<'_>> = None;
            for (field_index, field) in fields.iter().enumerate() {
                owned_pair(data, &field.field)?;
                if field_index > 0 {
                    let previous_field = &fields[field_index - 1].field;
                    if fields_strictly_ascending && previous_field < &field.field {
                        // Strictly ascending field identities guarantee uniqueness in O(1).
                    } else if previous_field == &field.field {
                        return Err("constructor repeats an exact field");
                    } else {
                        fields_strictly_ascending = false;
                        if fields.len() > 16 {
                            let seen = seen_fields.get_or_insert_with(|| {
                                FlatFieldSet::from_prefix(
                                    fields[..field_index].iter().map(|entry| &entry.field),
                                    fields.len(),
                                )
                            });
                            if !seen.insert(&field.field) {
                                return Err("constructor repeats an exact field");
                            }
                        } else if fields[..field_index]
                            .iter()
                            .any(|prior| prior.field == field.field)
                        {
                            return Err("constructor repeats an exact field");
                        }
                    }
                }
                expression_in_match(&field.value, scope, match_subjects, nesting + 1)?;
            }
        }
        Expression::Indexed {
            meaning,
            collection,
            index,
        } => {
            meaning_check(meaning)?;
            expression_in_match(collection, scope, match_subjects, nesting + 1)?;
            expression_in_match(index, scope, match_subjects, nesting + 1)?;
        }
        Expression::Range { start, end, .. } => {
            for value in [start, end].into_iter().flatten() {
                expression_in_match(value, scope, match_subjects, nesting + 1)?;
            }
        }
        Expression::Reference { target, .. } => {
            expression_in_match(target, scope, match_subjects, nesting + 1)?
        }
        Expression::AtomicLoad { value, .. } => {
            expression_in_match(value, scope, match_subjects, nesting + 1)?
        }
        Expression::CollectionLength { collection }
        | Expression::CollectionCapacity { collection } => {
            expression_in_match(collection, scope, match_subjects, nesting + 1)?
        }
        Expression::Member {
            receiver,
            member,
            case_variant,
        } => {
            expression_in_match(receiver, scope, match_subjects, nesting + 1)?;
            member.validate_resolved()?;
            if let Some(case) = case_variant {
                owned_pair(case, member)?;
            }
        }
        Expression::Cast {
            value,
            target,
            semantic_domain,
            semantic_domain_arguments,
            ..
        } => {
            expression_in_match(value, scope, match_subjects, nesting + 1)?;
            value_type(target)?;
            if let Some(domain) = semantic_domain {
                domain.validate_resolved()?;
            }
            for argument in semantic_domain_arguments {
                value_type(argument)?;
            }
        }
        Expression::Call {
            receiver,
            target,
            static_arguments,
            evidence_arguments,
            arguments,
        } => {
            if let Some(receiver) = receiver {
                expression_in_match(receiver, scope, match_subjects, nesting + 1)?;
            }
            if let PackageReviewContractCallTarget::Nominal(target) = target {
                target.validate_resolved()?;
            }
            for argument in static_arguments {
                static_argument(argument, scope, nesting + 1)?;
            }
            for argument in arguments {
                expression_in_match(argument, scope, match_subjects, nesting + 1)?;
            }
            for evidence in evidence_arguments {
                evidence.source.owner.validate_resolved()?;
                evidence.parameter.owner.validate_resolved()?;
            }
        }
        Expression::Binary {
            meaning,
            left,
            right,
            ..
        } => {
            meaning_check(meaning)?;
            expression_in_match(left, scope, match_subjects, nesting + 1)?;
            expression_in_match(right, scope, match_subjects, nesting + 1)?;
        }
        Expression::Unary { operand, .. } => {
            expression_in_match(operand, scope, match_subjects, nesting + 1)?
        }
        Expression::Match { subjects, arms } => {
            if subjects.is_empty() {
                return Err("contract match has no subjects");
            }
            for subject in subjects {
                expression_in_match(subject, scope, match_subjects, nesting + 1)?;
            }
            let inner = match_subjects
                .checked_add(subjects.len())
                .ok_or("contract match subject count overflow")?;
            for arm in arms {
                if arm.patterns.len() != subjects.len() {
                    return Err("contract match arm pattern count does not match subjects");
                }
                for pattern in &arm.patterns {
                    match pattern {
                        PackageReviewMatchPattern::Wildcard => {}
                        PackageReviewMatchPattern::Value(value) => {
                            expression_in_match(value, scope, inner, nesting + 1)?;
                        }
                        PackageReviewMatchPattern::Destructure {
                            head,
                            application_type,
                            fields,
                            guard,
                            ..
                        } => {
                            if let Some(head) = head {
                                head.validate_resolved()?;
                            }
                            if let Some(application_type) = application_type {
                                value_type(application_type)?;
                            }
                            for field in fields {
                                field.field.validate_resolved()?;
                                if let PackageReviewMatchFieldAction::Equal(expected) =
                                    &field.action
                                {
                                    expression_in_match(expected, scope, inner, nesting + 1)?;
                                }
                            }
                            if let Some(guard) = guard {
                                expression_in_match(guard, scope, inner, nesting + 1)?;
                            }
                        }
                    }
                }
                if let Some(guard) = &arm.guard {
                    expression_in_match(guard, scope, inner, nesting + 1)?;
                }
                expression_in_match(&arm.value, scope, inner, nesting + 1)?;
            }
        }
        // `SavedSubject` indexes into the cumulative stack of enclosing `Match`
        // subjects; a `case_component` projection is meaningless without the
        // matched variant's `pattern_head`.
        Expression::SavedSubject {
            depth: subject_depth,
            case_component,
            pattern_head,
        } => {
            if (*subject_depth as usize) >= match_subjects {
                return Err("saved match subject escapes its match scope");
            }
            if let Some(head) = pattern_head {
                head.validate_resolved()?;
            } else if *case_component {
                return Err("case-component saved subject requires a pattern head");
            }
        }
    }
    Ok(())
}

fn meaning_check(meaning: &PackageReviewContractOperatorMeaning) -> Result {
    if let PackageReviewContractOperatorMeaning::Declared(coordinate) = meaning {
        operator(coordinate)?;
    }
    Ok(())
}

pub(in crate::record) fn static_argument(
    value: &PackageReviewContractStaticArgument,
    scope: &Scope<'_>,
    nesting: usize,
) -> Result {
    depth(nesting)?;
    use PackageReviewContractStaticArgument as Argument;
    match value {
        Argument::Type(value) => value_type(value)?,
        Argument::GenericTypeBinder(ordinal) => {
            if !matches!(scope.static_kind(*ordinal), Some(BinderKind::Type)) {
                return Err("type argument does not name a type binder");
            }
        }
        Argument::GenericConstBinder(ordinal) => {
            if !matches!(scope.static_kind(*ordinal), Some(BinderKind::Const)) {
                return Err("const argument does not name a const binder");
            }
        }
        Argument::GenericMachineBinder(ordinal) => {
            if !matches!(scope.static_kind(*ordinal), Some(BinderKind::Machine)) {
                return Err("machine argument does not name a machine binder");
            }
        }
        Argument::GenericType {
            base,
            lifetime_arguments,
            arguments,
        } => {
            value_type(base)?;
            lifetimes(lifetime_arguments, scope)?;
            for argument in arguments {
                static_argument(argument, scope, nesting + 1)?;
            }
        }
        Argument::ConstInteger(value) => text(value)?,
        Argument::ConstBoolean(_) => {}
        Argument::ConstStructured {
            declared_type,
            canonical_value_encoding,
        } => {
            value_type(declared_type)?;
            text(canonical_value_encoding)?;
        }
        Argument::ConcreteMachine(value) => value.validate_resolved()?,
        Argument::ConformanceApplication {
            declaration,
            arguments,
            trait_identity,
            trait_arguments,
        } => {
            declaration.validate_resolved()?;
            trait_identity.validate_resolved()?;
            for argument in arguments {
                static_argument(argument, scope, nesting + 1)?;
            }
            for argument in trait_arguments {
                value_type(argument)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod match_validation_tests {
    use super::*;
    use crate::record::{
        PackageReviewMatchArm, PackageReviewMatchField, PackageReviewMatchFieldAction,
        PackageReviewMatchPattern, PackageReviewNominalIdentity, PackageReviewNominalOwner,
    };
    use semantic_vocabulary::PackageKeyIdentity;

    fn test_scope() -> Scope<'static> {
        Scope {
            outer: None,
            policy_statics: &[],
            proposition_binders: &[],
            static_offset: 0,
            lifetimes: 0,
            parameters: 1,
            result: true,
            domain_subject: false,
        }
    }

    fn resolved(path: &str) -> PackageReviewNominalIdentity {
        PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(
                PackageKeyIdentity::from_digest([9; 32]).unwrap(),
            ),
            path: path.to_owned(),
        }
    }

    #[test]
    fn match_validates_subject_scope_and_rejects_escaped_saved_subjects() {
        let scope = test_scope();
        let valid = PackageReviewContractExpression::Match {
            subjects: vec![PackageReviewContractExpression::Result],
            arms: vec![PackageReviewMatchArm {
                patterns: vec![PackageReviewMatchPattern::Destructure {
                    head: Some(resolved("m.omg::Outcome::Ok")),
                    application_type: None,
                    fields: vec![PackageReviewMatchField {
                        field: resolved("m.omg::Outcome::Ok::value"),
                        case_component: false,
                        action: PackageReviewMatchFieldAction::Bind,
                    }],
                    has_rest: false,
                    guard: None,
                }],
                guard: None,
                value: PackageReviewContractExpression::SavedSubject {
                    depth: 0,
                    case_component: false,
                    pattern_head: Some(resolved("m.omg::Outcome::Ok")),
                },
            }],
        };
        expression(&valid, &scope, 0).unwrap();

        // Empty subjects must be rejected.
        let empty = PackageReviewContractExpression::Match {
            subjects: Vec::new(),
            arms: Vec::new(),
        };
        assert!(expression(&empty, &scope, 0).is_err());

        // Escaped saved subject at top level must be rejected.
        let escaped_top = PackageReviewContractExpression::SavedSubject {
            depth: 0,
            case_component: false,
            pattern_head: None,
        };
        assert!(expression(&escaped_top, &scope, 0).is_err());

        // Escaped saved subject inside match (depth >= subjects.len()) must be rejected.
        let escaped_inner = PackageReviewContractExpression::Match {
            subjects: vec![PackageReviewContractExpression::Result],
            arms: vec![PackageReviewMatchArm {
                patterns: vec![PackageReviewMatchPattern::Wildcard],
                guard: None,
                value: PackageReviewContractExpression::SavedSubject {
                    depth: 1,
                    case_component: false,
                    pattern_head: None,
                },
            }],
        };
        assert!(expression(&escaped_inner, &scope, 0).is_err());

        // Case-component saved subject without a pattern head must be rejected.
        let headless_case = PackageReviewContractExpression::Match {
            subjects: vec![PackageReviewContractExpression::Result],
            arms: vec![PackageReviewMatchArm {
                patterns: vec![PackageReviewMatchPattern::Wildcard],
                guard: None,
                value: PackageReviewContractExpression::SavedSubject {
                    depth: 0,
                    case_component: true,
                    pattern_head: None,
                },
            }],
        };
        assert!(expression(&headless_case, &scope, 0).is_err());

        // Mismatched arm pattern count must be rejected.
        let mismatched = PackageReviewContractExpression::Match {
            subjects: vec![PackageReviewContractExpression::Result],
            arms: vec![PackageReviewMatchArm {
                patterns: Vec::new(),
                guard: None,
                value: PackageReviewContractExpression::Boolean(true),
            }],
        };
        assert!(expression(&mismatched, &scope, 0).is_err());
    }

    #[test]
    fn constructor_field_uniqueness_handles_sorted_and_large_unsorted_fields() {
        let scope = test_scope();
        let data = resolved("pkg::BigRecord");
        let make_field = |i: usize| crate::record::PackageReviewConstructorField {
            field: resolved(&format!("pkg::BigRecord::f_{i:02}")),
            value: PackageReviewContractExpression::Boolean(true),
        };

        // Sorted >16 fields take the O(1) strictly-ascending fast path.
        let sorted_fields: Vec<_> = (0..20).map(make_field).collect();
        let sorted_ctor = PackageReviewContractExpression::Constructor {
            data: data.clone(),
            case: None,
            fields: sorted_fields.clone(),
        };
        assert!(expression(&sorted_ctor, &scope, 0).is_ok());

        // Adjacent duplicate in sorted fields is rejected immediately.
        let mut adj_dup = sorted_fields.clone();
        adj_dup.insert(5, make_field(5));
        assert!(
            expression(
                &PackageReviewContractExpression::Constructor {
                    data: data.clone(),
                    case: None,
                    fields: adj_dup,
                },
                &scope,
                0,
            )
            .is_err()
        );

        // Unsorted >16 unique fields use the sorted-vector fallback and pass.
        let mut reversed_fields = sorted_fields;
        reversed_fields.reverse();
        assert!(
            expression(
                &PackageReviewContractExpression::Constructor {
                    data: data.clone(),
                    case: None,
                    fields: reversed_fields.clone(),
                },
                &scope,
                0,
            )
            .is_ok()
        );

        // Non-adjacent duplicate in >16 unsorted fields is rejected.
        let mut non_adj_dup = reversed_fields;
        non_adj_dup.push(make_field(19));
        assert!(
            expression(
                &PackageReviewContractExpression::Constructor {
                    data,
                    case: None,
                    fields: non_adj_dup,
                },
                &scope,
                0,
            )
            .is_err()
        );
    }
}
