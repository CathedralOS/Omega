// Structural signature scope, binder telescope, and lifetime-partition validation for callable policies without compiler replay.

use super::{
    signature_contracts as contracts, signature_expressions as expressions,
    signature_parameters as parameters,
};
use crate::record::public_policy::validation::scope;
use crate::record::{
    PackagePolicyCallable, PackagePolicyTypeParameter, PackagePolicyTypeParameterKind,
    PackageReviewContractExpression, PackageReviewNominalIdentity, PackageReviewOperatorCoordinate,
    PackageReviewPropositionBinder, PackageReviewPropositionBinderKind,
    PackageReviewPropositionParameterSignature, PackageReviewTypeIdentity,
};

pub(in crate::record) type Result = std::result::Result<(), &'static str>;

#[derive(Clone, Copy)]
pub(in crate::record) enum BinderKind<'a> {
    Type,
    Implementation,
    Const,
    Machine,
    Proposition(&'a PackageReviewPropositionParameterSignature),
}

#[derive(Clone, Copy)]
pub(in crate::record) struct Scope<'a> {
    pub outer: Option<&'a Scope<'a>>, // Enclosing scope for nested machine contracts or proposition binders.
    pub policy_statics: &'a [PackagePolicyTypeParameter], // Mutually exclusive with `proposition_binders` in a single frame.
    pub proposition_binders: &'a [PackageReviewPropositionBinder],
    pub static_offset: usize, // First global static binder ordinal owned by this frame.
    pub lifetimes: usize,     // Total lifetime binders visible in this scope.
    pub parameters: usize,    // Value parameter count for `Expression::Parameter` bounds.
    pub result: bool,         // True only inside `Ensures` clauses of callables with a return type.
    pub domain_subject: bool, // True only inside domain predicate/invariant validation.
}
impl Scope<'_> {
    pub(crate) fn static_kind(&self, ordinal: u32) -> Option<BinderKind<'_>> {
        let ordinal = ordinal as usize;
        if ordinal < self.static_offset {
            self.outer?.static_kind(ordinal as u32)
        } else {
            let local = ordinal - self.static_offset;
            if !self.policy_statics.is_empty() {
                return self
                    .policy_statics
                    .get(local)
                    .map(|parameter| match &parameter.kind {
                        PackagePolicyTypeParameterKind::Type => BinderKind::Type,
                        PackagePolicyTypeParameterKind::Implementation => {
                            BinderKind::Implementation
                        }
                        PackagePolicyTypeParameterKind::Const(_)
                        | PackagePolicyTypeParameterKind::Value(_) => BinderKind::Const,
                        PackagePolicyTypeParameterKind::Machine(_) => BinderKind::Machine,
                        PackagePolicyTypeParameterKind::Proposition(signature) => {
                            BinderKind::Proposition(signature)
                        }
                    });
            }
            if !self.proposition_binders.is_empty() {
                return self
                    .proposition_binders
                    .get(local)
                    .map(|binder| match &binder.kind {
                        PackageReviewPropositionBinderKind::Type => BinderKind::Type,
                        PackageReviewPropositionBinderKind::Const(_) => BinderKind::Const,
                        PackageReviewPropositionBinderKind::Machine => BinderKind::Machine,
                    });
            }
            None
        }
    }
    pub fn static_count(&self) -> usize {
        self.static_offset + self.policy_statics.len() + self.proposition_binders.len()
    }
}

fn callable_scope(callable: &PackagePolicyCallable) -> Scope<'_> {
    Scope {
        parameters: callable.parameters.len(),
        result: callable.return_type.is_some(),
        ..scope(&callable.type_parameters, callable.lifetime_parameter_count)
    }
}

pub(super) fn validate(callable: &PackagePolicyCallable) -> Result {
    let scope = callable_scope(callable);
    u32::try_from(scope.lifetimes).map_err(|_| "callable lifetime count exceeds portable width")?;
    let mut names_strictly_ascending = true;
    for (parameter_index, parameter) in callable.parameters.iter().enumerate() {
        text(&parameter.name)?;
        value_type(&parameter.type_identity)?;
        if parameter_index > 0 {
            let previous_name = &callable.parameters[parameter_index - 1].name;
            if names_strictly_ascending && previous_name < &parameter.name {
                // Strictly ascending formal names guarantee uniqueness in O(1).
            } else if previous_name == &parameter.name {
                return Err("callable signature repeats a formal name");
            } else {
                names_strictly_ascending = false;
                if callable.parameters[..parameter_index]
                    .iter()
                    .any(|prior| prior.name == parameter.name)
                {
                    return Err("callable signature repeats a formal name");
                }
            }
        }
    }
    if !callable.native_callback_parameters.is_empty()
        && callable.role != crate::record::PackagePolicyCallableRole::Boundary
    {
        return Err("only boundary callables may declare native callback parameters");
    }
    let total_native_parameters = callable
        .parameters
        .len()
        .checked_add(callable.native_callback_parameters.len())
        .ok_or("callable native parameter count overflows")?;
    for (index, callback) in callable.native_callback_parameters.iter().enumerate() {
        text(&callback.name)?;
        text(&callback.binder)?;
        if (callback.native_ordinal as usize) >= total_native_parameters {
            return Err("native callback parameter ordinal exceeds parameter count");
        }
        if callable
            .parameters
            .iter()
            .any(|parameter| parameter.name == callback.name)
            || callable.native_callback_parameters[..index]
                .iter()
                .any(|prior| {
                    prior.name == callback.name || prior.native_ordinal == callback.native_ordinal
                })
        {
            return Err("native callback parameter repeats a formal name or ordinal");
        }
    }
    if let Some(result) = &callable.return_type {
        value_type(result)?;
    }
    parameters::parameters(&scope, 0)?;
    for (next_evidence, bound) in callable.conformance_bounds.iter().enumerate() {
        if bound.binder_ordinal as usize != next_evidence {
            return Err("conformance evidence binders are not declaration ordered");
        }
        bound.trait_identity.validate_resolved()?;
        lifetimes(&bound.trait_lifetime_arguments, &scope)?;
        for argument in &bound.arguments {
            value_type(argument)?;
        }
    }
    contracts::roster(&callable.contracts, &scope, 0)?;
    for conformance in &callable.conformances {
        owned_pair(
            &conformance.trait_identity,
            &conformance.requirement_identity,
        )?;
        if let Some(alias) = &conformance.alias {
            text(alias)?;
        }
        for argument in &conformance.arguments {
            value_type(argument)?;
        }
        lifetimes(&conformance.trait_lifetime_arguments, &scope)?;
        if !matches_normalized_lifetime_partition(
            &conformance.trait_lifetime_arguments,
            &conformance.requirement_lifetime_partition,
        ) {
            return Err(
                "requirement lifetime partition differs from its actual selected lifetimes",
            );
        }
    }
    for realization in &callable.operator_realizations {
        operator(&realization.coordinate)?;
        if let Some(alias) = &realization.alias {
            text(alias)?;
        }
    }
    for realization in &callable.requirement_realizations {
        realization.requirement_identity.validate_resolved()?;
        if let Some(alias) = &realization.alias {
            text(alias)?;
        }
    }
    Ok(())
}

pub(super) fn expression(
    value: &PackageReviewContractExpression,
    callable: &PackagePolicyCallable,
) -> Result {
    let mut scope = callable_scope(callable);
    scope.result = false;
    expressions::expression(value, &scope, 0)
}

pub(in crate::record) fn text(value: &str) -> Result {
    if value.is_empty() {
        Err("empty signature identity or name")
    } else {
        Ok(())
    }
}
pub(in crate::record) fn value_type(value: &PackageReviewTypeIdentity) -> Result {
    text(&value.canonical)
}
pub(in crate::record) fn owned_pair(
    owner: &PackageReviewNominalIdentity,
    member: &PackageReviewNominalIdentity,
) -> Result {
    owner.validate_resolved()?;
    member.validate_resolved()?;
    if owner.owner != member.owner {
        Err("signature member changes its declaring package owner")
    } else {
        Ok(())
    }
}
pub(in crate::record) fn operator(value: &PackageReviewOperatorCoordinate) -> Result {
    value.identity.validate_resolved()?;
    text(&value.parameter_dispatch)
}
// Caps zero-based recursive nesting across machine contracts, contract
// expressions, and static arguments to match the policy row depth limit (128).
pub(in crate::record) fn depth(depth: usize) -> Result {
    if depth >= 128 {
        Err("signature structure exceeds bounded nesting")
    } else {
        Ok(())
    }
}
pub(in crate::record) fn lifetimes(ordinals: &[u32], scope: &Scope<'_>) -> Result {
    if ordinals
        .iter()
        .any(|ordinal| *ordinal as usize >= scope.lifetimes)
    {
        Err("signature lifetime argument escapes its containing telescope")
    } else {
        Ok(())
    }
}

// Verifies that `partition` is the exact alpha-normalized first-occurrence
// class numbering of `arguments`. Up to 32 distinct lifetime classes stay on
// the stack in `first_seen`; only larger telescopes spill into `FlatU32Set` to
// keep duplicate-class detection O(1) without heap-allocating on common calls.
fn matches_normalized_lifetime_partition(arguments: &[u32], partition: &[u32]) -> bool {
    if arguments.len() != partition.len() {
        return false;
    }
    let mut first_seen = [0u32; 32];
    let mut overflow_first_seen: Vec<u32> = Vec::new();
    let mut seen_arguments: Option<FlatU32Set> = None;
    let mut next_fresh = 0usize;
    for (&arg, &part) in arguments.iter().zip(partition.iter()) {
        let class = part as usize;
        if class == next_fresh {
            if next_fresh < first_seen.len() {
                if first_seen[..next_fresh].contains(&arg) {
                    return false;
                }
                first_seen[next_fresh] = arg;
            } else {
                let seen = seen_arguments
                    .get_or_insert_with(|| FlatU32Set::from_slice(&first_seen, arguments.len()));
                if !seen.insert(arg) {
                    return false;
                }
                overflow_first_seen.push(arg);
            }
            next_fresh += 1;
        } else if class < next_fresh {
            let expected = if class < first_seen.len() {
                first_seen[class]
            } else {
                overflow_first_seen[class - first_seen.len()]
            };
            if expected != arg {
                return false;
            }
        } else {
            return false;
        }
    }
    true
}

// Open-addressed linear-probing set over `u32` (50% max load factor, power-of-two
// bucket table) used only when a lifetime partition exceeds 32 distinct classes.
struct FlatU32Set {
    entries: Vec<u32>,
    buckets: Vec<usize>, // Indices into `entries`, or `Self::EMPTY`.
}

impl FlatU32Set {
    const EMPTY: usize = usize::MAX;

    fn hash_u32(value: u32) -> usize {
        let mut mixed = u64::from(value).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 27)) as usize
    }

    fn from_slice(prefix: &[u32], total_len: usize) -> Self {
        let mut set = Self {
            entries: Vec::with_capacity(total_len),
            buckets: Vec::new(),
        };
        set.rebuild_buckets(total_len.saturating_mul(2));
        for &value in prefix {
            let _ = set.insert(value);
        }
        set
    }

    fn rebuild_buckets(&mut self, min_buckets: usize) {
        let bucket_count = min_buckets.next_power_of_two().max(64);
        let mask = bucket_count - 1;
        self.buckets.clear();
        self.buckets.resize(bucket_count, Self::EMPTY);
        for (entry_index, &value) in self.entries.iter().enumerate() {
            let mut slot = Self::hash_u32(value) & mask;
            while self.buckets[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
        }
    }

    fn insert(&mut self, value: u32) -> bool {
        if (self.entries.len() + 1).saturating_mul(2) > self.buckets.len() {
            self.rebuild_buckets(self.buckets.len().saturating_mul(2));
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_u32(value) & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == Self::EMPTY {
                let entry_index = self.entries.len();
                self.entries.push(value);
                self.buckets[slot] = entry_index;
                return true;
            }
            if self.entries[existing_index] == value {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::matches_normalized_lifetime_partition;

    #[test]
    fn normalized_lifetime_partition_handles_small_and_large_class_counts() {
        let mut arguments: Vec<u32> = (100..145).collect();
        let mut partition: Vec<u32> = (0..45).collect();
        arguments.push(140);
        partition.push(40);
        arguments.push(105);
        partition.push(5);
        assert!(matches_normalized_lifetime_partition(
            &arguments, &partition
        ));

        let mut descending_arguments: Vec<u32> = (100..145).rev().collect();
        let mut descending_partition: Vec<u32> = (0..45).collect();
        descending_arguments.push(104);
        descending_partition.push(40);
        assert!(matches_normalized_lifetime_partition(
            &descending_arguments,
            &descending_partition
        ));
        descending_arguments.push(144);
        descending_partition.push(45);
        assert!(!matches_normalized_lifetime_partition(
            &descending_arguments,
            &descending_partition
        ));

        let mut bad_repeat = arguments.clone();
        bad_repeat[45] = 141;
        assert!(!matches_normalized_lifetime_partition(
            &bad_repeat,
            &partition
        ));

        let mut dup_fresh = arguments.clone();
        let mut dup_part = partition.clone();
        dup_fresh.push(102);
        dup_part.push(45);
        assert!(!matches_normalized_lifetime_partition(
            &dup_fresh, &dup_part
        ));

        let mut skipped_part = partition.clone();
        skipped_part.push(46);
        let mut skipped_arguments = arguments;
        skipped_arguments.push(200);
        assert!(!matches_normalized_lifetime_partition(
            &skipped_arguments,
            &skipped_part
        ));
    }
}
