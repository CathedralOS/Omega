//! Review the native bindings the package's Build evaluated for this target.
//! Target settlement alone omits bindings no runtime entry reaches.

mod unused;

use super::super::{
    calling,
    declarations::unavailable,
    input::PolicySource,
    providers::{AcceptedDeclarations, symbol_key},
};
use build_providers::plans::{EvaluatedNativeBinding, ServiceSchema};
use diagnostics::Diagnostic;
use package_compilation::{NativeBindingProducer, PackageDependencyClosure};
use review_evidence::record::{
    PackagePolicyEvaluatedBindingProducer, PackagePolicyNativeBinding,
    PackagePolicyProviderBinding, PackagePolicyProviderEvaluatedSyscall,
    PackagePolicyServiceMethod, PackageReviewForeignLocator, PackageReviewNominalIdentity,
    PackageReviewNominalOwner,
};
use semantic_vocabulary::{ForeignLocatorCandidate, PackageKeyIdentity};
use target::TargetProfile;

/// An authored binding's source identity and checked method. Its final calling
/// plan and native receipt arrive with the selected target.
pub(in crate::planning::package_review) struct PreparedNativeBindings {
    package: PackageKeyIdentity,
    target: TargetProfile,
    rows: Vec<NativeDeclaration>,
    unused: Vec<PackagePolicyNativeBinding>,
    declared: Vec<PackagePolicyServiceMethod>,
}

struct NativeDeclaration {
    policy_index: usize,
    boundary: semantic_vocabulary::BoundaryMachineId,
    callable: String,
    abi: semantic_vocabulary::CallingAbiIdentity,
    application: Option<String>,
    producer: PackagePolicyEvaluatedBindingProducer,
    native_callbacks: Vec<review_evidence::record::PackageReviewNativeCallbackParameter>,
}

pub(in crate::planning::package_review) fn prepare(
    input: &PolicySource<'_>,
    checked: &compiler::SelectedProviderResult,
    package: PackageKeyIdentity,
    target: TargetProfile,
    declarations: &AcceptedDeclarations<'_>,
) -> Result<PreparedNativeBindings, Vec<Diagnostic>> {
    let target_name = target.target_name();
    let mut origins = Vec::new();
    let mut slots = Vec::new();
    for supply in input.declarations.native_supplies() {
        if supply.selection.target.canonical_name() != target_name {
            continue;
        }
        let selection = &supply.selection;
        origins.push((
            (
                selection.supplier_package,
                selection.source_occurrence_digest,
            ),
            supply,
            false,
        ));
        slots.push(selection.subject);
    }
    if origins.is_empty() {
        return Ok(PreparedNativeBindings {
            package,
            target,
            rows: Vec::new(),
            unused: Vec::new(),
            declared: Vec::new(),
        });
    }
    let accepted = declarations.accepted;
    let module = accepted.module();
    let source = input.typed();
    let mut requirements = accepted
        .boundary_requirements_declared()
        .map_err(|reason| vec![reason])?;
    if requirements.len() > 1 {
        requirements.sort_unstable_by_key(|row| row.boundary);
    }
    if origins.len() > 1 {
        origins.sort_by_key(|row| row.0);
    }
    if slots.len() > 1 {
        slots.sort_unstable_by_key(|slot| symbol_key(*slot));
        slots.dedup();
    }
    let schemas = slots
        .into_iter()
        .map(|slot| {
            let schema = accepted
                .slot_schema(slot)
                .map(ServiceSchema::from_declaration)
                .ok_or_else(|| unavailable("the native binding's complete requirement schema"))?;
            let mut methods = (0..schema.declaration.methods.len()).collect::<Vec<_>>();
            if methods.len() > 1 {
                methods.sort_unstable_by_key(|index| {
                    schema.identity_text(schema.declaration.methods[*index].requirement_identity)
                });
            }
            Ok::<_, Vec<Diagnostic>>((slot, schema, methods))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let product = input
        .sources()
        .dependency_closure()
        .ok_or_else(|| unavailable("the native binding's Product dependency closure"))?;
    // Target review already validated which closed requirements each Build
    // decision supplies. One generic decision can have several checked calls.
    let reviewed = checked
        .package_review()
        .ok_or_else(|| unavailable("the package's target review plan"))?
        .bindings
        .as_ref()
        .map_err(Clone::clone)?;
    let mut rows = Vec::with_capacity(reviewed.rows.len());
    let mut declared = Vec::with_capacity(reviewed.rows.len());
    for reviewed_row in &reviewed.rows {
        let index = lookup_sorted_by_key(&requirements, &reviewed_row.boundary, |row| row.boundary)
            .map_err(|_| unavailable("the reviewed native binding's checked declaration"))?;
        let declaration = &requirements[index];
        let origin = &reviewed_row.materialization;
        let origin_key = (origin.supplier_package, origin.source_occurrence_digest);
        let range = sorted_key_range(&origins, &origin_key, |row| &row.0);
        let mut matched = None;
        for (_, supply, represented) in &mut origins[range] {
            if supply.selection.subject == declaration.slot
                && supply
                    .materialization_for(source, declaration.requirement)
                    .map_err(|reason| {
                        vec![
                            Diagnostic::error(reason).with_refusal_kind(
                                diagnostics::BuildRefusalKind::PackageReviewInvalid,
                            ),
                        ]
                    })?
                    .as_ref()
                    == Some(origin)
            {
                if matched.replace(*supply).is_some() {
                    return Err(unavailable(
                        "a single Build decision for the reviewed native requirement",
                    ));
                }
                *represented = true;
            }
        }
        let supply =
            matched.ok_or_else(|| unavailable("the native requirement's Build decision"))?;
        let selection = &supply.selection;
        let producer = binding_producer(product, selection.supplier_package, &selection.producer)?;
        let boundary = module
            .boundary_machine(declaration.boundary)
            .ok_or_else(|| unavailable("the native binding's checked boundary"))?;
        let (service, signature) = source
            .trait_machine_signature(declaration.requirement)
            .filter(|(service, signature)| {
                service.symbol == declaration.slot && signature.symbol == declaration.requirement
            })
            .ok_or_else(|| unavailable("the native binding's declared requirement"))?;
        let canonical = source.trait_requirement_callable_identity_text(service, signature);
        let application = selection
            .application
            .map(|handle| {
                let handle =
                    source_compiler::compile_product::provider_declarations::source_application(
                        handle,
                    );
                let closed = source
                    .product_requirement_application(handle)
                    .map_err(unavailable)?;
                if closed.signature.symbol != selection.requirement
                    || closed.declaring_trait != selection.subject
                {
                    return Err(unavailable(
                        "the native binding's exact closed requirement application",
                    ));
                }
                let identity = source
                    .product_operand_application_identity(handle)
                    .map_err(unavailable)?
                    .ok_or_else(|| {
                        unavailable("the native binding's complete application identity")
                    })?;
                if identity != canonical {
                    return Err(unavailable(
                        "the native binding's unchanged closed callable identity",
                    ));
                }
                Ok::<_, Vec<Diagnostic>>(identity)
            })
            .transpose()?
            .or_else(|| {
                source
                    .closed_requirement_application(signature.symbol)
                    .map(|_| canonical.clone())
            });
        let boundary_callable = boundary
            .declaration
            .as_ref()
            .and_then(|declaration| module.identities.text(declaration.source.callable));
        if boundary_callable != Some(canonical.as_str()) {
            return Err(unavailable(
                "the native binding's complete callable identity",
            ));
        }
        let abi =
            direct_boundary_bindings::DirectBoundaryLeaf::declared_calling_abi(module, boundary.id)
                .map_err(|reason| unavailable(&reason))?;
        let declared_identity = module
            .identities
            .text(abi.requirement_identity)
            .ok_or_else(|| unavailable("the native binding's original method identity"))?;
        let template = source
            .closed_requirement_application(signature.symbol)
            .map_or(signature.symbol, |application| application.template);
        let (_, declared_signature) = source
            .trait_machine_signature(template)
            .filter(|(owner, _)| owner.symbol == service.symbol)
            .ok_or_else(|| unavailable("the native binding's original method declaration"))?;
        if source.trait_requirement_callable_identity_text(service, declared_signature)
            != declared_identity
        {
            return Err(unavailable(
                "the native binding's exact original schema method",
            ));
        }
        let schema_index =
            lookup_sorted_by_key(&schemas, &symbol_key(declaration.slot), |(slot, _, _)| {
                symbol_key(*slot)
            })
            .map_err(|_| unavailable("the exact native binding service schema"))?;
        let (_, schema, methods) = &schemas[schema_index];
        let index = unique_schema_method_index(schema, methods, declared_identity)
            .ok_or_else(|| unavailable("one native binding method in the exact schema"))?;
        let method = &schema.declaration.methods[index];
        let (method, _) = input.checked_method(
            signature,
            boundary,
            method,
            schema,
            input.nominal(template)?,
            input.nominal(service.symbol)?,
            None,
            declarations,
            false,
        )?;
        declared.push((rows.len(), method));
        rows.push(NativeDeclaration {
            policy_index: 0,
            boundary: boundary.id,
            callable: canonical,
            abi: abi
                .identity(&module.identities)
                .map_err(|reason| unavailable(&reason))?,
            application,
            producer,
            native_callbacks: declared_signature
                .native_callback_parameters
                .iter()
                .map(
                    |callback| review_evidence::record::PackageReviewNativeCallbackParameter {
                        name: callback.name.as_str().to_owned(),
                        binder: callback.binder.as_str().to_owned(),
                        native_ordinal: callback.native_ordinal,
                    },
                )
                .collect(),
        });
    }
    let mut unused = Vec::with_capacity(reviewed.unused_generic_imports.len());
    for (materialization, import) in &reviewed.unused_generic_imports {
        let origin_key = (
            materialization.supplier_package,
            materialization.source_occurrence_digest,
        );
        let range = sorted_key_range(&origins, &origin_key, |row| &row.0);
        if range.is_empty() {
            return Err(unavailable("the unused import's Build occurrence"));
        }
        let mut matching = origins[range]
            .iter_mut()
            .filter(|(_, supply, _)| supply.materialization() == *materialization);
        let Some((_, supply, represented)) = matching.next() else {
            return Err(unavailable("the unused import's exact Build decision"));
        };
        if *represented || matching.next().is_some() || import.locator().target() != target {
            return Err(unavailable("one unused generic import for its target"));
        }
        *represented = true;
        let slot = supply.selection.subject;
        let schema_index = lookup_sorted_by_key(&schemas, &symbol_key(slot), |(slot, _, _)| {
            symbol_key(*slot)
        })
        .map_err(|_| unavailable("the unused import's service declaration"))?;
        let (_, schema, methods) = &schemas[schema_index];
        if schema.declaration.declaration_commitment() != materialization.service_declaration {
            return Err(unavailable("the unused import's exact service contract"));
        }
        if materialization.supplier_package == package {
            let producer = binding_producer(product, package, &supply.selection.producer)?;
            unused.push(unused::project(
                input,
                schema,
                methods,
                supply.selection.requirement,
                materialization.source_occurrence_digest,
                import,
                producer,
            )?);
        }
    }
    if let Some((_, missing, _)) = origins.iter().find(|(_, _, represented)| !represented) {
        let name = source
            .symbols
            .display_path(missing.selection.requirement, "::");
        return Err(vec![
            Diagnostic::error(format!(
                "package review omitted the Build binding for native requirement `{name}`"
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid)
            .with_source_span(missing.selection.source_span),
        ]);
    }
    // Source coverage searches declarations by requirement identity. The
    // retained rows follow the order of the target's checked bindings.
    if declared.len() > 1 {
        declared.sort_by(|(left, left_method), (right, right_method)| {
            let left = &rows[*left];
            let right = &rows[*right];
            (
                &left_method.requirement,
                &left.application,
                &left.producer.callable_identity,
            )
                .cmp(&(
                    &right_method.requirement,
                    &right.application,
                    &right.producer.callable_identity,
                ))
        });
    }
    let declared = declared
        .into_iter()
        .enumerate()
        .map(|(policy_index, (source_index, method))| {
            rows[source_index].policy_index = policy_index;
            method
        })
        .collect();
    Ok(PreparedNativeBindings {
        package,
        target,
        rows,
        declared,
        unused,
    })
}

fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match compare(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by(compare) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    lookup_sorted_by(slice, |entry| key(entry).cmp(target))
}

fn contains_sorted<T: Ord>(slice: &[T], target: &T) -> bool {
    lookup_sorted_by(slice, |entry| entry.cmp(target)).is_ok()
}

fn sorted_key_range<T, K: Ord>(
    sorted: &[T],
    target: &K,
    key: impl Fn(&T) -> &K,
) -> std::ops::Range<usize> {
    let start = first_sorted_index_by(sorted, |row| key(row) < target);
    if start == sorted.len() || key(&sorted[start]) != target {
        return start..start;
    }
    if start + 1 == sorted.len() || key(&sorted[start + 1]) != target {
        return start..start + 1;
    }
    let end = start + 2 + first_sorted_index_by(&sorted[start + 2..], |row| key(row) == target);
    start..end
}

fn unique_sorted_entry_by_key<T, K: Ord>(
    sorted: &[T],
    target: K,
    key: impl Fn(&T) -> K,
) -> Option<&T> {
    let first = first_sorted_index_by(sorted, |row| key(row) < target);
    let candidate = sorted.get(first)?;
    if key(candidate) != target {
        return None;
    }
    if sorted
        .get(first + 1)
        .is_some_and(|next| key(next) == target)
    {
        return None;
    }
    Some(candidate)
}

pub(super) fn unique_schema_method_index(
    schema: &ServiceSchema,
    sorted_methods: &[usize],
    identity: &str,
) -> Option<usize> {
    unique_sorted_entry_by_key(sorted_methods, identity, |&index| {
        schema.identity_text(schema.declaration.methods[index].requirement_identity)
    })
    .copied()
}

fn binding_producer(
    product: &PackageDependencyClosure,
    supplier: PackageKeyIdentity,
    producer: &NativeBindingProducer,
) -> Result<PackagePolicyEvaluatedBindingProducer, Vec<Diagnostic>> {
    if producer.package != supplier || !contains_sorted(product.packages(), &supplier) {
        return Err(unavailable(
            "the native binding's supplying Build in the Product dependency closure",
        ));
    }
    Ok(PackagePolicyEvaluatedBindingProducer {
        declaration: PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(supplier),
            path: producer.declaration_path.clone(),
        },
        package: Some(supplier),
        callable_identity: producer.callable_identity.clone(),
    })
}

impl PreparedNativeBindings {
    pub(in crate::planning::package_review) fn declared(&self) -> &[PackagePolicyServiceMethod] {
        &self.declared
    }

    pub(in crate::planning::package_review) fn finish(
        self,
        checked: &compiler::SelectedProviderResult,
        target: TargetProfile,
        opaque_selections: &[super::super::representations::SelectedOpaqueRecord],
    ) -> Result<Vec<PackagePolicyNativeBinding>, Vec<Diagnostic>> {
        if target != self.target || checked.target_profile() != Some(target) {
            return Err(unavailable("the complete selected native supply custody"));
        }
        let realization = checked.realization();
        let selected = realization.evaluated_native_bindings();
        let reviewed = match checked.package_review() {
            Some(review) => review.bindings.as_ref().map_err(Clone::clone)?,
            None if self.rows.is_empty() && self.unused.is_empty() && selected.is_empty() => {
                return Ok(Vec::new());
            }
            None => return Err(unavailable("the package's target review plan")),
        };
        if reviewed.rows.len() != self.rows.len() {
            return Err(unavailable("the complete selected native supply custody"));
        }

        if self.rows.is_empty() && selected.is_empty() {
            let mut policies = self.unused;
            if policies.len() > 1 {
                policies.sort_by(|left, right| left.key().cmp(&right.key()));
            }
            return Ok(policies);
        }
        let mut receipts = Vec::with_capacity(reviewed.rows.len());
        for (source, row) in self.rows.iter().zip(&reviewed.rows) {
            if source.boundary != row.boundary || row.binding.target() != target {
                return Err(unavailable("the complete selected native supply custody"));
            }
            receipts.push((
                row.boundary,
                row.binding.receipt().identity_digest(),
                source.callable.as_str(),
            ));
        }
        verify_reviewed_receipt_boundaries_unique(&mut receipts)?;
        if !selected.is_empty() {
            sort_receipts_for_lookup(&mut receipts);
            for binding in selected {
                if binding.target() != target {
                    return Err(unavailable("the complete selected native supply custody"));
                }
                let origin = binding
                    .receipt()
                    .build_origin()
                    .ok_or_else(|| unavailable("the selected native binding's Build origin"))?;
                let requirement = realization
                    .evaluated_binding_identities()
                    .text(origin.requirement_identity)
                    .filter(|identity| !identity.is_empty())
                    .ok_or_else(|| {
                        unavailable("the selected native binding's exact requirement identity")
                    })?;
                if !receipt_matches_sorted_custody(
                    &receipts,
                    binding.receipt().identity_digest(),
                    requirement,
                ) {
                    return Err(unavailable("the complete selected native supply custody"));
                }
            }
        }
        drop(receipts);
        // Package review stops before constant folding or entry binding: source
        // declarations and target realizations share the original published Psi.
        realization
            .require_program(checked.original_program())
            .map_err(|reason| unavailable(&reason))?;
        let applications = reviewed.calling.as_ref().map_err(Clone::clone)?;
        if applications.len() != self.rows.len() {
            return Err(unavailable(
                "one validated calling application per native binding",
            ));
        }
        let mut declared: Vec<Option<PackagePolicyServiceMethod>> =
            self.declared.into_iter().map(Some).collect();
        let mut policies = self.unused;
        policies.reserve(self.rows.len());
        for ((source, row), application) in
            self.rows.into_iter().zip(&reviewed.rows).zip(applications)
        {
            let requirement = row
                .binding
                .receipt()
                .build_origin()
                .and_then(|origin| reviewed.identities.text(origin.requirement_identity));
            if requirement != Some(source.callable.as_str()) || source.abi != application.abi {
                return Err(unavailable(
                    "the native binding's exact calling requirement",
                ));
            }
            let Some(mut method) = declared[source.policy_index].take() else {
                return Err(unavailable("the native binding's exact declared method"));
            };
            let projected_calling = calling::project(
                application,
                &method,
                target,
                opaque_selections,
                &source.native_callbacks,
            )?;
            // Every supply participates in target settlement. Its trust row belongs to the
            // package occurrence whose Build supplied it, including runtime-unselected rows.
            if source.producer.package != Some(self.package) {
                continue;
            }
            method.calling.push(projected_calling);
            policies.push(PackagePolicyNativeBinding {
                application: review_evidence::record::PackagePolicyNativeApplication::Concrete(
                    source.application,
                ),
                method,
                binding: binding_policy(&row.binding, source.producer),
            });
        }
        if policies.len() > 1 {
            policies.sort_by(|left, right| left.key().cmp(&right.key()));
        }
        Ok(policies)
    }
}

fn verify_reviewed_receipt_boundaries_unique(
    receipts: &mut [(semantic_vocabulary::BoundaryMachineId, [u8; 32], &str)],
) -> Result<(), Vec<Diagnostic>> {
    if receipts.len() > 1 {
        receipts.sort_unstable();
        if receipts.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(unavailable("the complete selected native supply custody"));
        }
    }
    Ok(())
}

fn sort_receipts_for_lookup(
    receipts: &mut [(semantic_vocabulary::BoundaryMachineId, [u8; 32], &str)],
) {
    if receipts.len() > 1 {
        receipts.sort_unstable_by(|left, right| (left.1, left.2).cmp(&(right.1, right.2)));
    }
}

fn receipt_matches_sorted_custody(
    receipts: &[(semantic_vocabulary::BoundaryMachineId, [u8; 32], &str)],
    receipt_digest: [u8; 32],
    requirement: &str,
) -> bool {
    lookup_sorted_by(receipts, |(_, receipt, callable)| {
        (*receipt, *callable).cmp(&(receipt_digest, requirement))
    })
    .is_ok()
}

fn binding_policy(
    binding: &EvaluatedNativeBinding,
    producer: PackagePolicyEvaluatedBindingProducer,
) -> PackagePolicyProviderBinding {
    match binding {
        EvaluatedNativeBinding::FunctionField(field) => {
            PackagePolicyProviderBinding::FunctionField {
                target: field.target().identity().as_str().to_owned(),
                selector: Box::new(field.selector().clone()),
                producer,
            }
        }
        EvaluatedNativeBinding::Import(import) => import_policy(import, producer),
        EvaluatedNativeBinding::Syscall(syscall) => PackagePolicyProviderBinding::Syscall {
            number: syscall.number(),
            evaluated: Some(PackagePolicyProviderEvaluatedSyscall {
                target: syscall.target().identity().as_str().to_owned(),
                producer,
            }),
        },
    }
}

fn import_policy(
    import: &build_providers::plans::EvaluatedForeignImport,
    producer: PackagePolicyEvaluatedBindingProducer,
) -> PackagePolicyProviderBinding {
    let locator = import.locator();
    PackagePolicyProviderBinding::Import {
        target: locator.target().identity().as_str().to_owned(),
        locator: match locator.locator() {
            ForeignLocatorCandidate::PeByName { library, export } => {
                PackageReviewForeignLocator::PeByName {
                    library: library.clone(),
                    export: export.clone(),
                }
            }
            ForeignLocatorCandidate::PeByOrdinal { library, ordinal } => {
                PackageReviewForeignLocator::PeByOrdinal {
                    library: library.clone(),
                    ordinal: *ordinal,
                }
            }
            ForeignLocatorCandidate::ElfVersioned {
                object,
                symbol,
                version,
            } => PackageReviewForeignLocator::ElfVersioned {
                object: object.clone(),
                symbol: symbol.clone(),
                version: version.clone(),
            },
            ForeignLocatorCandidate::MachODylibSymbol {
                install_name,
                symbol,
            } => PackageReviewForeignLocator::MachODylibSymbol {
                install_name: install_name.clone(),
                symbol: symbol.clone(),
            },
            ForeignLocatorCandidate::WasmImport { module, name } => {
                PackageReviewForeignLocator::WasmImport {
                    module: module.clone(),
                    name: name.clone(),
                }
            }
        },
        producer,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn producer_must_belong_to_its_supplier_in_the_product_closure() {
        let root = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let dependency = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let outsider = PackageKeyIdentity::from_digest([3; 32]).unwrap();
        let product = PackageDependencyClosure::from_canonical_parts(
            root,
            package_compilation::BuildDeclarationKind::Application,
            vec![root, dependency],
            vec![package_compilation::PackageDependencyBinding::new(
                root, "dep", dependency,
            )],
        )
        .unwrap();
        let producer = |package| NativeBindingProducer {
            package,
            declaration_path: "build.omg::build".to_owned(),
            callable_identity: "build".to_owned(),
        };
        for supplier in [root, dependency] {
            let reviewed = binding_producer(&product, supplier, &producer(supplier)).unwrap();
            assert_eq!(reviewed.package, Some(supplier));
            assert_eq!(
                reviewed.declaration.owner,
                PackageReviewNominalOwner::Package(supplier)
            );
        }
        assert!(binding_producer(&product, dependency, &producer(root)).is_err());
        assert!(binding_producer(&product, root, &producer(dependency)).is_err());
        assert!(binding_producer(&product, outsider, &producer(outsider)).is_err());
    }

    #[test]
    fn sorted_receipt_custody_rejects_duplicate_boundaries_and_matches_by_digest_and_callable() {
        let first_boundary = semantic_vocabulary::BoundaryMachineId::new(1).expect("non-zero");
        let second_boundary = semantic_vocabulary::BoundaryMachineId::new(2).expect("non-zero");
        let mut duplicate_receipts = vec![
            (first_boundary, [1; 32], "Service::first"),
            (first_boundary, [2; 32], "Service::second"),
        ];
        assert!(verify_reviewed_receipt_boundaries_unique(&mut duplicate_receipts).is_err());

        let mut valid_receipts = vec![
            (second_boundary, [9; 32], "Service::second"),
            (first_boundary, [3; 32], "Service::first"),
        ];
        verify_reviewed_receipt_boundaries_unique(&mut valid_receipts).unwrap();
        sort_receipts_for_lookup(&mut valid_receipts);
        assert!(receipt_matches_sorted_custody(
            &valid_receipts,
            [3; 32],
            "Service::first"
        ));
        assert!(receipt_matches_sorted_custody(
            &valid_receipts,
            [9; 32],
            "Service::second"
        ));
        assert!(!receipt_matches_sorted_custody(
            &valid_receipts,
            [3; 32],
            "Service::second"
        ));
        assert!(!receipt_matches_sorted_custody(
            &valid_receipts,
            [7; 32],
            "Service::first"
        ));
    }

    #[test]
    fn sorted_key_range_and_unique_entry_match_absent_unique_and_duplicate_runs() {
        let rows = [
            ("alpha", 10usize),
            ("beta", 20),
            ("beta", 21),
            ("beta", 22),
            ("delta", 30),
        ];
        assert!(sorted_key_range(&rows, &"aardvark", |row| &row.0).is_empty());
        assert_eq!(sorted_key_range(&rows, &"alpha", |row| &row.0), 0..1);
        assert_eq!(sorted_key_range(&rows, &"beta", |row| &row.0), 1..4);
        assert!(sorted_key_range(&rows, &"charlie", |row| &row.0).is_empty());
        assert_eq!(sorted_key_range(&rows, &"delta", |row| &row.0), 4..5);
        assert!(sorted_key_range(&rows, &"omega", |row| &row.0).is_empty());

        assert_eq!(
            unique_sorted_entry_by_key(&rows, "alpha", |row| row.0),
            Some(&("alpha", 10))
        );
        assert_eq!(unique_sorted_entry_by_key(&rows, "beta", |row| row.0), None);
        assert_eq!(
            unique_sorted_entry_by_key(&rows, "delta", |row| row.0),
            Some(&("delta", 30))
        );
        assert_eq!(
            unique_sorted_entry_by_key(&rows, "missing", |row| row.0),
            None
        );
    }
}
