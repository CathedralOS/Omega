// Support module for `content_transformations`: instantiates a callable
// boundary's authored `ContentConservation` guarantees at each normal
// `BoundaryCall` site and verifies caller-side `content_partition_compositions`
// against the live claim frontier.

use semantic_vocabulary::{
    BoundaryCompletion, ContentConservation, ContentPlaceVersion, ContentStructuralPlace,
    ContentTerm,
};
use terminal_psi::{
    BoundaryContentGuarantee, BoundaryDeclarationRole, BoundaryMachineDeclaration,
    CompletionReceipt, ContentConservationGuarantee, ContentPartitionComposition,
    ContentPlaceSubstitution, Operation, OperationKind, StructuralAccess, StructuralArgument,
    StructuralOperationResult, TerminalMachine, TerminalModule,
};

use super::{ancestry, content_path, structural_path};
use crate::exactly_one::exactly_one;

pub fn has_declared_conservation(module: &TerminalModule) -> bool {
    module.interfaces.boundary_machines.iter().any(|boundary| {
        boundary
            .content_guarantees
            .iter()
            .any(|guarantee| matches!(guarantee, BoundaryContentGuarantee::Conservation(_)))
    })
}

/// Reconstruct the rows only from the actual operation and its declared callee.
pub fn compositions(
    module: &TerminalModule,
    caller: &TerminalMachine,
    operation: &Operation,
) -> Result<Vec<ContentPartitionComposition>, &'static str> {
    compositions_with(module, None, caller, operation)
}

pub(super) fn compositions_with(
    module: &TerminalModule,
    analyses: Option<&crate::ModuleAnalyses<'_>>,
    caller: &TerminalMachine,
    operation: &Operation,
) -> Result<Vec<ContentPartitionComposition>, &'static str> {
    let OperationKind::BoundaryCall {
        boundary,
        structural_arguments,
        completion_receipts,
        ..
    } = &operation.kind
    else {
        return Ok(Vec::new());
    };
    let declaration = module
        .boundary_machine(*boundary)
        .ok_or("content call has no declared requirement")?;
    let types = crate::descriptor_lifetimes::locations::IndexedOrSlice::new(
        analyses.map(crate::ModuleAnalyses::types),
        &module.types.structural_types,
    );
    let mut rows = Vec::new();
    for guarantee in &declaration.content_guarantees {
        let BoundaryContentGuarantee::Conservation(guarantee) = guarantee else {
            continue;
        };
        if declaration.role != BoundaryDeclarationRole::Callable
            || declaration.completion != BoundaryCompletion::NormalReturn
        {
            return Err("content composition needs a callable normal completion");
        }
        let result = operation
            .result
            .as_structural()
            .ok_or("content composition needs an owned structural result")?;
        let call = Call {
            module,
            analyses,
            types,
            caller,
            declaration,
            result,
            arguments: structural_arguments,
            receipts: completion_receipts,
        };
        rows.push(call.instantiate(operation, guarantee)?);
    }
    if rows.len() > 1 {
        if !rows.is_sorted() {
            rows.sort_unstable();
        }
        if rows.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("boundary call repeats a conservation guarantee");
        }
    }
    Ok(rows)
}

/// The caller's rows name normal producer operations. Rebuilding them checks
/// substitutions, consumed claims and the actual returned claim binding together.
fn for_machine(
    module: &TerminalModule,
    analyses: Option<&crate::ModuleAnalyses<'_>>,
    machine: &TerminalMachine,
) -> Result<Vec<ContentPartitionComposition>, &'static str> {
    let mut rows = Vec::new();
    for operation in machine.operations() {
        rows.extend(compositions_with(module, analyses, machine, operation)?);
    }
    if rows.len() > 1 && !rows.is_sorted() {
        rows.sort_unstable();
    }
    Ok(rows)
}

/// Check the caller's substitutions and authenticate its completion receipts.
pub(super) fn verify_compositions_in(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
) -> Result<(), &'static str> {
    let module = analyses.module();
    let expected = for_machine(module, Some(analyses), machine)?;
    let mut actual = Vec::new();
    for row in &machine.content_partition_compositions {
        let producer = machine
            .operation(row.producer_operation)
            .ok_or("content composition has no producer operation")?;
        if matches!(producer.kind, OperationKind::BoundaryCall { .. }) {
            actual.push(row);
        } else if producer.kind.direct_callee().is_none() {
            return Err("content composition producer is not a normal declared call");
        }
    }
    if actual.into_iter().ne(&expected) {
        return Err("boundary content compositions differ from the exact normal call occurrences");
    }
    if !expected.is_empty() {
        // The equation cannot authenticate the completion receipt it consumes.
        analyses
            .affine(machine.id)
            .and_then(|walks| walks.verify_claims())
            .map_err(
                |_| "boundary content completion receipt disagrees with the live claim frontier",
            )?;
    }
    Ok(())
}

struct Call<'a, 'm> {
    module: &'a TerminalModule,
    analyses: Option<&'a crate::ModuleAnalyses<'m>>, // Optional shared module analyses for reusing type/affine tables.
    types: crate::descriptor_lifetimes::locations::IndexedOrSlice<'a>, // Type lookup over either indexed analyses or raw `structural_types`.
    caller: &'a TerminalMachine,
    declaration: &'a BoundaryMachineDeclaration,
    result: &'a StructuralOperationResult,
    arguments: &'a [StructuralArgument],
    receipts: &'a [CompletionReceipt], // Consumed-claim receipts attached to this `BoundaryCall`.
}

impl Call<'_, '_> {
    fn input(
        &self,
        source: &ContentStructuralPlace,
        projection: semantic_vocabulary::ContentProjectionIdentity,
        origins: &mut ancestry::OriginTraversal,
    ) -> Result<(semantic_vocabulary::ClaimId, ContentStructuralPlace), &'static str> {
        let (ordinal, formal) = self
            .declaration
            .structural_parameters
            .iter()
            .enumerate()
            .find(|(_, formal)| formal.place == source.root)
            .ok_or("content input is not a declared structural formal")?;
        let argument = self
            .arguments
            .get(ordinal)
            .ok_or("content input has no structural argument")?;
        if formal.access != StructuralAccess::Owned || argument.access != StructuralAccess::Owned {
            return Err("content conservation input has no owned claim transfer");
        }
        let path = structural_path(
            self.types,
            &self.module.identities,
            formal.structural_type,
            &source.segments,
        )
        .ok_or("content input path is not a static declared projection")?;
        let receipt = exactly_one(self.receipts.iter(), |receipt| {
            receipt.argument_index as usize == ordinal && receipt.path == path
        })
        .ok_or("content call has no unique completion receipt for its exact input path")?;
        ancestry::local_roots(self.module, self.caller, receipt.claim, projection, origins)?;
        let actual_type = self
            .caller
            .structural_place_type(argument.place)
            .ok_or("content input actual has no structural carrier")?;
        let actual = crate::runtime_structural_path_tip(self.types, actual_type, &argument.path)
            .ok_or("content call actual does not select a structural carrier")?;
        if actual.id != formal.structural_type {
            return Err("content call actual does not match its formal carrier");
        }
        if self
            .caller
            .structural_place(argument.place)
            .is_some_and(|place| {
                matches!(
                    place.kind,
                    semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal { .. }
                        | semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. }
                )
            })
        {
            return Err("content call needs a stable argument revision");
        }
        let mut actual_path = Vec::with_capacity(argument.path.len() + path.len());
        actual_path.extend_from_slice(&argument.path);
        actual_path.extend(path);
        if actual_path
            .iter()
            .any(|step| matches!(step, terminal_psi::StructuralPathSegment::Case(_)))
        {
            return Err("content call requires the active case of its projected input claim");
        }
        let segments = content_path(
            self.types,
            &self.module.identities,
            actual_type,
            &actual_path,
        )
        .ok_or("content input actual path is not reachable on its carrier")?;
        Ok((
            receipt.claim,
            ContentStructuralPlace {
                root: argument.place,
                version: ContentPlaceVersion::Current,
                segments,
            },
        ))
    }

    fn output(
        &self,
        source: &ContentStructuralPlace,
        carrier: semantic_vocabulary::StructuralTypeId,
    ) -> Result<ContentStructuralPlace, &'static str> {
        let path = structural_path(
            self.types,
            &self.module.identities,
            carrier,
            &source.segments,
        )
        .ok_or("content output path is not a static declared projection")?;
        // A result's static claim catalogue includes all case alternatives.
        // A normal completion alone does not select one of those alternatives.
        if path
            .iter()
            .any(|step| matches!(step, terminal_psi::StructuralPathSegment::Case(_)))
        {
            return Err("content call requires the active case of its projected output claim");
        }
        exactly_one(self.result.claims.iter(), |binding| {
            binding.path.as_ref() == path.as_slice()
        })
        .ok_or("content call has no unique returned claim at its exact result path")?;
        Ok(ContentStructuralPlace {
            root: self.result.place,
            version: ContentPlaceVersion::Current,
            segments: source.segments.clone(),
        })
    }

    fn instantiate(
        &self,
        operation: &Operation,
        guarantee: &ContentConservationGuarantee,
    ) -> Result<ContentPartitionComposition, &'static str> {
        let (declared_result, carrier) = self
            .declaration
            .structural_contract_result()
            .ok_or("content call has no declared result coordinate")?;
        if self.result.structural_type != carrier
            || *guarantee
                != ContentConservationGuarantee::from_declaration(
                    &guarantee.conservation,
                    &self.declaration.structural_parameters,
                    Some(declared_result),
                )?
        {
            return Err("content call changed the declared conservation report or result carrier");
        }
        let law = &guarantee.conservation;
        let mut inputs = Vec::new();
        let mut has_output = false;
        let mut substitutions: Vec<ContentPlaceSubstitution> = Vec::new();
        let mut origins = ancestry::OriginTraversal::new().with_analyses(self.analyses);
        law.try_for_each_projection(|projection, source| {
            let owner = self
                .module
                .types
                .structural_domains
                .iter()
                .filter_map(|domain| domain.content_projection.as_ref())
                .find(|owner| owner.identity == projection)
                .ok_or("content call projection has no domain owner")?;
            if &owner.algebra != law.algebra() {
                return Err("content call changed its projection algebra");
            }
            let target = match source.version {
                ContentPlaceVersion::Entry => {
                    let (claim, actual) = self.input(source, projection, &mut origins)?;
                    inputs.push(claim);
                    actual
                }
                ContentPlaceVersion::Current => {
                    has_output = true;
                    self.output(source, carrier)?
                }
            };
            substitutions.push(ContentPlaceSubstitution {
                source: source.clone(),
                target,
            });
            Ok(())
        })?;
        if inputs.len() > 1 {
            if !inputs.is_sorted() {
                inputs.sort_unstable();
            }
            inputs.dedup();
        }
        finalize_substitutions(&mut substitutions);
        if inputs.is_empty() || !has_output {
            return Err("content transfer needs both an entry claim and a normal result claim");
        }
        let derived = ContentConservation::new(
            law.algebra().clone(),
            substitute_term(law.left(), &substitutions)?,
            substitute_term(law.right(), &substitutions)?,
        );
        Ok(ContentPartitionComposition {
            producer_operation: operation.id,
            source_report_fingerprint: guarantee.report_fingerprint,
            source_structural_places: guarantee.structural_places.clone(),
            source: law.clone(),
            input_claims: inputs,
            substitutions,
            derived,
        })
    }
}

fn finalize_substitutions(substitutions: &mut Vec<ContentPlaceSubstitution>) {
    if substitutions.len() <= 1
        || substitutions
            .windows(2)
            .all(|pair| pair[0].source < pair[1].source)
    {
        return;
    }
    if !substitutions.is_sorted_by(|left, right| left.source <= right.source) {
        substitutions.sort_by(|left, right| left.source.cmp(&right.source));
    }
    let mut write_index = 0usize;
    for read_index in 0..substitutions.len() {
        if write_index > 0
            && substitutions[write_index - 1].source == substitutions[read_index].source
        {
            substitutions.swap(write_index - 1, read_index);
        } else {
            if write_index != read_index {
                substitutions.swap(write_index, read_index);
            }
            write_index += 1;
        }
    }
    substitutions.truncate(write_index);
}

fn substitute_term(
    term: &ContentTerm,
    substitutions: &[ContentPlaceSubstitution],
) -> Result<ContentTerm, &'static str> {
    let project = |term: &ContentTerm| {
        let ContentTerm::Projection {
            projection,
            subject,
        } = term
        else {
            return Err("content separation is not canonical");
        };
        let index = substitutions
            .binary_search_by(|entry| entry.source.cmp(subject))
            .map_err(|_| "content term lost its substitution")?;
        Ok(ContentTerm::Projection {
            projection: *projection,
            subject: substitutions[index].target.clone(),
        })
    };
    match term {
        ContentTerm::Projection { .. } => project(term),
        ContentTerm::Separate(parts) => {
            ContentTerm::separate(parts.iter().map(project).collect::<Result<Vec<_>, _>>()?)
                .map_err(|_| "content actuals collapse separated projections")
        }
    }
}
