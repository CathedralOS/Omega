//! A boundary requirement cannot turn a borrowed input into owned custody.
//!
//! Published results and ordinary conservation decide whether use outlives
//! return (`wiki/spec/build/foreign_storage.md`, "Outbound custody"):
//! consuming `Buffer` into `PendingWrite` transfers its content, while
//! `submit(@buffer) -> PendingWrite` cannot create owned retention. Only an
//! explicit `PendingWrite<'a>` may hold a checked loan for `'a`.

use super::TraitDefinition;
use crate::source_state::TypedTrees;
use crate::source_state::data::DataMember;
use crate::source_state::name::Identifier;
use crate::source_state::signature::{SignatureContractKind, StateSignature};
use crate::source_state::types::{TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode};
use symbols::SymbolHandle;

/// One formal as the custody rule reads it.
struct Input<'a> {
    name: &'a str,
    /// A reference, or a value whose type carries a lifetime argument: it
    /// holds a loan rather than owned content.
    borrowed: bool,
    lifetimes: &'a [Identifier],
    /// Content-bearing domains its type declares, at any field depth.
    domains: Vec<SymbolHandle>,
}

/// A content-bearing domain on part of the result.
struct Output {
    domain: SymbolHandle,
    carrier: TypeReferenceHandle,
    through_field: bool,
}

/// Bounds the walk through nested field types.
const FIELD_DEPTH: usize = 8;

impl TypedTrees {
    /// Reject a boundary requirement whose result declares content-bearing
    /// custody that no owned input carries and no result lifetime ties to the
    /// borrowed input it can only come from.
    pub fn check_boundary_retained_custody(
        &self,
        declaration: &TraitDefinition,
    ) -> Result<(), String> {
        if !declaration.is_boundary || self.domain_definitions().is_empty() {
            return Ok(());
        }
        for signature in self.trait_machine_signatures(declaration) {
            self.check_requirement_custody(declaration, signature)?;
        }
        Ok(())
    }

    fn check_requirement_custody(
        &self,
        declaration: &TraitDefinition,
        signature: &StateSignature,
    ) -> Result<(), String> {
        let parameters = self
            .tables
            .state_parameters
            .span_or_empty(signature.parameters);
        if parameters.is_empty() {
            return Ok(());
        }
        let mut source_found = None;
        let mut scratch_domains = Vec::new();
        for (index, parameter) in parameters.iter().enumerate() {
            let (borrowed, lifetimes) = self.input_borrow_info(parameter.type_reference);
            if !borrowed {
                continue;
            }
            scratch_domains.clear();
            self.content_domains(parameter.type_reference, 0, &mut scratch_domains);
            if !scratch_domains.is_empty() {
                source_found = Some((index, parameter.name.as_str(), lifetimes));
                break;
            }
        }
        let Some((source_index, source_name, source_lifetimes)) = source_found else {
            return Ok(());
        };
        let mut outputs = Vec::new();
        self.content_outputs(signature.return_type, false, 0, &mut outputs);
        for contract in self
            .tables
            .signature_contracts
            .span_or_empty(signature.contracts)
        {
            if !matches!(contract.kind, SignatureContractKind::Ensures) {
                continue;
            }
            for fact in self.proof_facts.span_or_empty(contract.facts) {
                let Some(membership) = fact.as_membership() else {
                    continue;
                };
                if self
                    .expression_table
                    .names_reserved_result(membership.value)
                    && self.is_content_domain(membership.domain_symbol)
                {
                    outputs.push(Output {
                        domain: membership.domain_symbol,
                        carrier: signature.return_type,
                        through_field: false,
                    });
                }
            }
        }
        if outputs.is_empty() {
            return Ok(());
        }
        let mut inputs = Vec::with_capacity(parameters.len());
        for (index, parameter) in parameters.iter().enumerate() {
            if index == source_index {
                inputs.push(Input {
                    name: source_name,
                    borrowed: true,
                    lifetimes: source_lifetimes,
                    domains: Vec::new(),
                });
            } else {
                inputs.push(self.custody_input(parameter.name.as_str(), parameter.type_reference));
            }
        }
        let source = &inputs[source_index];
        for output in outputs {
            if inputs
                .iter()
                .any(|input| !input.borrowed && input.domains.contains(&output.domain))
            {
                continue;
            }
            if self.is_reference(output.carrier) {
                continue;
            }
            let carried = self.type_lifetimes(output.carrier);
            if !carried.is_empty()
                && inputs.iter().any(|input| {
                    input.borrowed
                        && input
                            .lifetimes
                            .iter()
                            .any(|lifetime| carried.contains(lifetime))
                })
            {
                continue;
            }
            return Err(format!(
                "callable `{}::{}` returns content-bearing custody `{}` sourced only from \
                 borrowed parameter `{}`{}: an owned result cannot retain a borrowed input's \
                 content; consume an owned input that carries it, or return a result whose \
                 lifetime names the borrow",
                declaration.name.as_str(),
                signature.name.as_str(),
                self.domain_label(output.domain),
                source.name,
                if output.through_field {
                    " through a structural field"
                } else {
                    ""
                },
            ));
        }
        Ok(())
    }

    fn input_borrow_info(&self, reference: TypeReferenceHandle) -> (bool, &[Identifier]) {
        match self.unconstrained(reference) {
            Some(TypeReferenceNode::Reference { lifetime, .. }) => (
                true,
                lifetime.as_ref().map_or(&[][..], std::slice::from_ref),
            ),
            _ => {
                let lifetimes = self.type_lifetimes(reference);
                (!lifetimes.is_empty(), lifetimes)
            }
        }
    }

    fn custody_input<'a>(&'a self, name: &'a str, reference: TypeReferenceHandle) -> Input<'a> {
        let (borrowed, lifetimes) = self.input_borrow_info(reference);
        let mut domains = Vec::new();
        if !borrowed {
            self.content_domains(reference, 0, &mut domains);
        }
        Input {
            name,
            borrowed,
            lifetimes,
            domains,
        }
    }

    /// The written type with its domain constraints removed.
    fn unconstrained(&self, mut reference: TypeReferenceHandle) -> Option<&TypeReferenceNode> {
        loop {
            if !reference.is_valid() {
                return None;
            }
            match self.type_reference_table.type_reference(reference) {
                TypeReferenceNode::Constrained { base_type, .. } => reference = *base_type,
                node => return Some(node),
            }
        }
    }

    fn is_reference(&self, reference: TypeReferenceHandle) -> bool {
        matches!(
            self.unconstrained(reference),
            Some(TypeReferenceNode::Reference { .. })
        )
    }

    /// Lifetime arguments written on the carrier itself.
    fn type_lifetimes(&self, reference: TypeReferenceHandle) -> &[Identifier] {
        match self.unconstrained(reference) {
            Some(TypeReferenceNode::Generic {
                lifetime_arguments, ..
            }) => lifetime_arguments.as_slice(),
            Some(TypeReferenceNode::Reference {
                lifetime: Some(lifetime),
                ..
            }) => std::slice::from_ref(lifetime),
            _ => &[],
        }
    }

    fn is_content_domain(&self, domain: SymbolHandle) -> bool {
        self.domain_definition(domain)
            .is_some_and(|definition| !definition.content_projections.is_empty())
    }

    fn domain_label(&self, domain: SymbolHandle) -> &str {
        self.domain_definition(domain)
            .map_or("the domain", |definition| definition.name.as_str())
    }

    /// Content-bearing domains declared on this type and its fields.
    fn content_domains(
        &self,
        reference: TypeReferenceHandle,
        depth: usize,
        domains: &mut Vec<SymbolHandle>,
    ) {
        if !reference.is_valid() || depth > FIELD_DEPTH {
            return;
        }
        let mut carrier = reference;
        loop {
            match self.type_reference_table.type_reference(carrier) {
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    for constraint in self.type_reference_table.constraints(*constraints) {
                        if let TypeConstraintNode::Domain(domain) = constraint
                            && self.is_content_domain(domain.symbol)
                            && !domains.contains(&domain.symbol)
                        {
                            domains.push(domain.symbol);
                        }
                    }
                    carrier = *base_type;
                }
                TypeReferenceNode::Reference { referee, .. } => carrier = *referee,
                _ => break,
            }
        }
        let symbol = self.type_reference_table.type_symbol(carrier);
        let Some(data) = symbol
            .is_valid()
            .then(|| self.data_definition_by_symbol(symbol))
            .flatten()
        else {
            return;
        };
        for member in self.data_members(data) {
            if let DataMember::Field(field) = member {
                self.content_domains(field.type_reference, depth + 1, domains);
            }
        }
    }

    /// Each content-bearing domain the written type declares, with the
    /// carrier that holds it, descending into record fields.
    fn content_outputs(
        &self,
        reference: TypeReferenceHandle,
        through_field: bool,
        depth: usize,
        outputs: &mut Vec<Output>,
    ) {
        if !reference.is_valid() || depth > FIELD_DEPTH {
            return;
        }
        let mut carrier = reference;
        loop {
            match self.type_reference_table.type_reference(carrier) {
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    for constraint in self.type_reference_table.constraints(*constraints) {
                        if let TypeConstraintNode::Domain(domain) = constraint
                            && self.is_content_domain(domain.symbol)
                        {
                            outputs.push(Output {
                                domain: domain.symbol,
                                carrier: reference,
                                through_field,
                            });
                        }
                    }
                    carrier = *base_type;
                }
                TypeReferenceNode::Reference { referee, .. } => carrier = *referee,
                _ => break,
            }
        }
        let symbol = self.type_reference_table.type_symbol(carrier);
        let Some(data) = symbol
            .is_valid()
            .then(|| self.data_definition_by_symbol(symbol))
            .flatten()
        else {
            return;
        };
        for member in self.data_members(data) {
            if let DataMember::Field(field) = member {
                self.content_outputs(field.type_reference, true, depth + 1, outputs);
            }
        }
    }
}
