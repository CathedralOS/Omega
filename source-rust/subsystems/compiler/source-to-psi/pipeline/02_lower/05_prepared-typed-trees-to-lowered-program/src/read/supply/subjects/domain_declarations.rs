//! A transparent domain alias checks its constituent declarations, including
//! dependencies that the package check would otherwise reach only at a use.
#![deny(clippy::wildcard_enum_match_arm)]

use crate::read::refuse_at;

use super::{Program, judged_where_used};
use crate::source_state::domain::{
    DomainAliasConstituent, DomainDefinition, domain_accepts_underlying_carrier,
    index_argument_is_closed,
};
use crate::source_state::type_identity::ExactOwnerTypeIdentityRequest;
use crate::{Unserved, reject};
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

#[derive(Clone, Copy)]
pub(super) enum DomainForm {
    Unread,
    // A failed traversal may leave ancestors open. Only an ancestor of the
    // current root is a cycle when another subject declaration is read.
    Visiting(SymbolHandle),
    Checked,
}

impl<'source> Program<'source> {
    pub(super) fn subject_domain(
        &mut self,
        id: MachineId,
        domain: &DomainDefinition,
        schemas: &[prepared_source::DomainSchema],
        forms: &mut [DomainForm],
    ) -> Checked<()> {
        let typed = self.typed;
        let root_index = typed
            .domain_position_by_symbol(domain.symbol)
            .ok_or_else(|| {
                crate::publication::identity(id, "domain declaration without its typed row")
            })?;
        if matches!(forms[root_index], DomainForm::Checked) {
            return Ok(());
        }
        if domain.alias.is_none() {
            self.served(id, domain.symbol)?;
            return self.check_non_alias_domain(id, domain, root_index, schemas, forms);
        }
        // A stack keeps long chains of nested aliases off the host call stack.
        enum Visit<'a> {
            Read(&'a DomainDefinition),
            Finish(usize, SymbolHandle),
        }
        let unsupported = |reason| refuse_at(id, Unserved::Declaration(reason));
        let mut pending = vec![Visit::Read(domain)];
        let root = domain.symbol;
        while let Some(visit) = pending.pop() {
            let domain = match visit {
                Visit::Finish(index, symbol) => {
                    forms[index] = DomainForm::Checked;
                    self.admitted_declarations.include(symbol);
                    continue;
                }
                Visit::Read(domain) => domain,
            };
            let index = typed
                .domain_position_by_symbol(domain.symbol)
                .ok_or_else(|| {
                    crate::publication::identity(id, "domain declaration without its typed row")
                })?;
            if matches!(forms[index], DomainForm::Checked) {
                continue;
            }
            self.served(id, domain.symbol)?;
            if let Some(alias) = &domain.alias {
                let at = self.declared_at(domain.symbol);
                if matches!(forms[index], DomainForm::Visiting(owner) if owner == root) {
                    return Err(reject(
                        id,
                        at,
                        format!("domain alias cycle through `{}`", domain.name),
                    ));
                }
                if alias.constituents.is_empty() {
                    return Err(reject(
                        id,
                        at,
                        format!(
                            "domain alias `{}` must name at least one constituent",
                            domain.name
                        ),
                    ));
                }
                if domain.cleanup_selection.is_some() {
                    return Err(reject(
                        id,
                        at,
                        format!(
                            "domain alias `{}` cannot declare its own cleanup machine",
                            domain.name
                        ),
                    ));
                }
                if !domain.operators.is_empty()
                    || domain.predicate_presence.is_present()
                    || !domain.facts.is_empty()
                    || domain.classification.is_some()
                    || !domain.semantic_roles.is_empty()
                    || domain.access_policy.is_some()
                    || !domain.content_projections.is_empty()
                {
                    return Err(crate::publication::identity(
                        id,
                        "domain alias carries non-alias semantic obligations",
                    ));
                }
                if !domain.type_parameters.is_empty() || !domain.index_arguments.is_empty() {
                    return Err(unsupported("generic or indexed domain alias"));
                }
                self.value_type(id, domain.target_type)?;
                forms[index] = DomainForm::Visiting(root);
                pending.push(Visit::Finish(index, domain.symbol));
                for constituent in alias.constituents.iter().rev() {
                    let member = self.domain_alias_constituent(id, domain, constituent)?;
                    pending.push(Visit::Read(member));
                }
            } else {
                self.check_non_alias_domain(id, domain, index, schemas, forms)?;
            }
        }
        Ok(())
    }

    fn check_non_alias_domain(
        &mut self,
        id: MachineId,
        domain: &DomainDefinition,
        index: usize,
        schemas: &[prepared_source::DomainSchema],
        forms: &mut [DomainForm],
    ) -> Checked<()> {
        let typed = self.typed;
        if !judged_where_used(typed, domain) {
            return Err(refuse_at(
                id,
                Unserved::Declaration(
                    "domain with a cleanup machine, operators or unsupported parameters",
                ),
            ));
        }
        let schema = if domain.type_parameters.is_empty() {
            None
        } else {
            schemas
                .binary_search_by_key(&index, |row| {
                    typed
                        .domain_position_by_symbol(row.declaration)
                        .unwrap_or(usize::MAX)
                })
                .ok()
                .map(|position| &schemas[position])
        };
        self.declared_domain_schema(id, domain, schema)?;
        self.admitted_declarations.include(domain.symbol);
        forms[index] = DomainForm::Checked;
        Ok(())
    }

    fn domain_alias_constituent(
        &mut self,
        id: MachineId,
        domain: &DomainDefinition,
        constituent: &DomainAliasConstituent,
    ) -> Checked<&'source DomainDefinition> {
        let typed = self.typed;
        let at = self.declared_at(domain.symbol);
        let unsupported = |reason| refuse_at(id, Unserved::Declaration(reason));
        let Some(member) = typed.domain_definition(constituent.domain_symbol) else {
            let path = typed
                .domain_path_members(constituent.domain)
                .iter()
                .map(|part| part.as_str())
                .collect::<Vec<_>>()
                .join("::");
            let mut refusal = crate::publication::identity(
                id,
                "domain alias constituent without a resolved declaration",
            );
            refusal
                .detail
                .push_str(&format!(": `{path}` in `{}`", domain.name));
            refusal.source_span = at.span();
            return Err(refusal);
        };
        if domain.is_public && !member.is_public {
            return Err(reject(
                id,
                at,
                format!(
                    "public domain alias `{}` names private domain `{}`",
                    domain.name, member.name
                ),
            ));
        }
        if !member.type_parameters.is_empty() || !member.index_arguments.is_empty() {
            let Some([applied_carrier]) =
                typed.domain_arguments_for_instance(member.symbol, constituent.semantic_domain)
            else {
                return Err(unsupported(
                    "domain alias constituent requiring a type or index application",
                ));
            };
            let alias_carrier = typed
                .type_reference_table
                .unconstrained_type_reference(domain.target_type);
            if !crate::source_state::domain::has_generic_carrier(typed, member)
                || !crate::source_state::domain::index_parameters(typed, member).is_empty()
                || typed.package_qualified_type_identity(*applied_carrier)
                    != typed.package_qualified_type_identity(alias_carrier)
            {
                return Err(unsupported(
                    "domain alias constituent without its declared carrier application",
                ));
            }
            let instance = crate::body::DomainInstance {
                declaration: member.symbol,
                identity: constituent.semantic_domain,
            };
            let theory = self.domain_theory(id, instance)?;
            let carrier = self.declaration_subject(id, theory)?;
            self.declared_domain(id, instance, carrier, at)?;
            self.declared_predicates(id, theory)?;
        }
        if !domain_accepts_underlying_carrier(typed, member, domain.target_type, &[]) {
            let known = [domain.target_type, member.target_type]
                .into_iter()
                .all(|reference| {
                    index_argument_is_closed(typed, reference)
                        && typed
                            .exact_owner_type_identity(ExactOwnerTypeIdentityRequest {
                                type_reference: reference,
                                substitutions: &[],
                                lifetime_scope: None,
                                binders: &[],
                                exact_toolchain_sources: &[],
                            })
                            .is_some()
                });
            if !known {
                return Err(unsupported(
                    "domain alias with an unresolved constituent carrier",
                ));
            }
            return Err(reject(
                id,
                at,
                format!(
                    "domain alias `{}` and constituent `{}` have incompatible carriers",
                    domain.name, member.name
                ),
            ));
        }
        Ok(member)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::domain::{CleanupSelection, DomainAliasDefinition};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};

    #[test]
    fn subject_domain_classifies_alias_cleanup_violation_and_obligation_handoff() {
        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (SymbolKind::Domain, SymbolNameRef::Static("Base")),
                (SymbolKind::Domain, SymbolNameRef::Static("CleanupAlias")),
                (SymbolKind::Domain, SymbolNameRef::Static("PredicateAlias")),
                (SymbolKind::Domain, SymbolNameRef::Static("GenericAlias")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
            ],
        );
        let base_sym = children.handle_at(0);
        let cleanup_sym = children.handle_at(1);
        let predicate_sym = children.handle_at(2);
        let generic_sym = children.handle_at(3);
        let param_sym = children.handle_at(4);

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let alias_constituents = DomainAliasDefinition {
            constituents: vec![DomainAliasConstituent {
                domain: Default::default(),
                domain_symbol: base_sym,
                semantic_domain: Default::default(),
            }],
        };
        let generic_params = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: param_sym,
            name: "T".into(),
            kind: TypeParameterKind::Type,
            bounds: Default::default(),
        }]);
        typed.push_domain_definition(DomainDefinition {
            symbol: base_sym,
            name: "Base".into(),
            ..Default::default()
        });
        typed.push_domain_definition(DomainDefinition {
            symbol: cleanup_sym,
            name: "CleanupAlias".into(),
            alias: Some(alias_constituents.clone()),
            cleanup_selection: Some(CleanupSelection::default()),
            ..Default::default()
        });
        typed.push_domain_definition(DomainDefinition {
            symbol: predicate_sym,
            name: "PredicateAlias".into(),
            alias: Some(alias_constituents.clone()),
            predicate_presence: language_core::DomainPredicatePresence::Present,
            ..Default::default()
        });
        typed.push_domain_definition(DomainDefinition {
            symbol: generic_sym,
            name: "GenericAlias".into(),
            alias: Some(alias_constituents),
            type_parameters: generic_params,
            ..Default::default()
        });

        let id = MachineId::new(1).expect("1 is nonzero");
        let mut program = Program::new(&typed, false);
        let mut forms = vec![DomainForm::Unread; typed.domain_definitions().len()];

        assert_eq!(
            program
                .subject_domain(id, typed.domain_definitions().at(1), &[], &mut forms)
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .subject_domain(id, typed.domain_definitions().at(2), &[], &mut forms)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .subject_domain(id, typed.domain_definitions().at(3), &[], &mut forms)
                .unwrap_err()
                .reason,
            Unsupported
        );
    }
}
