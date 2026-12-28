// Issues `PublishedEntryMetadata` with per-declaration entry and calling-policy custody outcomes for the `source` module.

pub(crate) fn issue(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    owners: Option<&Result<psi_authorization::selection_questions::ProductSchemaCustody, String>>,
    provenance: psi_publication_records::TerminalMachineProvenance,
    calling_locations: Vec<(
        terminal_psi::TerminalIdentityIndex,
        psi_publication_records::CallingRelationshipLocation,
    )>,
) -> psi_publication_records::PublishedEntryMetadata {
    let view: terminal_codec::TerminalExecutionView<'_> = artifact.view().into();
    let (entry_custody, calling_custody) = if let Some(facts) =
        view.closed_module().publication_facts()
    {
        let mut entry_custody = Vec::with_capacity(facts.entry_declarations.len());
        let mut seen =
            arena::DirectProbeTable::<u32, ()>::with_capacity(facts.entry_declarations.len());
        for (declaration, text) in facts.entry_declarations.iter() {
            if seen.insert(declaration.0, ()).is_some() {
                continue;
            }
            let custody = match owners {
                None => Err("entry schema has no authenticated source selection custody".into()),
                Some(_) if text.is_none() => {
                    Err("entry schema lost its canonical declaration identity".into())
                }
                Some(Err(reason)) => Err(reason.as_str().into()),
                Some(Ok(owners)) => owners
                    .entry_requester(view, *declaration)
                    .map_err(Box::from),
            };
            entry_custody.push((*declaration, custody));
        }
        let calling_custody = match owners {
            Some(Err(reason)) => Err(reason.as_str().into()),
            _ if facts.calling_policy_requests.is_empty() => Ok(Vec::new()),
            None => Err("provider policies lost their source selection custody".into()),
            Some(Ok(owners)) => {
                let mut calling: Vec<_> = facts
                    .calling_policy_requests
                    .iter()
                    .filter_map(|row| row.as_ref().map(|&(id, _)| id))
                    .collect();
                if calling.len() > 1 {
                    if !calling.is_sorted() {
                        calling.sort_unstable();
                    }
                    calling.dedup();
                }
                Ok(calling
                    .into_iter()
                    .map(|id| (id, owners.requester(view, id).map_err(Box::from)))
                    .collect())
            }
        };
        (entry_custody, calling_custody)
    } else {
        let module = artifact.semantic_module();
        let contracts = &module.interfaces.program_entry_contracts;
        let mut entry_custody = Vec::with_capacity(contracts.len());
        // Preserve the first contract for each declaration without shifting a
        // sorted prefix or allocating space for unrelated module identities.
        let mut seen = arena::DirectProbeTable::<u32, ()>::with_capacity(contracts.len());
        for entry in contracts {
            let declaration = entry.schema_declaration;
            if seen.insert(declaration.0, ()).is_some() {
                continue;
            }
            let custody = match owners {
                None => Err("entry schema has no authenticated source selection custody".into()),
                Some(_) if module.identities.text(declaration).is_none() => {
                    Err("entry schema lost its canonical declaration identity".into())
                }
                Some(Err(reason)) => Err(reason.as_str().into()),
                Some(Ok(owners)) => owners.entry_requester(view, declaration).map_err(Box::from),
            };
            entry_custody.push((declaration, custody));
        }

        let calling_custody = match owners {
            Some(Err(reason)) => Err(reason.as_str().into()),
            _ if module.interfaces.calling_policy_requests.is_empty() => Ok(Vec::new()),
            None => Err("provider policies lost their source selection custody".into()),
            Some(Ok(owners)) => {
                let mut calling: Vec<_> = module
                    .interfaces
                    .calling_policy_requests
                    .iter()
                    .filter_map(|request| request.declaration.as_ref().ok().copied())
                    .collect();
                if calling.len() > 1 {
                    if !calling.is_sorted() {
                        calling.sort_unstable();
                    }
                    calling.dedup();
                }
                Ok(calling
                    .into_iter()
                    .map(|id| (id, owners.requester(view, id).map_err(Box::from)))
                    .collect())
            }
        };
        (entry_custody, calling_custody)
    };
    psi_publication_records::PublishedEntryMetadata::new(
        provenance,
        // Source publication binds no application roots; native preparation
        // attaches and checks those against its own execution view.
        false,
        entry_custody,
        calling_custody,
        calling_locations,
    )
}
