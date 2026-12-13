//! Issue per-declaration outcomes while Psi owns the authenticated source selections.

pub(crate) fn issue(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    owners: Option<&Result<psi_authorization::selection_questions::ProductSchemaCustody, String>>,
    provenance: psi_publication_records::TerminalMachineProvenance,
    calling_locations: Vec<(
        terminal_psi::TerminalIdentityIndex,
        psi_publication_records::CallingRelationshipLocation,
    )>,
) -> psi_publication_records::PublishedEntryMetadata {
    let module = artifact.semantic_module();
    let view = artifact.view().into();
    let contracts = &module.interfaces.program_entry_contracts;
    let mut entry_custody = Vec::with_capacity(contracts.len());
    let mut seen_declarations = if contracts.len() > 8 {
        Vec::with_capacity(contracts.len())
    } else {
        Vec::new()
    };
    for entry in contracts {
        let declaration = entry.schema_declaration;
        if contracts.len() > 8 {
            match seen_declarations.binary_search(&declaration) {
                Ok(_) => continue,
                Err(insert_pos) => seen_declarations.insert(insert_pos, declaration),
            }
        } else if entry_custody.iter().any(|(known, _)| *known == declaration) {
            continue;
        }
        let custody = match owners {
            None => Err("entry schema has no authenticated source selection custody".into()),
            Some(_) if module.identities.text(declaration).is_none() => {
                Err("entry schema lost its canonical declaration identity".into())
            }
            Some(Err(reason)) => Err(reason.clone()),
            Some(Ok(owners)) => owners.entry_requester(view, declaration),
        };
        entry_custody.push((declaration, custody));
    }

    let calling_custody = match owners {
        None => Err("provider policies lost their source selection custody".into()),
        Some(Err(reason)) => Err(reason.clone()),
        Some(Ok(owners)) => {
            if module.interfaces.calling_policy_requests.is_empty() {
                Ok(Vec::new())
            } else {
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
                    .map(|id| (id, owners.requester(view, id)))
                    .collect())
            }
        }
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
