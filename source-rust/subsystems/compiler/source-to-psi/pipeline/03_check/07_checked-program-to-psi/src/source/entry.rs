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
    let module = artifact.semantic_module();
    let view = artifact.view().into();
    let contracts = &module.interfaces.program_entry_contracts;
    let mut entry_custody = Vec::with_capacity(contracts.len());
    // Dedup schema declarations in-place via linear scan when there are <= 8
    // contracts, switching to a sorted `seen_declarations` Vec with binary
    // search above that to avoid quadratic scans on large modules.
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
                Err(insert_pos) => {
                    seen_declarations.push(declaration);
                    seen_declarations[insert_pos..].rotate_right(1);
                }
            }
        } else if entry_custody.iter().any(|(known, _)| *known == declaration) {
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
