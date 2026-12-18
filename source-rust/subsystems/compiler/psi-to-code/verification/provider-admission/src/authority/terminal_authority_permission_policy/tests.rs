// Unit tests for `TerminalAuthorityPermissionPolicy` construction,
// identity-table resolution, and fast-path vs. fallback custody checks.

use super::*;

#[test]
fn requirement_must_resolve_in_the_receivers_identity_table() {
    let mut names = terminal_psi::TerminalIdentityTable::default().into_builder();
    let requirement = names.intern("Clock::read");
    let permission = TerminalAuthorityPermissionPolicyRow::new(
        ServiceSchemaDigest::from_digest([1; 32]),
        requirement,
        TerminalAuthorityDisposition::from_classes(Vec::new()),
    );
    assert_eq!(
        terminal_authority_permission_policy_with_rows(
            vec![permission.clone()],
            terminal_psi::TerminalIdentityTable::default(),
        ),
        Err(TerminalAuthorityPermissionPolicyBuildError::InvalidRequirement),
    );
    let policy = terminal_authority_permission_policy_with_rows(vec![permission], names.build())
        .expect("the receiving table names this requirement");
    assert!(
        policy
            .permission_for(ServiceSchemaDigest::from_digest([1; 32]), "Clock::read")
            .is_ok()
    );
}

#[test]
fn retained_permissions_and_custody_fast_paths_match_fallback_semantics() {
    let mut names_builder = terminal_psi::TerminalIdentityTable::default().into_builder();
    let mut rows = Vec::with_capacity(48);
    for idx in 0u8..48u8 {
        let req = names_builder.intern(&format!("Service::op_{idx:02}"));
        let disp = if idx % 2 == 0 {
            TerminalAuthorityDisposition::from_classes(Vec::new())
        } else {
            TerminalAuthorityDisposition::from_classes(vec![
                semantic_vocabulary::TerminalAuthorityClass::ProcessOutput,
            ])
        };
        rows.push(TerminalAuthorityPermissionPolicyRow::new(
            ServiceSchemaDigest::from_digest([idx / 16 + 1; 32]),
            req,
            disp,
        ));
    }
    let names = names_builder.build();
    let policy = admit_package_terminal_authority_permissions(
        rows.clone(),
        names.clone(),
        "test permission policy",
    )
    .expect("strictly sorted unique rows should admit");
    assert_eq!(policy.rows().len(), 48);

    // Canonical lockstep fast path (exact order).
    assert!(
        validate_retained_package_terminal_authority_permissions(&rows, &names, &policy).is_ok()
    );

    // Reordered valid fallback path.
    let mut reversed = rows.clone();
    reversed.reverse();
    assert!(
        validate_retained_package_terminal_authority_permissions(&reversed, &names, &policy)
            .is_ok()
    );

    // Altered disposition fails closed even when length and coordinates match.
    let mut altered = rows.clone();
    altered[17] = TerminalAuthorityPermissionPolicyRow::new(
        rows[17].service_schema(),
        rows[17].requirement_identity(),
        TerminalAuthorityDisposition::from_classes(vec![
            semantic_vocabulary::TerminalAuthorityClass::MachineControl,
        ]),
    );
    assert!(
        validate_retained_package_terminal_authority_permissions(&altered, &names, &policy)
            .is_err()
    );

    // Unretained accepted row fails closed.
    assert!(
        validate_retained_package_terminal_authority_permissions(&rows[..47], &names, &policy)
            .is_err()
    );

    // Duplicate custody fails closed on both sorted-slice and iterator entrypoints.
    let mut dup_rows = rows.clone();
    dup_rows.push(rows[5].clone());
    assert!(
        validate_package_terminal_authority_permission_custody(dup_rows.iter(), &names).is_err()
    );
    assert!(admit_package_terminal_authority_permissions(dup_rows, names.clone(), "dup").is_err());

    // 0-item and 1-item iterator custody fast paths.
    assert!(validate_package_terminal_authority_permission_custody([].iter(), &names).is_ok());
    assert!(
        validate_package_terminal_authority_permission_custody(rows[..1].iter(), &names).is_ok()
    );

    // EmptyRequirement retains precedence over InvalidRequirement in single-pass validation.
    let invalid_first = vec![
        TerminalAuthorityPermissionPolicyRow::new(
            ServiceSchemaDigest::from_digest([1; 32]),
            rows[0].requirement_identity(),
            TerminalAuthorityDisposition::from_classes(Vec::new()),
        ),
        TerminalAuthorityPermissionPolicyRow::new(
            ServiceSchemaDigest::from_digest([2; 32]),
            terminal_psi::TerminalIdentityIndex::ABSENT,
            TerminalAuthorityDisposition::from_classes(Vec::new()),
        ),
    ];
    assert_eq!(
        terminal_authority_permission_policy_with_rows(
            invalid_first,
            terminal_psi::TerminalIdentityTable::default(),
        ),
        Err(TerminalAuthorityPermissionPolicyBuildError::EmptyRequirement),
    );
}
