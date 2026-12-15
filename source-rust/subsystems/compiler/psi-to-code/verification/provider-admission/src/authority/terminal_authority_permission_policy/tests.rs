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
