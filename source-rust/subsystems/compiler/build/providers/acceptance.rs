//! Host acceptance of an exact service declaration and its allowed terminal operations.

// We record a receiving host's acceptance of one package-owned service
// declaration (`AcceptedSemanticBinding`), splitting roles into two shapes:
//   - Plan-bound roles (`ConsoleIo`, `ProcessExitExitProcessI32`) built via
//     `new()`, which commit to a `selected_provider_plan_digest`.
//   - Host-service roles (`FilesystemHostService`, `TimeHostService`) built via
//     `new_service()`, which bind no provider plan digest.
//
// `with_terminal_authority_permissions` validates every permission row against
// the binding's schema digest and role (for example, `ConsoleIo` may grant only
// `ProcessInput` and `ProcessOutput`, never `ProcessTermination`), sorts and
// deduplicates rows by requirement identity text, and re-interns those texts
// into `terminal_authority_permission_identities` so the binding is
// self-contained across `record_storage` serialization.

mod permissions;
pub use permissions::ServiceTerminalAuthorityPermission;
use semantic_vocabulary::{
    PackageKeyIdentity,
    provider_identity::{ProviderPlanDigest, ServiceSchemaDigest},
};

mod service_roles;
pub use service_roles::AcceptedSemanticBindingRole;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedSemanticBinding {
    role: AcceptedSemanticBindingRole,
    package: PackageKeyIdentity,
    declaration_path: Box<str>, // Non-empty, no control characters.
    normalized_schema_digest: ServiceSchemaDigest,
    selected_provider_plan_digest: Option<ProviderPlanDigest>, // `Some` iff role is `ConsoleIo` or `ProcessExitExitProcessI32`.
    terminal_authority_permissions: Vec<ServiceTerminalAuthorityPermission>, // Strictly sorted by requirement identity text; no duplicates.
    terminal_authority_permission_identities: terminal_psi::TerminalIdentityTable, // Identity table the permission rows' `requirement_identity` indices resolve against.
}

impl AcceptedSemanticBinding {
    pub fn new(
        role: AcceptedSemanticBindingRole,
        package: PackageKeyIdentity,
        declaration_path: impl Into<Box<str>>,
        normalized_schema_digest: ServiceSchemaDigest,
        selected_provider_plan_digest: ProviderPlanDigest,
    ) -> Result<Self, &'static str> {
        if !matches!(
            role,
            AcceptedSemanticBindingRole::ConsoleIo
                | AcceptedSemanticBindingRole::ProcessExitExitProcessI32
        ) {
            return Err("accepted semantic role does not bind a selected provider plan");
        }
        let declaration_path = declaration_path.into();
        if declaration_path.is_empty() || declaration_path.chars().any(char::is_control) {
            return Err("accepted semantic binding has an invalid declaration path");
        }
        Ok(Self {
            role,
            package,
            declaration_path,
            normalized_schema_digest,
            selected_provider_plan_digest: Some(selected_provider_plan_digest),
            terminal_authority_permissions: Vec::new(),
            terminal_authority_permission_identities: terminal_psi::TerminalIdentityTable::default(
            ),
        })
    }

    pub fn new_service(
        role: AcceptedSemanticBindingRole,
        package: PackageKeyIdentity,
        declaration_path: impl Into<Box<str>>,
        normalized_schema_digest: ServiceSchemaDigest,
    ) -> Result<Self, &'static str> {
        if !matches!(
            role,
            AcceptedSemanticBindingRole::FilesystemHostService
                | AcceptedSemanticBindingRole::TimeHostService
        ) {
            return Err("accepted semantic role requires a selected provider plan");
        }
        let declaration_path = declaration_path.into();
        if declaration_path.is_empty() || declaration_path.chars().any(char::is_control) {
            return Err("accepted semantic binding has an invalid declaration path");
        }
        Ok(Self {
            role,
            package,
            declaration_path,
            normalized_schema_digest,
            selected_provider_plan_digest: None,
            terminal_authority_permissions: Vec::new(),
            terminal_authority_permission_identities: terminal_psi::TerminalIdentityTable::default(
            ),
        })
    }

    pub fn with_terminal_authority_permissions(
        mut self,
        mut permissions: Vec<ServiceTerminalAuthorityPermission>,
        permission_identities: &terminal_psi::TerminalIdentityTable,
    ) -> Result<Self, &'static str> {
        if permissions.is_empty() {
            self.terminal_authority_permissions.clear();
            self.terminal_authority_permission_identities =
                terminal_psi::TerminalIdentityTable::default();
            return Ok(self);
        }
        let is_console_io = self.role == AcceptedSemanticBindingRole::ConsoleIo;
        for permission in &permissions {
            validate_permission_row(
                is_console_io,
                self.normalized_schema_digest,
                permission,
                permission_identities,
            )?;
        }
        if permissions.len() > 1 {
            if !permissions.is_sorted_by(|left, right| {
                permission_identities.text(left.requirement_identity())
                    <= permission_identities.text(right.requirement_identity())
            }) {
                permissions.sort_unstable_by(|left, right| {
                    permission_identities
                        .text(left.requirement_identity())
                        .cmp(&permission_identities.text(right.requirement_identity()))
                });
            }
            if permissions.windows(2).any(|rows| {
                permission_identities.text(rows[0].requirement_identity())
                    == permission_identities.text(rows[1].requirement_identity())
            }) {
                return Err("terminal-authority permissions repeat an exact requirement");
            }
        }
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        for permission in &mut permissions {
            permission.rekey_requirement_identity(
                identities.intern(
                    permission_identities
                        .text(permission.requirement_identity())
                        .unwrap_or_default(),
                ),
            );
        }
        self.terminal_authority_permissions = permissions;
        self.terminal_authority_permission_identities = identities.build();
        Ok(self)
    }

    pub const fn role(&self) -> AcceptedSemanticBindingRole {
        self.role
    }

    pub const fn package(&self) -> PackageKeyIdentity {
        self.package
    }

    pub fn declaration_path(&self) -> &str {
        &self.declaration_path
    }

    pub const fn normalized_schema_digest(&self) -> ServiceSchemaDigest {
        self.normalized_schema_digest
    }

    pub const fn selected_provider_plan_digest(&self) -> Option<ProviderPlanDigest> {
        self.selected_provider_plan_digest
    }

    pub fn terminal_authority_permissions(&self) -> &[ServiceTerminalAuthorityPermission] {
        &self.terminal_authority_permissions
    }

    pub const fn terminal_authority_permission_identities(
        &self,
    ) -> &terminal_psi::TerminalIdentityTable {
        &self.terminal_authority_permission_identities
    }

    fn from_wire_parts(
        role: AcceptedSemanticBindingRole,
        package: PackageKeyIdentity,
        declaration_path: Box<str>,
        normalized_schema_digest: ServiceSchemaDigest,
        selected_provider_plan_digest: Option<ProviderPlanDigest>,
        terminal_authority_permissions: Vec<ServiceTerminalAuthorityPermission>,
        terminal_authority_permission_identities: terminal_psi::TerminalIdentityTable,
    ) -> Result<Self, &'static str> {
        let mut binding = match (role, selected_provider_plan_digest) {
            (
                AcceptedSemanticBindingRole::ConsoleIo
                | AcceptedSemanticBindingRole::ProcessExitExitProcessI32,
                Some(plan_digest),
            ) => Self::new(
                role,
                package,
                declaration_path,
                normalized_schema_digest,
                plan_digest,
            )?,
            (
                AcceptedSemanticBindingRole::ConsoleIo
                | AcceptedSemanticBindingRole::ProcessExitExitProcessI32,
                None,
            ) => return Err("accepted semantic role requires a selected provider plan"),
            (
                AcceptedSemanticBindingRole::FilesystemHostService
                | AcceptedSemanticBindingRole::TimeHostService,
                None,
            ) => Self::new_service(role, package, declaration_path, normalized_schema_digest)?,
            (
                AcceptedSemanticBindingRole::FilesystemHostService
                | AcceptedSemanticBindingRole::TimeHostService,
                Some(_),
            ) => return Err("accepted semantic role does not bind a selected provider plan"),
        };

        // Slot 0 is always the absent entry (`""`); canonical bindings intern
        // exactly one identity per sorted permission row in slots `1..=len`.
        let expected_table_len = terminal_authority_permissions
            .len()
            .checked_add(1)
            .ok_or("terminal-authority permission count overflowed")?;
        if terminal_authority_permission_identities.entries().len() != expected_table_len {
            return Err("terminal-authority permission identity table is non-canonical");
        }
        let is_console_io = role == AcceptedSemanticBindingRole::ConsoleIo;
        let mut previous_text: Option<&str> = None;
        for (row_index, permission) in terminal_authority_permissions.iter().enumerate() {
            let expected_index = u32::try_from(row_index + 1)
                .map(terminal_psi::TerminalIdentityIndex)
                .map_err(|_| "terminal-authority permission count overflowed")?;
            if permission.requirement_identity() != expected_index {
                return Err("terminal-authority permission identity index is non-canonical");
            }
            let text = validate_permission_row(
                is_console_io,
                normalized_schema_digest,
                permission,
                &terminal_authority_permission_identities,
            )?;
            if previous_text.is_some_and(|previous| previous >= text) {
                return Err(
                    "terminal-authority permissions are not strictly sorted by requirement identity",
                );
            }
            previous_text = Some(text);
        }

        binding.terminal_authority_permissions = terminal_authority_permissions;
        binding.terminal_authority_permission_identities = terminal_authority_permission_identities;
        Ok(binding)
    }
}

fn validate_permission_row<'a>(
    is_console_io: bool,
    normalized_schema_digest: ServiceSchemaDigest,
    permission: &ServiceTerminalAuthorityPermission,
    permission_identities: &'a terminal_psi::TerminalIdentityTable,
) -> Result<&'a str, &'static str> {
    if is_console_io
        && permission.permitted().classes().iter().any(|class| {
            !matches!(
                class,
                semantic_vocabulary::TerminalAuthorityClass::ProcessInput
                    | semantic_vocabulary::TerminalAuthorityClass::ProcessOutput
            )
        })
    {
        return Err("Console I/O acceptance grants only process input and output");
    }
    if permission.service_schema() != normalized_schema_digest {
        return Err("terminal-authority permission names a different service schema");
    }
    let Some(text) = permission_identities.text(permission.requirement_identity()) else {
        return Err("terminal-authority permission has an invalid requirement identity");
    };
    if text.is_empty() || text.chars().any(char::is_control) {
        return Err("terminal-authority permission has an invalid requirement identity");
    }
    Ok(text)
}

impl record_storage::Record for AcceptedSemanticBinding {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.role.write(output)?;
            self.package.write(output)?;
            self.declaration_path.write(output)?;
            self.normalized_schema_digest.write(output)?;
            self.selected_provider_plan_digest.write(output)?;
            self.terminal_authority_permissions.write(output)?;
            self.terminal_authority_permission_identities.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let role = AcceptedSemanticBindingRole::read(input)?;
            let package = PackageKeyIdentity::read(input)?;
            let declaration_path = Box::<str>::read(input)?;
            let normalized_schema_digest = ServiceSchemaDigest::read(input)?;
            let selected_provider_plan_digest = Option::<ProviderPlanDigest>::read(input)?;
            let terminal_authority_permissions =
                Vec::<ServiceTerminalAuthorityPermission>::read(input)?;
            let terminal_authority_permission_identities =
                terminal_psi::TerminalIdentityTable::read(input)?;
            Self::from_wire_parts(
                role,
                package,
                declaration_path,
                normalized_schema_digest,
                selected_provider_plan_digest,
                terminal_authority_permissions,
                terminal_authority_permission_identities,
            )
            .map_err(|reason| input.error(reason))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{TerminalAuthorityClass, TerminalAuthorityDisposition};

    #[test]
    fn console_io_permission_cannot_grant_process_exit() {
        let package = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let schema = ServiceSchemaDigest::from_digest([3; 32]);
        let binding = AcceptedSemanticBinding::new(
            AcceptedSemanticBindingRole::ConsoleIo,
            package,
            "Console",
            schema,
            ProviderPlanDigest::from_digest([5; 32]),
        )
        .unwrap();
        for (class, accepted) in [
            (TerminalAuthorityClass::ProcessInput, true),
            (TerminalAuthorityClass::ProcessOutput, true),
            (TerminalAuthorityClass::ProcessTermination, false),
        ] {
            let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
            let permission = ServiceTerminalAuthorityPermission::new(
                schema,
                identities.intern("Console::operation"),
                TerminalAuthorityDisposition::from_classes([class]),
            );
            let result = binding
                .clone()
                .with_terminal_authority_permissions(vec![permission], &identities.build());
            assert_eq!(result.is_ok(), accepted, "authority class {class:?}");
            if let Ok(binding) = result {
                let encoded = record_storage::encode(&binding, Default::default()).unwrap();
                let reopened: AcceptedSemanticBinding =
                    record_storage::decode(&encoded, Default::default()).unwrap();
                assert_eq!(binding, reopened);
                let permission = &reopened.terminal_authority_permissions()[0];
                assert_eq!(
                    reopened
                        .terminal_authority_permission_identities()
                        .text(permission.requirement_identity()),
                    Some("Console::operation")
                );
            }
        }
    }

    #[derive(record_storage::Record)]
    struct RawAcceptedSemanticBinding {
        role: AcceptedSemanticBindingRole,
        package: PackageKeyIdentity,
        declaration_path: String,
        normalized_schema_digest: ServiceSchemaDigest,
        selected_provider_plan_digest: Option<ProviderPlanDigest>,
        terminal_authority_permissions: Vec<ServiceTerminalAuthorityPermission>,
        terminal_authority_permission_identities: terminal_psi::TerminalIdentityTable,
    }

    #[test]
    fn wire_decode_preserves_canonical_layout_and_rejects_forged_bindings() {
        let package = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let schema = ServiceSchemaDigest::from_digest([3; 32]);
        let other_schema = ServiceSchemaDigest::from_digest([4; 32]);
        let plan = ProviderPlanDigest::from_digest([5; 32]);

        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let write_id = identities.intern("Console::write");
        let read_id = identities.intern("Console::read");
        let valid_console = AcceptedSemanticBinding::new(
            AcceptedSemanticBindingRole::ConsoleIo,
            package,
            "Console",
            schema,
            plan,
        )
        .unwrap()
        .with_terminal_authority_permissions(
            vec![
                ServiceTerminalAuthorityPermission::new(
                    schema,
                    write_id,
                    TerminalAuthorityDisposition::from_classes([
                        TerminalAuthorityClass::ProcessOutput,
                    ]),
                ),
                ServiceTerminalAuthorityPermission::new(
                    schema,
                    read_id,
                    TerminalAuthorityDisposition::from_classes([
                        TerminalAuthorityClass::ProcessInput,
                    ]),
                ),
            ],
            &identities.build(),
        )
        .unwrap();

        let valid_bytes = record_storage::encode(&valid_console, Default::default()).unwrap();
        let raw_matching = RawAcceptedSemanticBinding {
            role: valid_console.role(),
            package: valid_console.package(),
            declaration_path: valid_console.declaration_path().to_owned(),
            normalized_schema_digest: valid_console.normalized_schema_digest(),
            selected_provider_plan_digest: valid_console.selected_provider_plan_digest(),
            terminal_authority_permissions: valid_console.terminal_authority_permissions().to_vec(),
            terminal_authority_permission_identities: valid_console
                .terminal_authority_permission_identities()
                .clone(),
        };
        assert_eq!(
            valid_bytes,
            record_storage::encode(&raw_matching, Default::default()).unwrap(),
            "manual Record impl must preserve exact wire framing"
        );
        assert_eq!(
            record_storage::decode::<AcceptedSemanticBinding>(&valid_bytes, Default::default())
                .unwrap(),
            valid_console
        );

        let valid_service = AcceptedSemanticBinding::new_service(
            AcceptedSemanticBindingRole::FilesystemHostService,
            package,
            "HostFilesystem",
            schema,
        )
        .unwrap();
        let service_bytes = record_storage::encode(&valid_service, Default::default()).unwrap();
        assert_eq!(
            record_storage::decode::<AcceptedSemanticBinding>(&service_bytes, Default::default())
                .unwrap(),
            valid_service
        );

        let mut one_identity = terminal_psi::TerminalIdentityTableBuilder::default();
        let single_id = one_identity.intern("Console::operation");
        let single_table = one_identity.build();

        let mut control_identity = terminal_psi::TerminalIdentityTableBuilder::default();
        let control_id = control_identity.intern("Console::bad\nname");
        let control_table = control_identity.build();

        let mut reversed_identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let z_id = reversed_identities.intern("Console::z");
        let a_id = reversed_identities.intern("Console::a");
        let reversed_table = reversed_identities.build();

        let mut extra_identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let kept_id = extra_identities.intern("Console::a");
        let _stray_id = extra_identities.intern("Console::stray");
        let extra_table = extra_identities.build();

        let forged_cases: &[(&str, RawAcceptedSemanticBinding)] = &[
            (
                "console binding granting ProcessTermination",
                RawAcceptedSemanticBinding {
                    role: AcceptedSemanticBindingRole::ConsoleIo,
                    package,
                    declaration_path: "Console".into(),
                    normalized_schema_digest: schema,
                    selected_provider_plan_digest: Some(plan),
                    terminal_authority_permissions: vec![ServiceTerminalAuthorityPermission::new(
                        schema,
                        single_id,
                        TerminalAuthorityDisposition::from_classes([
                            TerminalAuthorityClass::ProcessTermination,
                        ]),
                    )],
                    terminal_authority_permission_identities: single_table.clone(),
                },
            ),
            (
                "plan-bound role missing provider plan digest",
                RawAcceptedSemanticBinding {
                    role: AcceptedSemanticBindingRole::ProcessExitExitProcessI32,
                    package,
                    declaration_path: "Exit".into(),
                    normalized_schema_digest: schema,
                    selected_provider_plan_digest: None,
                    terminal_authority_permissions: Vec::new(),
                    terminal_authority_permission_identities:
                        terminal_psi::TerminalIdentityTable::default(),
                },
            ),
            (
                "host-service role carrying provider plan digest",
                RawAcceptedSemanticBinding {
                    role: AcceptedSemanticBindingRole::FilesystemHostService,
                    package,
                    declaration_path: "HostFilesystem".into(),
                    normalized_schema_digest: schema,
                    selected_provider_plan_digest: Some(plan),
                    terminal_authority_permissions: Vec::new(),
                    terminal_authority_permission_identities:
                        terminal_psi::TerminalIdentityTable::default(),
                },
            ),
            (
                "empty declaration path",
                RawAcceptedSemanticBinding {
                    role: AcceptedSemanticBindingRole::TimeHostService,
                    package,
                    declaration_path: String::new(),
                    normalized_schema_digest: schema,
                    selected_provider_plan_digest: None,
                    terminal_authority_permissions: Vec::new(),
                    terminal_authority_permission_identities:
                        terminal_psi::TerminalIdentityTable::default(),
                },
            ),
            (
                "control character in declaration path",
                RawAcceptedSemanticBinding {
                    role: AcceptedSemanticBindingRole::TimeHostService,
                    package,
                    declaration_path: "Clock\tEvil".into(),
                    normalized_schema_digest: schema,
                    selected_provider_plan_digest: None,
                    terminal_authority_permissions: Vec::new(),
                    terminal_authority_permission_identities:
                        terminal_psi::TerminalIdentityTable::default(),
                },
            ),
            (
                "permission naming different service schema",
                RawAcceptedSemanticBinding {
                    role: AcceptedSemanticBindingRole::ConsoleIo,
                    package,
                    declaration_path: "Console".into(),
                    normalized_schema_digest: schema,
                    selected_provider_plan_digest: Some(plan),
                    terminal_authority_permissions: vec![ServiceTerminalAuthorityPermission::new(
                        other_schema,
                        single_id,
                        TerminalAuthorityDisposition::from_classes([
                            TerminalAuthorityClass::ProcessOutput,
                        ]),
                    )],
                    terminal_authority_permission_identities: single_table.clone(),
                },
            ),
            (
                "unsorted permission rows",
                RawAcceptedSemanticBinding {
                    role: AcceptedSemanticBindingRole::ConsoleIo,
                    package,
                    declaration_path: "Console".into(),
                    normalized_schema_digest: schema,
                    selected_provider_plan_digest: Some(plan),
                    terminal_authority_permissions: vec![
                        ServiceTerminalAuthorityPermission::new(
                            schema,
                            z_id,
                            TerminalAuthorityDisposition::from_classes([
                                TerminalAuthorityClass::ProcessOutput,
                            ]),
                        ),
                        ServiceTerminalAuthorityPermission::new(
                            schema,
                            a_id,
                            TerminalAuthorityDisposition::from_classes([
                                TerminalAuthorityClass::ProcessInput,
                            ]),
                        ),
                    ],
                    terminal_authority_permission_identities: reversed_table,
                },
            ),
            (
                "non-canonical identity index",
                RawAcceptedSemanticBinding {
                    role: AcceptedSemanticBindingRole::ConsoleIo,
                    package,
                    declaration_path: "Console".into(),
                    normalized_schema_digest: schema,
                    selected_provider_plan_digest: Some(plan),
                    terminal_authority_permissions: vec![ServiceTerminalAuthorityPermission::new(
                        schema,
                        terminal_psi::TerminalIdentityIndex::ABSENT,
                        TerminalAuthorityDisposition::from_classes([
                            TerminalAuthorityClass::ProcessOutput,
                        ]),
                    )],
                    terminal_authority_permission_identities: single_table.clone(),
                },
            ),
            (
                "stray unreferenced identity with empty permissions",
                RawAcceptedSemanticBinding {
                    role: AcceptedSemanticBindingRole::ConsoleIo,
                    package,
                    declaration_path: "Console".into(),
                    normalized_schema_digest: schema,
                    selected_provider_plan_digest: Some(plan),
                    terminal_authority_permissions: Vec::new(),
                    terminal_authority_permission_identities: single_table,
                },
            ),
            (
                "stray unreferenced identity with non-empty permissions",
                RawAcceptedSemanticBinding {
                    role: AcceptedSemanticBindingRole::ConsoleIo,
                    package,
                    declaration_path: "Console".into(),
                    normalized_schema_digest: schema,
                    selected_provider_plan_digest: Some(plan),
                    terminal_authority_permissions: vec![ServiceTerminalAuthorityPermission::new(
                        schema,
                        kept_id,
                        TerminalAuthorityDisposition::from_classes([
                            TerminalAuthorityClass::ProcessOutput,
                        ]),
                    )],
                    terminal_authority_permission_identities: extra_table,
                },
            ),
            (
                "control character in requirement identity",
                RawAcceptedSemanticBinding {
                    role: AcceptedSemanticBindingRole::ConsoleIo,
                    package,
                    declaration_path: "Console".into(),
                    normalized_schema_digest: schema,
                    selected_provider_plan_digest: Some(plan),
                    terminal_authority_permissions: vec![ServiceTerminalAuthorityPermission::new(
                        schema,
                        control_id,
                        TerminalAuthorityDisposition::from_classes([
                            TerminalAuthorityClass::ProcessOutput,
                        ]),
                    )],
                    terminal_authority_permission_identities: control_table,
                },
            ),
        ];

        for (label, raw) in forged_cases {
            let bytes = record_storage::encode(raw, Default::default()).unwrap();
            assert!(
                record_storage::decode::<AcceptedSemanticBinding>(&bytes, Default::default())
                    .is_err(),
                "forged binding must be rejected on decode: {label}"
            );
        }
    }
}
