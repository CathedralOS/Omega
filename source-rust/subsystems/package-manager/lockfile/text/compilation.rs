// We encode and recover bounded length-framed `AcceptedPackageCompilation`
// sections for each lockfile occurrence.

use super::{
    MAXIMUM_POLICY_TEXT_BYTES,
    budget::Budget,
    framing::{LOCK, Reader, Writer},
};
use crate::hex_digest;
use crate::lock::{AcceptedPackageCompilation, PackageCheckedContext, PackageLockError as Error};
use build_providers::acceptance::ServiceTerminalAuthorityPermission;
use build_providers::acceptance::{AcceptedSemanticBinding, AcceptedSemanticBindingRole};
use semantic_vocabulary::PackageKeyIdentity;
use semantic_vocabulary::provider_identity::{ProviderPlanDigest, ServiceSchemaDigest};
use semantic_vocabulary::{TerminalAuthorityClass, TerminalAuthorityDisposition};

pub(super) fn write(
    value: &AcceptedPackageCompilation,
    package: PackageKeyIdentity,
    context: PackageCheckedContext,
) -> Result<String, Error> {
    let mut writer = Writer::new(&LOCK, MAXIMUM_POLICY_TEXT_BYTES);
    writer.row_hex("compiler", &value.compiler_identity())?;
    writer.row_hex("package", &package.digest())?;
    writer.row_str("purpose", context.purpose().name())?;
    writer.row_str("target", context.target().identity().as_str())?;
    writer.row_str(
        "execution",
        context
            .build_execution_profile()
            .map(|target| target.identity().as_str())
            .unwrap_or("none"),
    )?;
    writer.row_usize("bindings", value.semantic_bindings().len())?;
    for binding in value.semantic_bindings() {
        writer.row_usize("role", usize::from(binding.role().canonical_tag()))?;
        writer.row_hex("owner", &binding.package().digest())?;
        writer.section("declaration", binding.declaration_path())?;
        writer.row_hex("schema", binding.normalized_schema_digest().as_bytes())?;
        match binding.selected_provider_plan_digest() {
            Some(plan) => writer.row_hex("plan", plan.as_bytes())?,
            None => writer.row_str("plan", "none")?,
        }
        writer.row_usize(
            "permissions",
            binding.terminal_authority_permissions().len(),
        )?;
        for permission in binding.terminal_authority_permissions() {
            writer.row_hex("schema", permission.service_schema().as_bytes())?;
            writer.section(
                "requirement",
                binding
                    .terminal_authority_permission_identities()
                    .text(permission.requirement_identity())
                    .unwrap_or_default(),
            )?;
            writer.row_usize("classes", permission.permitted().classes().len())?;
            for class in permission.permitted().classes() {
                writer.row_usize("class", usize::from(class.canonical_tag()))?;
            }
        }
    }
    if !value.native_bindings.is_empty() {
        let bytes = record_storage::encode(
            &value.native_bindings,
            record_storage::RecordLimits {
                bytes: MAXIMUM_POLICY_TEXT_BYTES / 2,
                ..Default::default()
            },
        )
        .map_err(|error| Error::NativeBindings(error.to_string()))?;
        writer.row_hex("native_bindings_v1", &bytes)?;
    }
    writer.append("end_compilation\n")?;
    writer.finish()
}

pub(super) fn read(
    text: &str,
    package: PackageKeyIdentity,
    context: PackageCheckedContext,
    budget: &mut Budget,
) -> Result<AcceptedPackageCompilation, Error> {
    // Every retained string is a disjoint slice of `text`, so charging the full
    // section length upfront bounds all string copies before vector reserves.
    budget.owned(text.len())?;
    let mut reader = Reader::new(&LOCK, text);
    let compiler = digest(reader.field("compiler")?).map_err(|_| Error::CompilerIdentity)?;
    if digest(reader.field("package")?)? != package.digest()
        || reader.field("purpose")? != context.purpose().name()
        || reader.field("target")? != context.target().identity().as_str()
        || reader.field("execution")?
            != context
                .build_execution_profile()
                .map(|target| target.identity().as_str())
                .unwrap_or("none")
    {
        return Err(Error::OccurrenceCoverage);
    }
    let count = reader.count("bindings", budget.maximum_elements())?;
    if count > text.len() / 32 {
        return Err(Error::InvalidFraming);
    }
    budget.elements(count)?;
    budget.entries::<AcceptedSemanticBinding>(count)?;
    let mut bindings = Vec::new();
    crate::reserve!(bindings, count, Error);
    for _ in 0..count {
        let role = reader.count("role", u8::MAX as usize)? as u8;
        let role =
            AcceptedSemanticBindingRole::from_canonical_tag(role).ok_or(Error::InvalidFraming)?;
        let owner = PackageKeyIdentity::from_digest(digest(reader.field("owner")?)?)
            .ok_or(Error::InvalidFraming)?;
        let path = reader.section("declaration", MAXIMUM_POLICY_TEXT_BYTES)?;
        let schema = ServiceSchemaDigest::from_digest(digest(reader.field("schema")?)?);
        let plan = reader.field("plan")?;
        let binding = if plan == "none" {
            AcceptedSemanticBinding::new_service(role, owner, path, schema)
        } else {
            AcceptedSemanticBinding::new(
                role,
                owner,
                path,
                schema,
                ProviderPlanDigest::from_digest(digest(plan)?),
            )
        }
        .map_err(|_| Error::InvalidFraming)?;
        let count = reader.count("permissions", budget.maximum_elements())?;
        if count == 0 {
            bindings.push(binding);
            continue;
        }
        if count > text.len() / 32 {
            return Err(Error::InvalidFraming);
        }
        budget.elements(count)?;
        budget.entries::<ServiceTerminalAuthorityPermission>(count)?;
        let mut permission_identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let mut permissions: Vec<ServiceTerminalAuthorityPermission> = Vec::new();
        crate::reserve!(permissions, count, Error);
        for _ in 0..count {
            let permission_schema =
                ServiceSchemaDigest::from_digest(digest(reader.field("schema")?)?);
            let requirement = reader.section("requirement", MAXIMUM_POLICY_TEXT_BYTES)?;
            if permissions.last().is_some_and(|last| {
                permission_identities.text(last.requirement_identity()) >= Some(requirement)
            }) {
                return Err(Error::InvalidFraming);
            }
            let count = reader.count("classes", TerminalAuthorityClass::ALL.len())?;
            budget.elements(count)?;
            budget.entries::<TerminalAuthorityClass>(count)?;
            let mut classes = Vec::new();
            crate::reserve!(classes, count, Error);
            for _ in 0..count {
                let tag = reader.count("class", u8::MAX as usize)? as u8;
                classes.push(
                    TerminalAuthorityClass::ALL
                        .into_iter()
                        .find(|class| class.canonical_tag() == tag)
                        .ok_or(Error::InvalidFraming)?,
                );
            }
            let disposition = TerminalAuthorityDisposition::try_from_canonical_classes(classes)
                .map_err(|_| Error::InvalidFraming)?;
            permissions.push(ServiceTerminalAuthorityPermission::new(
                permission_schema,
                permission_identities.intern(requirement),
                disposition,
            ));
        }
        bindings.push(
            binding
                .with_terminal_authority_permissions(permissions, &permission_identities.build())
                .map_err(|_| Error::InvalidFraming)?,
        );
    }
    let mut compilation = AcceptedPackageCompilation::new(compiler, bindings)?;
    let ending = reader.line()?;
    if let Some(hex) = ending.strip_prefix("native_bindings_v1 ") {
        if hex.is_empty() || !hex.len().is_multiple_of(2) {
            return Err(Error::InvalidFraming);
        }
        // Check lowercase hex before reporting `AllocationLimitExceeded` so
        // malformed hex always fails as `InvalidFraming` even under tight budgets.
        if let Err(error) = budget.owned(hex.len() / 2) {
            return Err(if crate::lock::hex::is_lower_hex(hex.as_bytes()) {
                error
            } else {
                Error::InvalidFraming
            });
        }
        let mut bytes = Vec::new();
        crate::reserve!(bytes, hex.len() / 2, Error);
        if !crate::lock::hex::decode_lower_hex_into(hex.as_bytes(), &mut bytes) {
            return Err(Error::InvalidFraming);
        }
        compilation.native_bindings = budget.native_bindings(&bytes)?;
        if compilation.native_bindings.is_empty() {
            return Err(Error::InvalidFraming);
        }
        reader.expect("end_compilation")?;
    } else if ending != "end_compilation" {
        return Err(Error::InvalidFraming);
    }
    reader.finish()?;
    Ok(compilation)
}

fn digest(text: &str) -> Result<[u8; 32], Error> {
    hex_digest(text).ok_or(Error::InvalidFraming)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declarations::DependencyPurpose;
    use crate::lock::PackageLockRecoveryLimits;
    use target::TargetProfile;

    fn package() -> PackageKeyIdentity {
        PackageKeyIdentity::from_digest([7; 32]).unwrap()
    }

    fn context() -> PackageCheckedContext {
        PackageCheckedContext::new(
            DependencyPurpose::Product,
            TargetProfile::WindowsX64,
            Some(TargetProfile::WindowsX64),
        )
    }

    fn sample() -> AcceptedPackageCompilation {
        let schema = ServiceSchemaDigest::from_digest([3; 32]);
        let mut sample_identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let binding = AcceptedSemanticBinding::new(
            AcceptedSemanticBindingRole::ConsoleIo,
            package(),
            "std::Console",
            schema,
            ProviderPlanDigest::from_digest([5; 32]),
        )
        .unwrap()
        .with_terminal_authority_permissions(
            vec![ServiceTerminalAuthorityPermission::new(
                schema,
                sample_identities.intern("write_byte(byte: I32)"),
                TerminalAuthorityDisposition::from_classes(vec![
                    TerminalAuthorityClass::ProcessOutput,
                ]),
            )],
            &sample_identities.build(),
        )
        .unwrap();
        let service = AcceptedSemanticBinding::new_service(
            AcceptedSemanticBindingRole::TimeHostService,
            package(),
            "std::Clock",
            ServiceSchemaDigest::from_digest([4; 32]),
        )
        .unwrap();
        AcceptedPackageCompilation::new([9; 32], vec![binding, service]).unwrap()
    }

    fn recover(text: &str) -> Result<AcceptedPackageCompilation, Error> {
        read(
            text,
            package(),
            context(),
            &mut Budget::new(PackageLockRecoveryLimits::default()),
        )
    }

    fn refuses_occurrence(text: &str, key: PackageKeyIdentity, context: PackageCheckedContext) {
        let mut budget = Budget::new(PackageLockRecoveryLimits::default());
        assert_eq!(
            read(text, key, context, &mut budget),
            Err(Error::OccurrenceCoverage)
        );
    }

    #[test]
    fn exact_compilation_bindings_and_permissions_roundtrip() {
        let original = sample();
        let text = write(&original, package(), context()).unwrap();
        let recovered = recover(&text).unwrap();
        assert_eq!(original, recovered);
        assert_eq!(write(&recovered, package(), context()).unwrap(), text);
        assert_ne!(
            recover(&text.replace("std::Console", "std::Another")).unwrap(),
            original
        );
        assert_ne!(
            recover(&text.replace(&"05".repeat(32), &"06".repeat(32))).unwrap(),
            original
        );
    }

    // Existing locks must keep verifying, so the shared framing has to write
    // exactly the bytes the lock-only writer wrote before it.
    #[test]
    fn compilation_text_keeps_its_canonical_bytes() {
        let expected = concat!(
            "compiler 0909090909090909090909090909090909090909090909090909090909090909\n",
            "package 0707070707070707070707070707070707070707070707070707070707070707\n",
            "purpose product\n",
            "target omega.target-profile.v1:windows_x86_64\n",
            "execution omega.target-profile.v1:windows_x86_64\n",
            "bindings 2\n",
            "role 10\n",
            "owner 0707070707070707070707070707070707070707070707070707070707070707\n",
            "declaration 12\n",
            "std::Consoleschema 0303030303030303030303030303030303030303030303030303030303030303\n",
            "plan 0505050505050505050505050505050505050505050505050505050505050505\n",
            "permissions 1\n",
            "schema 0303030303030303030303030303030303030303030303030303030303030303\n",
            "requirement 21\n",
            "write_byte(byte: I32)classes 1\n",
            "class 6\n",
            "role 3\n",
            "owner 0707070707070707070707070707070707070707070707070707070707070707\n",
            "declaration 10\n",
            "std::Clockschema 0404040404040404040404040404040404040404040404040404040404040404\n",
            "plan none\n",
            "permissions 0\n",
            "end_compilation\n",
        );
        assert_eq!(write(&sample(), package(), context()).unwrap(), expected);
        assert_eq!(recover(expected).unwrap(), sample());
    }

    #[test]
    fn only_an_absent_native_record_means_no_offered_bindings() {
        let historical = write(&sample(), package(), context()).unwrap();
        let recovered = recover(&historical).unwrap();
        assert!(recovered.native_bindings().is_empty());
        assert_eq!(write(&recovered, package(), context()).unwrap(), historical);

        // The first eight bytes of a native record give its number of entries.
        // An explicit empty vector and a count larger than our whole budget
        // must both refuse, along with malformed rows.
        for record in ["", "0", "GG", "01", "0000000000000000", "ffffffffffffffff"] {
            let changed = historical.replace(
                "end_compilation",
                &format!("native_bindings_v1 {record}\nend_compilation"),
            );
            assert!(recover(&changed).is_err(), "{record}");
        }

        // Invalid hex preserves InvalidFraming precedence even when owned budget is tight.
        let empty = AcceptedPackageCompilation::new([9; 32], Vec::new()).unwrap();
        let empty_text = write(&empty, package(), context()).unwrap();
        let bad_hex =
            empty_text.replace("end_compilation", "native_bindings_v1 0A\nend_compilation");
        let tight_limits = PackageLockRecoveryLimits {
            maximum_owned_bytes: bad_hex.len(),
            ..Default::default()
        };
        assert_eq!(
            read(
                &bad_hex,
                package(),
                context(),
                &mut Budget::new(tight_limits)
            ),
            Err(Error::InvalidFraming)
        );
        let valid_hex =
            empty_text.replace("end_compilation", "native_bindings_v1 0a\nend_compilation");
        assert_eq!(
            read(
                &valid_hex,
                package(),
                context(),
                &mut Budget::new(tight_limits)
            ),
            Err(Error::AllocationLimitExceeded)
        );
    }

    #[test]
    fn compilation_identity_is_required_and_canonical() {
        let text = write(&sample(), package(), context()).unwrap();
        assert_eq!(
            AcceptedPackageCompilation::new([0; 32], Vec::new()),
            Err(Error::CompilerIdentity)
        );
        for changed in [
            text.replace(&"09".repeat(32), &"00".repeat(32)),
            text.replace(&"09".repeat(32), "missing"),
            text.replace(&"09".repeat(32), &"AB".repeat(32)),
            text.lines().skip(1).collect::<Vec<_>>().join("\n"),
        ] {
            assert!(recover(&changed).is_err());
        }
    }

    #[test]
    fn compilation_inputs_cannot_move_between_occurrences_or_contexts() {
        let text = write(&sample(), package(), context()).unwrap();
        let other_package = PackageKeyIdentity::from_digest([8; 32]).unwrap();
        refuses_occurrence(&text, other_package, context());
        assert_eq!(
            recover(&text.replace("purpose product", "purpose build")),
            Err(Error::OccurrenceCoverage)
        );
        let build = PackageCheckedContext::new(
            DependencyPurpose::Build,
            context().target(),
            context().build_execution_profile(),
        );
        refuses_occurrence(&text, package(), build);
        let other_target = TargetProfile::ALL
            .into_iter()
            .find(|target| *target != context().target())
            .unwrap();
        let other_target = PackageCheckedContext::new(
            DependencyPurpose::Product,
            other_target,
            context().build_execution_profile(),
        );
        refuses_occurrence(&text, package(), other_target);
        let other_execution =
            PackageCheckedContext::new(DependencyPurpose::Product, context().target(), None);
        refuses_occurrence(&text, package(), other_execution);
    }

    #[test]
    fn compilation_decode_counts_and_storage_are_aggregate_and_bounded() {
        let text = write(&sample(), package(), context()).unwrap();
        let mut limits = PackageLockRecoveryLimits {
            maximum_policy_elements: 4,
            ..Default::default()
        };
        let mut budget = Budget::new(limits);
        assert!(read(&text, package(), context(), &mut budget).is_ok());
        assert!(read(&text, package(), context(), &mut budget).is_err());
        limits.maximum_owned_bytes = text.len() - 1;
        assert_eq!(
            read(&text, package(), context(), &mut Budget::new(limits)),
            Err(Error::AllocationLimitExceeded)
        );
        // Name the tampered rows from the sample's own tags, so a renumbered
        // role or class cannot turn a corruption into an unchanged copy.
        let role = format!(
            "role {}",
            AcceptedSemanticBindingRole::ConsoleIo.canonical_tag()
        );
        let class = format!(
            "class {}",
            TerminalAuthorityClass::ProcessOutput.canonical_tag()
        );
        for changed in [
            text.replace("bindings 2", "bindings 999999999"),
            text.replace("permissions 1", "permissions 999999999"),
            text.replace("classes 1", "classes 99"),
            text.replace(&format!("{role}\n"), "role 99\n"),
            text.replace(&format!("{class}\n"), "class 99\n"),
            format!("{text}trailing\n"),
            text[..text.len() - 1].to_owned(),
        ] {
            assert_ne!(changed, text);
            assert!(recover(&changed).is_err());
        }
    }
}
