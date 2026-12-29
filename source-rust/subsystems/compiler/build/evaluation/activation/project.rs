// Extracts `BuildPlan.product`, `package_root`, and `directories` directly
// from the Build receiver using a shared observation cursor/walker and
// enforces artifact-only rules without intermediate `BuildTimeValue` trees.

use package_compilation::build_declarations::{
    ApplicationDeclaration, BuildDeclaration, BuildEntryPath, BuildRequest, PackageDeclaration,
    ProjectName, SharedLibraryDeclaration, WorkspaceDeclaration,
};
use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
use terminal_interpreter::{
    TerminalInstance, TerminalObservationRoot, TerminalStorageContents, TerminalStorageCursor,
    TerminalStorageObservationValue, TerminalStorageWalker,
};
use terminal_psi::{
    StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
    StructuralTypeDeclaration, StructuralTypeShape,
};

use crate::build_execution::host::requests::IssuedBuildRequest;

pub(super) enum Destination {
    Project(BuildDeclaration), // Terminal project role (package, application, shared library, or workspace).
    Successor(BuildEntryPath), // InterpretedBuild handoff to a successor Build entry.
}

impl Destination {
    pub(super) fn project(&self) -> Option<&BuildDeclaration> {
        match self {
            Self::Project(declaration) => Some(declaration),
            Self::Successor(_) => None,
        }
    }
}

pub(super) fn destination(
    instance: &TerminalInstance<'_, '_>,
    root: TerminalObservationRoot,
    requests: &[IssuedBuildRequest],
    host: &crate::build_execution::host::requests::TerminalBuildRequestHost,
) -> Result<Option<Destination>, String> {
    let program = instance.program();
    let receiver = super::summary_receiver_for(program.module())?;
    let plan = program
        .structural_type(receiver.structural_type)
        .ok_or("BuildPlan receiver has no structural declaration")?;
    let cursor = instance
        .observation_cursor(root)
        .map_err(|error| format!("Terminal result contents: {error:?}"))?;
    let mut walker = cursor.direct_walker(receiver.structural_type);
    destination_with_cursor(
        instance,
        plan,
        &cursor,
        walker.as_mut(),
        root,
        requests,
        host,
    )
}

pub(super) fn destination_with_cursor(
    instance: &TerminalInstance<'_, '_>,
    plan: &StructuralTypeDeclaration,
    cursor: &TerminalStorageCursor<'_, '_>,
    walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    root: TerminalObservationRoot,
    requests: &[IssuedBuildRequest],
    host: &crate::build_execution::host::requests::TerminalBuildRequestHost,
) -> Result<Option<Destination>, String> {
    let program = instance.program();
    let identities = &program.module().identities;
    let mut fields = plan
        .shape
        .fields()
        .filter(|field| identities.text(field.identity) == Some("product"));
    let (Some(field), None) = (fields.next(), fields.next()) else {
        return Err("BuildPlan must contain exactly one product field".into());
    };
    if field.relevance.is_erased() {
        return Err("cannot project an erased field".into());
    }
    let StructuralFieldType::Structural(product_type) = field.field_type else {
        return Err("BuildPlan.product did not produce a BuildProduct".into());
    };
    let product_declaration = program
        .structural_type(product_type)
        .ok_or("Terminal result lost its structural declaration")?;
    let StructuralTypeShape::Sum { cases } = &product_declaration.shape else {
        return Err("BuildPlan.product did not produce a BuildProduct".into());
    };
    let selected = observe_sum_case_at_field(cursor, walker, field, product_type)?;
    let case = cases
        .iter()
        .find(|case| case.id == selected)
        .ok_or("Terminal result case is outside its declaration")?;
    let variant = identities
        .text(case.identity)
        .ok_or("Terminal vocabulary lost its declaration label")?;
    let mut product = match variant {
        "Unselected" if case.fields.is_empty() => return Ok(None),
        "Package" => Destination::Project(BuildDeclaration::Package(PackageDeclaration {
            name: ProjectName::parse(read_case_text(instance, cursor, field, case, "name")?)?,
        })),
        "Application" => {
            Destination::Project(BuildDeclaration::Application(ApplicationDeclaration {
                name: ProjectName::parse(read_case_text(instance, cursor, field, case, "name")?)?,
                artifact_only: false,
            }))
        }
        "SharedLibrary" => {
            Destination::Project(BuildDeclaration::SharedLibrary(SharedLibraryDeclaration {
                name: ProjectName::parse(read_case_text(instance, cursor, field, case, "name")?)?,
            }))
        }
        "InterpretedBuild" => Destination::Successor(BuildEntryPath::parse(read_case_text(
            instance, cursor, field, case, "entry",
        )?)?),
        "Workspace" => {
            if !matches!(root, TerminalObservationRoot::ReturnedArgument(0)) {
                return Err("a workspace has no named Product declaration".into());
            }
            let marker = returned_case_handle(instance, field, case, "members")?;
            let members = host.workspace_members(&marker)?;
            Destination::Project(BuildDeclaration::Workspace(WorkspaceDeclaration {
                members,
            }))
        }
        _ => return Err(format!("unknown Build product case `{variant}`")),
    };
    apply_artifact_only_requests(
        &mut product,
        requests
            .iter()
            .filter(|request| matches!(request.request(), BuildRequest::ArtifactOnly))
            .count(),
    )?;
    Ok(Some(product))
}

fn observe_sum_case_at_field(
    cursor: &TerminalStorageCursor<'_, '_>,
    walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    field: &StructuralFieldDeclaration,
    sum_type: semantic_vocabulary::StructuralTypeId,
) -> Result<semantic_vocabulary::StructuralCaseId, String> {
    if let Some(walker) = walker {
        walker.push_field(field.identity);
        let selected = walker
            .observe_sum_case(sum_type)
            .map_err(|error| format!("Terminal result tag: {error:?}"));
        walker.pop();
        return selected;
    }
    let observed = cursor
        .observe(&[Path::Field(field.id)])
        .map_err(|error| format!("Terminal result tag: {error:?}"))?;
    match observed {
        TerminalStorageObservationValue::Storage(TerminalStorageContents::Case(selected)) => {
            Ok(selected)
        }
        TerminalStorageObservationValue::Storage(_)
        | TerminalStorageObservationValue::Bytes(_)
        | TerminalStorageObservationValue::Opaque(_) => {
            Err("Terminal result has no active case".into())
        }
    }
}

fn read_case_text(
    instance: &TerminalInstance<'_, '_>,
    cursor: &TerminalStorageCursor<'_, '_>,
    product_field: &StructuralFieldDeclaration,
    case: &StructuralCaseDeclaration,
    expected: &str,
) -> Result<String, String> {
    let identities = &instance.program().module().identities;
    let [only_field] = case.fields.as_slice() else {
        return Err(format!(
            "Build product requires exactly one `{expected}` field"
        ));
    };
    if only_field.relevance.is_erased() {
        return Err("cannot project an erased field".into());
    }
    if identities.text(only_field.identity) != Some(expected) {
        return Err(format!(
            "Build product requires exactly one `{expected}` field"
        ));
    }
    let observed = cursor
        .observe(&[
            Path::Field(product_field.id),
            Path::Case(case.id),
            Path::Field(only_field.id),
        ])
        .map_err(|error| format!("Terminal result contents: {error:?}"))?;
    let TerminalStorageObservationValue::Bytes(bytes) = observed else {
        return Err("Build product name or path must be a byte view".into());
    };
    let mut copied = vec![0u8; bytes.len()];
    bytes
        .copy_to(&mut copied)
        .map_err(|error| format!("Terminal result byte view: {error:?}"))?;
    String::from_utf8(copied).map_err(|_| "Build product name or path must be UTF-8".into())
}

fn apply_artifact_only_requests(
    product: &mut Destination,
    artifact_only_request_count: usize,
) -> Result<(), String> {
    if artifact_only_request_count == 0 {
        return Ok(());
    }
    let Destination::Project(BuildDeclaration::Application(application)) = product else {
        return Err("artifact-only output requires an application role".into());
    };
    if artifact_only_request_count > 1 || application.artifact_only {
        return Err("Build requested artifact-only output more than once".into());
    }
    application.artifact_only = true;
    Ok(())
}

/// Read the selected opaque handle only after normal return. Its issuing host authenticates it.
fn returned_case_handle(
    instance: &TerminalInstance<'_, '_>,
    field: &StructuralFieldDeclaration,
    case: &StructuralCaseDeclaration,
    member: &str,
) -> Result<terminal_interpreter::TerminalStructuralValue, String> {
    let identities = &instance.program().module().identities;
    let [members] = case.fields.as_slice() else {
        return Err("returned selection must contain exactly one handle".into());
    };
    if members.relevance.is_erased() {
        return Err("cannot project an erased field".into());
    }
    if identities.text(members.identity) != Some(member) {
        return Err(format!("returned selection requires its {member} field"));
    }
    use terminal_psi::StructuralPathSegment as RuntimePath;
    instance
        .borrowed_entry_host_atom(
            0,
            &[
                RuntimePath::Field(field.identity),
                RuntimePath::Case(case.id),
                RuntimePath::Field(members.identity),
            ],
        )
        .map_err(|reason| format!("cannot read returned {member} handle: {reason:?}"))?
        .ok_or_else(|| format!("returned {member} requires an issued handle"))
}

pub(super) fn successor_directory_with_cursor(
    instance: &TerminalInstance<'_, '_>,
    plan: &StructuralTypeDeclaration,
    cursor: &TerminalStorageCursor<'_, '_>,
    walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    host: &crate::build_execution::host::filesystem::TerminalBuildFilesystemHost,
) -> Result<Option<package_compilation::build_execution::SuccessorDirectory>, String> {
    let program = instance.program();
    let identities = &program.module().identities;
    let mut fields = plan
        .shape
        .fields()
        .filter(|field| identities.text(field.identity) == Some("package_root"));
    let (Some(field), None) = (fields.next(), fields.next()) else {
        return Err("BuildPlan must contain exactly one package_root field".into());
    };
    if field.relevance.is_erased() {
        return Err("cannot project an erased field".into());
    }
    let StructuralFieldType::Structural(root_type) = field.field_type else {
        return Err("BuildPlan.package_root requires a BuildPackageRoot".into());
    };
    let root_declaration = program
        .structural_type(root_type)
        .ok_or("Terminal result lost its structural declaration")?;
    let StructuralTypeShape::Sum { cases } = &root_declaration.shape else {
        return Err("BuildPlan.package_root requires a BuildPackageRoot".into());
    };
    let selected = observe_sum_case_at_field(cursor, walker, field, root_type)?;
    let case = cases
        .iter()
        .find(|case| case.id == selected)
        .ok_or("Terminal result case is outside its declaration")?;
    let variant = identities
        .text(case.identity)
        .ok_or("Terminal vocabulary lost its declaration label")?;
    match variant {
        "Current" if case.fields.is_empty() => Ok(None),
        "Current" => Err("BuildPackageRoot::Current does not take a payload".into()),
        "Directory" => {
            let handle = returned_case_handle(instance, field, case, "path")?;
            host.successor_directory(&handle).map(Some)
        }
        _ => Err(format!("unknown Build package root {variant}")),
    }
}

pub(super) fn successor_directories_with_plan(
    instance: &TerminalInstance<'_, '_>,
    plan: &StructuralTypeDeclaration,
    host: &crate::build_execution::host::filesystem::TerminalBuildFilesystemHost,
) -> Result<package_compilation::build_execution::BuildDirectoryMappings, String> {
    let program = instance.program();
    let identities = &program.module().identities;
    let mut fields = plan
        .shape
        .fields()
        .filter(|field| identities.text(field.identity) == Some("directories"));
    let (Some(field), None) = (fields.next(), fields.next()) else {
        return Err("BuildPlan must contain exactly one directories field".into());
    };
    if field.relevance.is_erased() {
        return Err("cannot project an erased field".into());
    }
    let StructuralFieldType::Structural(directories_type) = field.field_type else {
        return Err("BuildPlan.directories requires a BuildDirectories record".into());
    };
    let directories_declaration = program
        .structural_type(directories_type)
        .ok_or("Terminal result lost its structural declaration")?;
    let StructuralTypeShape::Record {
        fields: directory_fields,
        ..
    } = &directories_declaration.shape
    else {
        return Err("BuildPlan.directories requires a BuildDirectories record".into());
    };
    if !directory_fields.is_empty() {
        return Err("BuildPlan.directories cannot declare unknown fields".into());
    }
    let marker = instance
        .borrowed_entry_host_atom(
            0,
            &[terminal_psi::StructuralPathSegment::Field(field.identity)],
        )
        .map_err(|reason| format!("cannot read returned directory list: {reason:?}"))?;
    host.successor_directories(marker.as_ref())
}

pub(super) fn named_identity(
    declaration: &BuildDeclaration,
) -> Option<(
    package_compilation::build_declarations::BuildDeclarationKind,
    ProjectName,
)> {
    let name = match declaration {
        BuildDeclaration::Application(application) => &application.name,
        BuildDeclaration::Package(package) => &package.name,
        BuildDeclaration::SharedLibrary(library) => &library.name,
        BuildDeclaration::Workspace(_) => return None,
    };
    Some((declaration.kind(), name.clone()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn apply_artifact_only_requests_enforces_single_application_request() {
        let mut application =
            Destination::Project(BuildDeclaration::Application(ApplicationDeclaration {
                name: ProjectName::parse("demo_app").unwrap(),
                artifact_only: false,
            }));
        apply_artifact_only_requests(&mut application, 0).unwrap();
        apply_artifact_only_requests(&mut application, 1).unwrap();
        assert!(matches!(
            application,
            Destination::Project(BuildDeclaration::Application(ApplicationDeclaration {
                artifact_only: true,
                ..
            }))
        ));
        assert!(apply_artifact_only_requests(&mut application, 1).is_err());

        let mut package = Destination::Project(BuildDeclaration::Package(PackageDeclaration {
            name: ProjectName::parse("demo_pkg").unwrap(),
        }));
        assert!(apply_artifact_only_requests(&mut package, 1).is_err());
        apply_artifact_only_requests(&mut package, 0).unwrap();
    }
}
