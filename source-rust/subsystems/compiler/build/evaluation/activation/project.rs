// Extracts `BuildPlan.product`, `package_root`, and `directories` from the Build receiver and enforces artifact-only rules.
use super::HostBuildMachine;
use build_model::values::BuildTimeValue;
use package_compilation::build_declarations::{
    ApplicationDeclaration, BuildDeclaration, BuildEntryPath, BuildRequest, PackageDeclaration,
    ProjectName, SharedLibraryDeclaration, WorkspaceDeclaration,
};
use terminal_interpreter::{TerminalInstance, TerminalObservationRoot};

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
    machine: &HostBuildMachine,
    root: TerminalObservationRoot,
    requests: &[IssuedBuildRequest],
    host: &crate::build_execution::host::requests::TerminalBuildRequestHost,
) -> Result<Option<Destination>, String> {
    let program = instance.program();
    let receiver = machine.receiver_for(program.module())?;
    let plan = program
        .structural_type(receiver.structural_type)
        .ok_or("BuildPlan receiver has no structural declaration")?;
    let mut fields = plan
        .shape
        .fields()
        .filter(|field| program.module().identities.text(field.identity) == Some("product"));
    let (Some(field), None) = (fields.next(), fields.next()) else {
        return Err("BuildPlan must contain exactly one product field".into());
    };
    let selected = build_time_evaluation::projection::field_value(instance, root, field)?;
    let BuildTimeValue::Case { variant, payload } = selected else {
        return Err("BuildPlan.product did not produce a BuildProduct".into());
    };
    let mut product = match variant.as_str() {
        "Unselected" if payload.is_empty() => return Ok(None),
        "Package" => Destination::Project(BuildDeclaration::Package(PackageDeclaration {
            name: ProjectName::parse(text(field_value(payload, "name")?)?)?,
        })),
        "Application" => {
            Destination::Project(BuildDeclaration::Application(ApplicationDeclaration {
                name: ProjectName::parse(text(field_value(payload, "name")?)?)?,
                artifact_only: false,
            }))
        }
        "SharedLibrary" => {
            Destination::Project(BuildDeclaration::SharedLibrary(SharedLibraryDeclaration {
                name: ProjectName::parse(text(field_value(payload, "name")?)?)?,
            }))
        }
        "InterpretedBuild" => Destination::Successor(BuildEntryPath::parse(text(field_value(
            payload, "entry",
        )?)?)?),
        "Workspace" => {
            if !matches!(root, TerminalObservationRoot::ReturnedArgument(0)) {
                return Err("a workspace has no named Product declaration".into());
            }
            let marker = returned_case_handle(instance, field, &variant, "members")?;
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
    field: &terminal_psi::StructuralFieldDeclaration,
    variant: &str,
    member: &str,
) -> Result<terminal_interpreter::TerminalStructuralValue, String> {
    let program = instance.program();
    let terminal_psi::StructuralFieldType::Structural(product) = field.field_type else {
        return Err("internal compiler error: returned selection has no composite type".into());
    };
    let product = program
        .structural_type(product)
        .ok_or("returned selection has no structural declaration")?;
    let case = product
        .shape
        .cases()
        .iter()
        .find(|case| program.module().identities.text(case.identity) == Some(variant))
        .ok_or("returned selection has no active case declaration")?;
    let [members] = case.fields.as_slice() else {
        return Err("returned selection must contain exactly one handle".into());
    };
    if program.module().identities.text(members.identity) != Some(member) {
        return Err(format!("returned selection requires its {member} field"));
    }
    use terminal_psi::StructuralPathSegment as Path;
    instance
        .borrowed_entry_host_atom(
            0,
            &[
                Path::Field(field.identity),
                Path::Case(case.id),
                Path::Field(members.identity),
            ],
        )
        .map_err(|reason| format!("cannot read returned {member} handle: {reason:?}"))?
        .ok_or_else(|| format!("returned {member} requires an issued handle"))
}

pub(super) fn successor_directory(
    instance: &TerminalInstance<'_, '_>,
    machine: &HostBuildMachine,
    host: &crate::build_execution::host::filesystem::TerminalBuildFilesystemHost,
) -> Result<Option<package_compilation::build_execution::SuccessorDirectory>, String> {
    let program = instance.program();
    let receiver = machine.receiver_for(program.module())?;
    let plan = program
        .structural_type(receiver.structural_type)
        .ok_or("BuildPlan has no declaration")?;
    let field = plan
        .shape
        .fields()
        .find(|field| program.module().identities.text(field.identity) == Some("package_root"))
        .ok_or("BuildPlan has no package_root field")?;
    let selected = build_time_evaluation::projection::field_value(
        instance,
        TerminalObservationRoot::ReturnedArgument(0),
        field,
    )?;
    let BuildTimeValue::Case { variant, .. } = selected else {
        return Err("BuildPlan.package_root requires a BuildPackageRoot".into());
    };
    match variant.as_str() {
        "Current" => Ok(None),
        "Directory" => {
            let handle = returned_case_handle(instance, field, &variant, "path")?;
            host.successor_directory(&handle).map(Some)
        }
        _ => Err(format!("unknown Build package root {variant}")),
    }
}

pub(super) fn successor_directories(
    instance: &TerminalInstance<'_, '_>,
    machine: &HostBuildMachine,
    host: &crate::build_execution::host::filesystem::TerminalBuildFilesystemHost,
) -> Result<package_compilation::build_execution::BuildDirectoryMappings, String> {
    let program = instance.program();
    let receiver = machine.receiver_for(program.module())?;
    let plan = program
        .structural_type(receiver.structural_type)
        .ok_or("BuildPlan has no declaration")?;
    let field = plan
        .shape
        .fields()
        .find(|field| program.module().identities.text(field.identity) == Some("directories"))
        .ok_or("BuildPlan has no directories field")?;
    let marker = instance
        .borrowed_entry_host_atom(
            0,
            &[terminal_psi::StructuralPathSegment::Field(field.identity)],
        )
        .map_err(|reason| format!("cannot read returned directory list: {reason:?}"))?;
    host.successor_directories(marker.as_ref())
}

fn field_value(
    fields: Vec<(String, BuildTimeValue)>,
    expected: &str,
) -> Result<BuildTimeValue, String> {
    let mut fields = fields.into_iter();
    match (fields.next(), fields.next()) {
        (Some((name, value)), None) if name == expected => Ok(value),
        _ => Err(format!(
            "Build product requires exactly one `{expected}` field"
        )),
    }
}

fn text(value: BuildTimeValue) -> Result<String, String> {
    let BuildTimeValue::Text(bytes) = value else {
        return Err("Build product name or path must be a byte view".into());
    };
    String::from_utf8(bytes).map_err(|_| "Build product name or path must be UTF-8".into())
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
