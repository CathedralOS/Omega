// Path-keyed `ProgramLaunch` table, child delegation, and runtime dispatch for
// one Build activation.
//
// `ProgramInstallation::admit` (in `admission.rs`) verifies reach ceilings,
// validates the launcher's checked sum result shape (`ResultShape`), pins
// executable bindings into `table`, and probes host confinement before any
// Build code runs. During execution, `run` looks up the logical path in
// `table`, extracts borrowed argument byte views, stages readable inputs (from
// either the activation's filesystem or a parent's forwarded snapshot), runs
// the pinned image via `build_program_launch`, and writes any returned output
// files back to the staging sink.
//
// `delegate` attenuates the parent's `table` for a child dependency: it keeps
// only explicitly requested logical paths, applies child directory remaps, and
// forwards the parent's input snapshots and live output sink so the child never
// gains ambient access to the parent's filesystem. `used_table` reports the
// grants actually launched (or all held grants if the Build reached launch or
// delegation) for reuse validation.

use build_program_launch::RunStatus;
use package_compilation::ProgramOutputSink;
use package_compilation::build_execution::{
    ProgramGrant, ProgramLaunchTable, RestrictedBuildBounds, RestrictedBuildRequest,
    remap_logical_program_path, validate_logical_program_path,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Path, IntegerSign, IntegerType, IntegerValue, ScalarType,
    StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use std::{
    path::Path as FsPath,
    sync::{Arc, Mutex},
    time::Duration,
};
use terminal_interpreter::{
    TerminalAggregateValue, TerminalBoundaryStorageBuffer, TerminalEffectResult,
    TerminalScalarValue, TerminalStorageContents,
};

mod admission;
mod files;

#[derive(Default)]
pub(crate) struct ProgramInstallation {
    entry_name: Arc<str>,
    worker: Option<Arc<FsPath>>, // Host supervisor binary path (required on Linux when `table` is non-empty).
    table: ProgramLaunchTable,   // Admitted grants keyed by canonical logical program path.
    runtime_cases: Option<ResultShape>, // Populated when `reaches_launch` is true.
    launched: Mutex<ProgramLaunchTable>, // Subset of `table` actually executed during this activation.
    reaches_launch: bool,
    delegates_programs: bool,
}

impl ProgramInstallation {
    /// Grants that were actually launched during this activation, or all
    /// held grants if the Build reached ProgramLaunch/delegation (for reuse validation).
    pub(crate) fn used_table(&self) -> ProgramLaunchTable {
        if let Ok(launched) = self.launched.lock()
            && !launched.is_empty()
        {
            return launched.clone();
        }
        if self.reaches_launch || self.delegates_programs {
            self.table.clone()
        } else {
            ProgramLaunchTable::new()
        }
    }

    pub(crate) fn requests(
        &self,
        bounds: &RestrictedBuildBounds,
        profile: Option<target::TargetProfile>,
    ) -> impl Iterator<Item = RestrictedBuildRequest> {
        let emit = self.reaches_launch || self.delegates_programs;
        let grants: Vec<_> = if emit {
            self.table.values().cloned().collect()
        } else {
            Vec::new()
        };
        let bounds = bounds.clone();
        grants.into_iter().map(move |grant| {
            RestrictedBuildRequest::for_program(grant.meaning, bounds.clone(), profile)
        })
    }

    fn lookup_grant(&self, logical_path: &str) -> Option<&ProgramGrant> {
        #[cfg(windows)]
        {
            self.table.get(logical_path).or_else(|| {
                let stripped = logical_path
                    .strip_suffix(".exe")
                    .or_else(|| logical_path.strip_suffix(".EXE"))?;
                self.table.get(stripped)
            })
        }
        #[cfg(not(windows))]
        {
            self.table.get(logical_path)
        }
    }

    /// Attenuate this activation's launch table for one child registration:
    /// keep only explicitly delegated paths, verify the parent holds each one,
    /// apply child directory remaps, and forward the parent's file bindings.
    pub(crate) fn delegate(
        &self,
        requested_paths: &[Arc<str>],
        remaps: &[(Arc<str>, Arc<str>)],
        filesystem: &std::sync::Arc<super::filesystem::TerminalBuildFilesystemHost>,
    ) -> Result<ProgramLaunchTable, String> {
        if requested_paths.is_empty() {
            return Ok(ProgramLaunchTable::new());
        }
        let mut child_table = ProgramLaunchTable::new();
        for path in requested_paths {
            validate_logical_program_path(path)?;
            let parent_grant = self.lookup_grant(path).ok_or_else(|| {
                format!(
                    "Build `{}` cannot delegate ungranted program `{path}`",
                    self.entry_name
                )
            })?;
            let child_path = remap_logical_program_path(path, remaps)?;
            let forwarded = if let Some(files) = &parent_grant.files {
                Some(std::sync::Arc::clone(files))
            } else if !parent_grant.meaning.readable.is_empty()
                || !parent_grant.meaning.writable.is_empty()
            {
                Some(filesystem.forward_program_files(&parent_grant.meaning)?)
            } else {
                None
            };
            let child_grant = parent_grant.remapped(child_path, forwarded)?;
            child_table.insert(child_grant)?;
        }
        Ok(child_table)
    }

    pub(crate) fn uses_files(&self) -> bool {
        self.table.values().any(|grant| {
            grant.files.is_none()
                && (!grant.meaning.readable.is_empty() || !grant.meaning.writable.is_empty())
        })
    }

    fn record_launch(&self, grant: &ProgramGrant) {
        if let Ok(mut launched) = self.launched.lock()
            && launched.get(grant.logical_path()).is_none()
        {
            let _ = launched.insert(grant.clone());
        }
    }
}

#[derive(PartialEq, Eq)]
struct ResultShape {
    id: StructuralTypeId,
    exited: StructuralCaseId,
    status: StructuralFieldId,
    failed: StructuralCaseId,
    abnormal: StructuralCaseId,
    timeout: StructuralCaseId,
}

impl ResultShape {
    fn new(module: &terminal_psi::TerminalModule, id: StructuralTypeId) -> Result<Self, String> {
        let declaration = terminal_psi::find_structural_type(&module.types.structural_types, id)
            .ok_or("lost program result type")?;
        let terminal_psi::StructuralTypeShape::Sum { cases } = &declaration.shape else {
            return Err("launcher result must be a sum".into());
        };
        if cases.len() != 5 {
            return Err("launcher result has an incompatible case declaration".into());
        }
        let mut not_run_case = None;
        let mut exited_case = None;
        let mut failed_case = None;
        let mut abnormal_case = None;
        let mut timeout_case = None;
        for candidate in cases {
            match module.identities.text(candidate.identity) {
                Some("NotRun") if not_run_case.is_none() && candidate.fields.is_empty() => {
                    not_run_case = Some(candidate.id);
                }
                Some("Exited") if exited_case.is_none() => exited_case = Some(candidate),
                Some("StartFailed") if failed_case.is_none() && candidate.fields.is_empty() => {
                    failed_case = Some(candidate.id);
                }
                Some("AbnormalExit") if abnormal_case.is_none() && candidate.fields.is_empty() => {
                    abnormal_case = Some(candidate.id);
                }
                Some("TimedOut") if timeout_case.is_none() && candidate.fields.is_empty() => {
                    timeout_case = Some(candidate.id);
                }
                _ => {
                    return Err("launcher result has an incompatible case declaration".into());
                }
            }
        }
        let _not_run =
            not_run_case.ok_or_else(|| String::from("missing launcher result case `NotRun`"))?;
        let exited =
            exited_case.ok_or_else(|| String::from("missing launcher result case `Exited`"))?;
        let [status] = exited.fields.as_slice() else {
            return Err("missing launcher status field".into());
        };
        if module.identities.text(status.identity) != Some("status")
            || status.field_type
                != terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(
                    status_integer_type(),
                ))
        {
            return Err("launcher status field must be `status: u32`".into());
        }
        let failed = failed_case
            .ok_or_else(|| String::from("missing launcher result case `StartFailed`"))?;
        let abnormal = abnormal_case
            .ok_or_else(|| String::from("missing launcher result case `AbnormalExit`"))?;
        let timeout =
            timeout_case.ok_or_else(|| String::from("missing launcher result case `TimedOut`"))?;
        Ok(Self {
            id,
            exited: exited.id,
            status: status.id,
            failed,
            abnormal,
            timeout,
        })
    }

    fn finish(&self, outcome: RunStatus) -> Result<TerminalEffectResult, String> {
        let (case, fields) = match outcome {
            RunStatus::StartFailed => (self.failed, vec![]),
            RunStatus::AbnormalExit => (self.abnormal, vec![]),
            RunStatus::TimedOut => (self.timeout, vec![]),
            RunStatus::Exited(code) => (
                self.exited,
                vec![(
                    vec![Path::Field(self.status)],
                    TerminalScalarValue::Integer {
                        scalar_type: status_integer_type(),
                        value: IntegerValue::Unsigned(u128::from(code)),
                    },
                )],
            ),
        };
        Ok(TerminalEffectResult::Aggregate(
            TerminalAggregateValue::from_scalars(self.id, Some(case), fields),
        ))
    }
}

fn status_integer_type() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 32).expect("u32 is a supported carrier")
}

// Extract a guest `@[@[u8]]` argument list. Returns `Ok(None)` when `max_items`
// or `max_total_bytes` is exceeded so `run` can report `RunStatus::StartFailed`
// rather than a hard host protocol rejection.
pub(super) fn read_borrowed_byte_views(
    storage: &[TerminalBoundaryStorageBuffer],
    expected_argument_index: usize,
    max_items: usize,
    max_total_bytes: usize,
    label: &str,
) -> Result<Option<Vec<Vec<u8>>>, String> {
    let [TerminalBoundaryStorageBuffer::Structural(argument)] = storage else {
        return Err(format!("{label} requires one shared byte-view array"));
    };
    if argument.argument_index() != expected_argument_index
        || argument.access() != terminal_psi::StructuralAccess::SharedBorrow
    {
        return Err(format!("{label} array lost its borrowed access"));
    }
    let [outer] = argument.values() else {
        return Err(format!("{label} array has no retained backing"));
    };
    let TerminalStorageContents::Elements { length, values } = &outer.contents else {
        return Err(format!("{label} array has no element view"));
    };
    if !outer.path.is_empty() || *length != values.len() {
        return Err(format!("{label} array lost its checked extent"));
    }
    if *length > max_items {
        return Ok(None);
    }
    let mut items = Vec::with_capacity(*length);
    let mut bytes_left = max_total_bytes;
    for (index, value) in values.iter().enumerate() {
        let TerminalStorageContents::Bytes(bytes) = &value.contents else {
            return Err(format!("{label} element requires a byte view"));
        };
        if value.path.as_slice() != [Path::FixedIndex(index as u64)] {
            return Err(format!("{label} element lost its array position"));
        }
        let Some(remaining) = usize::checked_sub(bytes_left, bytes.len()) else {
            return Ok(None);
        };
        bytes_left = remaining;
        items.push(bytes.to_vec());
    }
    Ok(Some(items))
}

impl ProgramInstallation {
    pub(super) fn run(
        &self,
        path_bytes: &[u8],
        storage: &[TerminalBoundaryStorageBuffer],
        filesystem: &super::filesystem::TerminalBuildFilesystemHost,
    ) -> Result<TerminalEffectResult, String> {
        let logical_path = std::str::from_utf8(path_bytes).map_err(|_| {
            format!(
                "Build `{}` has no ProgramLaunch grant for non-UTF-8 logical path",
                self.entry_name
            )
        })?;
        let grant = self.lookup_grant(logical_path).ok_or_else(|| {
            format!(
                "Build `{}` has no ProgramLaunch grant for logical path `{logical_path}`",
                self.entry_name
            )
        })?;
        let worker = self
            .worker
            .as_deref()
            .ok_or("the program supervisor is unavailable")?;
        let shape = self
            .runtime_cases
            .as_ref()
            .ok_or("internal compiler error: missing launcher result type")?;
        let Some(arguments) =
            read_borrowed_byte_views(storage, 1, 4096, 4 << 20, "launcher argument")?
        else {
            return shape.finish(RunStatus::StartFailed);
        };
        let initial: Vec<_> = match &grant.files {
            Some(files) => files.initial.clone(),
            None => filesystem.initial_program_files(&grant.meaning.readable)?,
        };
        let files = bounded_process::PrivateFilesystemFiles {
            initial,
            outputs: grant.meaning.writable.clone(),
        };
        let timeout = Duration::from_millis(grant.meaning.timeout_ms);
        self.record_launch(grant);
        let output = grant
            .image
            .run(worker, &arguments, files, timeout)
            .map_err(|error| error.to_string())?;
        if !output.outputs.is_empty() {
            match &grant.files {
                Some(files) => files
                    .output
                    .as_ref()
                    .ok_or("program returned outputs without a staging grant")?
                    .write(output.outputs)?,
                None => filesystem.write(
                    &package_compilation::ProgramPathPool::from_slices(&grant.meaning.writable),
                    output.outputs,
                )?,
            }
        }
        shape.finish(output.status)
    }
}

#[cfg(test)]
mod tests {
    use super::ResultShape;
    use build_program_launch::RunStatus;
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, StructuralTypeId};
    use terminal_interpreter::TerminalEffectResult;

    fn case_id(raw: u64) -> StructuralCaseId {
        StructuralCaseId::new(raw).expect("non-zero case id")
    }

    #[test]
    fn result_shape_finish_maps_all_run_statuses() {
        let shape = ResultShape {
            id: StructuralTypeId::new(1).expect("non-zero type id"),
            exited: case_id(10),
            status: StructuralFieldId::new(20).expect("non-zero field id"),
            failed: case_id(11),
            abnormal: case_id(12),
            timeout: case_id(13),
        };
        let TerminalEffectResult::Aggregate(exited) =
            shape.finish(RunStatus::Exited(7)).expect("exited result")
        else {
            panic!("expected aggregate");
        };
        assert_eq!(exited.result_case, Some(case_id(10)));
        assert_eq!(exited.fields.len(), 1);

        let TerminalEffectResult::Aggregate(timed_out) =
            shape.finish(RunStatus::TimedOut).expect("timed out result")
        else {
            panic!("expected aggregate");
        };
        assert_eq!(timed_out.result_case, Some(case_id(13)));
        assert!(timed_out.fields.is_empty());
    }

    #[test]
    fn result_shape_rejects_malformed_sum_declarations() {
        use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
        use terminal_psi::{
            BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
            StructuralFieldType, StructuralMultiplicity, StructuralTypeDeclaration,
            StructuralTypeShape, TerminalIdentityTableBuilder, TerminalModule,
        };

        fn build_run_result(
            include_not_run: bool,
            status_name: &str,
            status_bits: u16,
            payload_on_failed: bool,
        ) -> (TerminalModule, StructuralTypeId) {
            let mut identities = TerminalIdentityTableBuilder::default();
            let ty = StructuralTypeId::new(1).unwrap();
            let ty_name = identities.intern("RunResult");
            let status_id = identities.intern(status_name);
            let status_ty = StructuralFieldType::Scalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, status_bits).unwrap(),
            ));
            let mut cases = Vec::new();
            if include_not_run {
                cases.push(StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: case_id(1),
                    identity: identities.intern("NotRun"),
                    fields: Vec::new(),
                });
            }
            cases.push(StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: case_id(2),
                identity: identities.intern("Exited"),
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: status_id,
                    relevance: BindingRelevance::Relevant,
                    field_type: status_ty.clone(),
                    storage: None,
                }],
            });
            let failed_fields = if payload_on_failed {
                vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(2).unwrap(),
                    identity: status_id,
                    relevance: BindingRelevance::Relevant,
                    field_type: status_ty,
                    storage: None,
                }]
            } else {
                Vec::new()
            };
            cases.push(StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: case_id(3),
                identity: identities.intern("StartFailed"),
                fields: failed_fields,
            });
            cases.push(StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: case_id(4),
                identity: identities.intern("AbnormalExit"),
                fields: Vec::new(),
            });
            cases.push(StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: case_id(5),
                identity: identities.intern("TimedOut"),
                fields: Vec::new(),
            });

            let mut module = TerminalModule::declarations();
            module.identities = identities.build();
            module
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: ty,
                    identity: ty_name,
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: false,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::Sum { cases },
                    scalar_restriction: None,
                    requires: Vec::new(),
                });
            (module, ty)
        }

        let (valid, valid_ty) = build_run_result(true, "status", 32, false);
        assert!(ResultShape::new(&valid, valid_ty).is_ok());

        let (missing_not_run, ty) = build_run_result(false, "status", 32, false);
        assert!(ResultShape::new(&missing_not_run, ty).is_err());

        let (wrong_field_name, ty) = build_run_result(true, "code", 32, false);
        assert!(ResultShape::new(&wrong_field_name, ty).is_err());

        let (wrong_width, ty) = build_run_result(true, "status", 64, false);
        assert!(ResultShape::new(&wrong_width, ty).is_err());

        let (payload_on_failed, ty) = build_run_result(true, "status", 32, true);
        assert!(ResultShape::new(&payload_on_failed, ty).is_err());
    }
}
