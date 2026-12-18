// Support module for `host::programs` that reads logical input files and
// implements `ProgramOutputSink` over `TerminalBuildFilesystemHost`.

use super::super::filesystem::TerminalBuildFilesystemHost;
use package_compilation::{
    ForwardedProgramFiles, ProgramOutputBacking, ProgramOutputSink, ProgramPathPool,
    RestrictedProgramLaunch,
};
use std::sync::Arc;

impl TerminalBuildFilesystemHost {
    pub(super) fn initial_program_files(
        &self,
        paths: &[Vec<u8>],
    ) -> Result<Vec<(Vec<u8>, Arc<[u8]>)>, String> {
        if paths.is_empty() {
            return Ok(Vec::new());
        }
        self.with_program_files(|runtime| {
            let mut remaining = 64 << 20; // 64 MiB combined budget across all staged input files for one launch.
            let mut files: Vec<(Vec<u8>, Arc<[u8]>)> = Vec::with_capacity(paths.len());
            for path in paths {
                let bytes = read_input(runtime, path, remaining)?;
                remaining -= bytes.len();
                let entry: Arc<[u8]> = bytes.into();
                match lookup_sorted_tail_first_by(&files, |(existing, _)| existing.cmp(path)) {
                    Ok(index) => files[index].1 = entry,
                    Err(index) if index == files.len() => files.push((path.clone(), entry)),
                    Err(index) => files.insert(index, (path.clone(), entry)),
                }
            }
            Ok(files)
        })
    }

    pub(super) fn forward_program_files(
        self: &Arc<Self>,
        grant: &RestrictedProgramLaunch,
    ) -> Result<Arc<ForwardedProgramFiles>, String> {
        let initial = self.initial_program_files(&grant.readable)?;
        let bytes = initial.iter().map(|(_, file)| file.len() as u64).sum();
        let storage = self
            .program_file_account()
            .reserve_storage(initial.len() as u64, bytes)
            .map_err(|why| format!("cannot retain delegated program inputs: {why:?}"))?;
        let output = if grant.writable.is_empty() {
            None
        } else {
            self.require_live()?;
            Some(ProgramOutputBacking::new(
                Arc::clone(self) as Arc<dyn ProgramOutputSink>,
                ProgramPathPool::from_slices(&grant.writable),
            ))
        };
        Ok(Arc::new(ForwardedProgramFiles {
            initial,
            output,
            storage,
        }))
    }
}

impl ProgramOutputSink for TerminalBuildFilesystemHost {
    fn require_live(&self) -> Result<(), String> {
        self.with_program_files(|_| Ok(())).map_err(|why| {
            format!("program output's original staging activation is unavailable: {why}")
        })
    }

    fn write(&self, paths: &ProgramPathPool, files: Vec<Option<Vec<u8>>>) -> Result<(), String> {
        if files.len() != paths.len() {
            return Err("lost program output grant coordinates".into());
        }
        self.with_program_files(|runtime| {
            for (path, file) in paths.iter().zip(files) {
                if let Some(bytes) = file {
                    runtime.write_staged_file(path, &bytes)?.map_err(|error| {
                        format!(
                            "program cannot create logical output `{}`: {error:?}",
                            String::from_utf8_lossy(path)
                        )
                    })?;
                }
            }
            Ok(())
        })
    }
}

fn read_input(
    runtime: &mut package_compilation::build_execution::BuildFilesystemRuntime,
    path: &[u8],
    limit: usize,
) -> Result<Vec<u8>, String> {
    use package_compilation::build_execution::BUILD_SOURCE_ROOT_IDENTITY as ROOT;
    let fd = runtime.open(ROOT, path, 0)?;
    if fd < 0 {
        return Err(format!(
            "program cannot read logical input `{}`",
            String::from_utf8_lossy(path)
        ));
    }
    let captured = (|| {
        let mut bytes = Vec::new();
        let mut chunk = [0u8; 8192];
        loop {
            // Request one byte past `limit - bytes.len()` so we detect overflow
            // cleanly instead of silently truncating at the budget boundary.
            let request_bytes = (limit - bytes.len()).saturating_add(1).min(chunk.len());
            let count =
                runtime.read(ROOT, fd, &mut chunk[..request_bytes], request_bytes as u64)?;
            let count = usize::try_from(count).map_err(|_| "program input read failed")?;
            if count == 0 {
                return Ok(bytes);
            }
            if count > limit - bytes.len() {
                return Err("program inputs exceed their grant budget".into());
            }
            bytes.extend_from_slice(chunk.get(..count).ok_or("invalid program input count")?);
        }
    })();
    if runtime.close(ROOT, fd)? < 0 {
        return Err("program input close failed".into());
    }
    captured
}

fn lookup_sorted_tail_first_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(last) = slice.last() else {
        return Err(0);
    };
    let last_index = slice.len() - 1;
    match compare(last) {
        std::cmp::Ordering::Less => return Err(slice.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match compare(&slice[0]) {
        std::cmp::Ordering::Greater => Err(0),
        std::cmp::Ordering::Equal => Ok(0),
        std::cmp::Ordering::Less => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by(compare) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}
