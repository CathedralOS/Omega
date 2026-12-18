// Support submodule for `arguments`: parses Build and runtime Product `Network` and `ProgramLaunch` grant flags.
use package_compilation::build_execution::{
    BuildNetworkInvocation, BuildNetworkPeer, BuildProgramBinding, BuildProgramInvocation,
};
use std::ffi::OsStr;
use std::path::PathBuf;
use std::time::Duration;

#[derive(Clone, Copy)]
struct ProgramFlagSpelling {
    allow_flag: &'static str,
    allow_program_launch_label: &'static str,
    program_flag: &'static str,
    read_flag: &'static str,
    write_flag: &'static str,
    timeout_flag: &'static str,
    artifact_store_flag: Option<&'static str>,
    scope: &'static str,
}

const BUILD_PROGRAM_FLAGS: ProgramFlagSpelling = ProgramFlagSpelling {
    allow_flag: "--allow",
    allow_program_launch_label: "--allow ProgramLaunch",
    program_flag: "--program",
    read_flag: "--program-read",
    write_flag: "--program-write",
    timeout_flag: "--program-timeout",
    artifact_store_flag: None,
    scope: "root Build",
};

const RUN_PROGRAM_FLAGS: ProgramFlagSpelling = ProgramFlagSpelling {
    allow_flag: "--run-allow",
    allow_program_launch_label: "--run-allow ProgramLaunch",
    program_flag: "--run-program",
    read_flag: "--run-program-read",
    write_flag: "--run-program-write",
    timeout_flag: "--run-program-timeout",
    artifact_store_flag: Some("--run-program-artifact-store"),
    scope: "runtime Product",
};

// Shared parser for `--[run-]allow ProgramLaunch` and `--[run-]program*` flags.
#[derive(Default)]
pub(super) struct ProgramGrantArguments {
    pub(super) allow: bool, // Explicit `--[run-]allow ProgramLaunch` ceiling; required if `bindings` is non-empty.
    pub(super) bindings: Vec<BuildProgramBinding>, // In CLI order; `--[run-]program-{read,write,timeout,artifact-store}` attach to the last entry.
}

impl ProgramGrantArguments {
    fn take(
        &mut self,
        argument: &OsStr,
        arguments: &mut super::Arguments,
        flags: ProgramFlagSpelling,
    ) -> Result<bool, String> {
        let Some(token) = argument.to_str() else {
            return Ok(false);
        };
        if token == flags.allow_flag {
            let name = super::take_text(arguments, flags.allow_flag)?;
            if name == "ProgramLaunch" {
                super::set_flag(&mut self.allow, flags.allow_program_launch_label)?;
                return Ok(true);
            }
            return Err(format!("unsupported {} service `{name}`", flags.scope));
        }
        if token == flags.program_flag {
            let logical_path = super::take_text(arguments, flags.program_flag)?;
            if self
                .bindings
                .iter()
                .any(|binding| binding.logical_path == logical_path)
            {
                return Err(format!("duplicate program grant for `{logical_path}`"));
            }
            let executable = PathBuf::from(super::take_value(arguments, flags.program_flag)?);
            self.bindings
                .push(BuildProgramBinding::new(logical_path, executable)?);
            return Ok(true);
        }
        // Per-program modifiers (`--[run-]program-artifact-store`, `-read`,
        // `-write`, `-timeout`) scope to the most recently declared
        // `--[run-]program` binding so multiple bindings can coexist in one CLI.
        if flags.artifact_store_flag == Some(token) {
            let binding = self
                .bindings
                .last_mut()
                .ok_or_else(|| format!("{token} must follow a {} binding", flags.program_flag))?;
            let path = PathBuf::from(super::take_value(arguments, token)?);
            if binding.artifact_store.replace(path).is_some() {
                return Err("duplicate artifact store for one program binding".into());
            }
            return Ok(true);
        }
        if token == flags.read_flag || token == flags.write_flag || token == flags.timeout_flag {
            let binding = self
                .bindings
                .last_mut()
                .ok_or_else(|| format!("{token} must follow a {} binding", flags.program_flag))?;
            let value = super::take_text(arguments, token)?;
            if token == flags.timeout_flag {
                let milliseconds = value
                    .parse::<u64>()
                    .ok()
                    .filter(|&value| value > 0)
                    .ok_or_else(|| {
                        format!(
                            "{} requires a positive millisecond count",
                            flags.timeout_flag
                        )
                    })?;
                if binding
                    .timeout
                    .replace(Duration::from_millis(milliseconds))
                    .is_some()
                {
                    return Err("duplicate timeout for one program binding".into());
                }
            } else {
                binding.add_path(value.as_bytes(), token == flags.write_flag)?;
            }
            return Ok(true);
        }
        Ok(false)
    }

    pub(super) fn take_run(
        &mut self,
        argument: &OsStr,
        arguments: &mut super::Arguments,
    ) -> Result<bool, String> {
        self.take(argument, arguments, RUN_PROGRAM_FLAGS)
    }

    pub(super) fn finish_run(self) -> Result<RunProgramLaunchConfig, String> {
        if !self.bindings.is_empty() && !self.allow {
            return Err(
                "runtime program bindings require the `--run-allow ProgramLaunch` permission"
                    .into(),
            );
        }
        Ok(RunProgramLaunchConfig {
            allow: self.allow,
            bindings: self.bindings,
        })
    }
}

// Unpinned runtime Product `ProgramLaunch` grants parsed from `omega run`.
#[derive(Clone, Debug, Default)]
pub(crate) struct RunProgramLaunchConfig {
    pub(crate) allow: bool, // Must be true whenever `bindings` is non-empty.
    pub(crate) bindings: Vec<BuildProgramBinding>, // Resolved and pinned to executables by `pin()` before guest execution.
}

impl RunProgramLaunchConfig {
    /// Resolve and pin every runtime `--run-program` binding before execution.
    pub(crate) fn pin(self) -> Result<terminal_runtime::TerminalProgramLaunchDelegation, String> {
        if !self.allow {
            if !self.bindings.is_empty() {
                return Err(
                    "runtime program bindings require the `--run-allow ProgramLaunch` permission"
                        .into(),
                );
            }
            return Ok(terminal_runtime::TerminalProgramLaunchDelegation::Unprovided);
        }
        let mut table = terminal_runtime::RuntimeProgramLaunchTable::new();
        for binding in self.bindings {
            table.pin_with_artifact_store(
                binding.logical_path,
                &binding.executable,
                binding.read.to_vecs(),
                binding.write.to_vecs(),
                binding.timeout,
                binding.artifact_store,
            )?;
        }
        Ok(terminal_runtime::TerminalProgramLaunchDelegation::Granted(
            table,
        ))
    }
}

#[derive(Default)]
pub(super) struct Arguments {
    programs: ProgramGrantArguments,
    allow_network: bool, // Explicit `--allow Network` ceiling; required if `peer` is set.
    peer: Option<std::net::SocketAddr>, // Fixed numeric UDP destination (`--network-peer`).
    max_datagram_bytes: Option<u16>, // Per-send UDP payload cap (`--network-max-datagram`); requires `peer`.
}

impl Arguments {
    pub(super) fn take(
        &mut self,
        argument: &OsStr,
        arguments: &mut super::Arguments,
    ) -> Result<bool, String> {
        match argument.to_str() {
            Some("--allow") => {
                let name = super::take_text(arguments, "--allow")?;
                match name.as_str() {
                    "ProgramLaunch" => {
                        super::set_flag(&mut self.programs.allow, "--allow ProgramLaunch")?
                    }
                    "Network" => super::set_flag(&mut self.allow_network, "--allow Network")?,
                    _ => return Err(format!("unsupported root Build service `{name}`")),
                }
                return Ok(true);
            }
            Some("--network-peer") => {
                super::set_once(&mut self.peer, "--network-peer", || {
                    super::take_text(arguments, "--network-peer")?
                        .parse()
                        .map_err(|_| {
                            "--network-peer requires a numeric socket address with port".to_string()
                        })
                })?;
                return Ok(true);
            }
            Some("--network-max-datagram") => {
                super::set_once(
                    &mut self.max_datagram_bytes,
                    "--network-max-datagram",
                    || {
                        super::take_text(arguments, "--network-max-datagram")?
                            .parse()
                            .map_err(|_| {
                                "--network-max-datagram requires a byte count from 0 through 65507"
                                    .to_string()
                            })
                    },
                )?;
                return Ok(true);
            }
            _ => {}
        }
        self.programs.take(argument, arguments, BUILD_PROGRAM_FLAGS)
    }

    pub(super) fn finish(self) -> Result<(BuildProgramInvocation, BuildNetworkInvocation), String> {
        let mut programs = BuildProgramInvocation {
            allow: self.programs.allow,
            bindings: self.programs.bindings,
            ..Default::default()
        };
        if self.max_datagram_bytes.is_some() && self.peer.is_none() {
            return Err("--network-max-datagram requires --network-peer".into());
        }
        if self.peer.is_some() && !self.allow_network {
            return Err("--network-peer requires --allow Network".into());
        }
        let peer = self
            .peer
            .map(|address| {
                BuildNetworkPeer::new(
                    address,
                    self.max_datagram_bytes
                        .unwrap_or(BuildNetworkPeer::MAX_DATAGRAM_BYTES),
                )
            })
            .transpose()?;

        if !programs.bindings.is_empty() && !programs.allow {
            return Err(
                "program bindings require the root `--allow ProgramLaunch` permission".into(),
            );
        }
        // Build-time `ProgramLaunch` runs child programs under a supervisor
        // mode of this same `omega` executable, so record its path up front.
        if programs.allow {
            programs.worker = Some(
                std::env::current_exe()
                    .map_err(|why| format!("cannot locate the program supervisor: {why}"))?,
            );
        }
        Ok((
            programs,
            if self.allow_network {
                BuildNetworkInvocation::Granted { peer }
            } else {
                BuildNetworkInvocation::Offline
            },
        ))
    }
}

#[cfg(test)]
mod tests {
    use crate::arguments::{USAGE_ERROR_EXIT, parse};
    use std::ffi::OsString;

    #[test]
    fn network_flags_reject_ambiguous_or_incomplete_bindings() {
        for (flags, diagnostic) in [
            ("--network-peer 127.0.0.1:9", "--allow Network"),
            (
                "--allow Network --network-max-datagram 25",
                "requires --network-peer",
            ),
            (
                "--allow Network --network-peer example.org:9",
                "numeric socket address",
            ),
            ("--allow Network --network-peer 127.0.0.1:0", "nonzero port"),
            (
                "--allow Network --network-peer 127.0.0.1:9 --network-max-datagram 65508",
                "65507",
            ),
            ("--allow Network --allow Network", "duplicate"),
            (
                "--allow Network --network-peer 127.0.0.1:9 --network-peer 127.0.0.1:7",
                "duplicate",
            ),
        ] {
            let tokens = ["build"]
                .into_iter()
                .chain(flags.split_whitespace())
                .chain(["build.omg"]);
            let error = parse(tokens.map(OsString::from)).err().expect(flags);
            assert_eq!(error.exit, USAGE_ERROR_EXIT, "{flags}");
            assert!(
                error.message.contains(diagnostic),
                "{flags}: {}",
                error.message
            );
        }
    }

    #[test]
    fn program_flags_validate_logical_paths_duplicates_limits_and_ceiling() {
        for (flags, diagnostic) in [
            ("--program /tools/packer ./packer", "--allow ProgramLaunch"),
            (
                "--allow ProgramLaunch --program Packer ./packer",
                "normalized absolute path",
            ),
            (
                "--allow ProgramLaunch --program / ./packer",
                "normalized absolute path",
            ),
            (
                "--allow ProgramLaunch --program /tools/../packer ./packer",
                "normalized absolute path",
            ),
            (
                "--allow ProgramLaunch --program /tools/packer ./a --program /tools/packer ./b",
                "duplicate program grant",
            ),
            ("--allow ProgramLaunch --program-read a.txt", "must follow"),
            (
                "--allow ProgramLaunch --program /tools/packer ./a --program-timeout 0",
                "positive millisecond",
            ),
            (
                "--allow ProgramLaunch --program /tools/packer ./a --program-timeout 50 --program-timeout 100",
                "duplicate timeout",
            ),
        ] {
            let tokens = ["build"]
                .into_iter()
                .chain(flags.split_whitespace())
                .chain(["build.omg"]);
            let error = parse(tokens.map(OsString::from)).err().expect(flags);
            assert_eq!(error.exit, USAGE_ERROR_EXIT, "{flags}");
            assert!(
                error.message.contains(diagnostic),
                "{flags}: {}",
                error.message
            );
        }

        let parsed = parse(
            [
                "build",
                "--allow",
                "ProgramLaunch",
                "--program",
                "/tools/packer",
                "./packer",
                "--program-read",
                "in.bin",
                "--program-write",
                "out.bin",
                "--program-timeout",
                "5000",
                "build.omg",
            ]
            .into_iter()
            .map(OsString::from),
        )
        .unwrap();
        let crate::arguments::Invocation::Compile(arguments) = parsed.0 else {
            panic!("expected compile invocation");
        };
        assert!(arguments.programs.allow);
        assert_eq!(arguments.programs.bindings.len(), 1);
        assert_eq!(arguments.programs.bindings[0].logical_path, "/tools/packer");
        assert_eq!(
            arguments.programs.bindings[0].read.to_vecs(),
            [b"in.bin".to_vec()]
        );
        assert_eq!(
            arguments.programs.bindings[0].write.to_vecs(),
            [b"out.bin".to_vec()]
        );
        assert_eq!(
            arguments.programs.bindings[0].timeout,
            Some(std::time::Duration::from_millis(5000))
        );

        let run_parsed = parse(
            [
                "run",
                "--run-allow",
                "ProgramLaunch",
                "--run-program",
                "/tools/omega",
                "./omega",
                "--run-program-artifact-store",
                "/tmp/artifact-store",
                "main.omg",
            ]
            .into_iter()
            .map(OsString::from),
        )
        .unwrap();
        let crate::arguments::Invocation::Run(run_arguments) = run_parsed.0 else {
            panic!("expected run invocation");
        };
        assert_eq!(run_arguments.run_programs.bindings.len(), 1);
        assert_eq!(
            run_arguments.run_programs.bindings[0].artifact_store,
            Some(std::path::PathBuf::from("/tmp/artifact-store"))
        );

        for (tokens, diagnostic) in [
            (
                vec![
                    "run",
                    "--run-allow",
                    "ProgramLaunch",
                    "--run-program-artifact-store",
                    "/tmp/store",
                    "main.omg",
                ],
                "must follow a --run-program binding",
            ),
            (
                vec![
                    "run",
                    "--run-allow",
                    "ProgramLaunch",
                    "--run-program",
                    "/tools/omega",
                    "./omega",
                    "--run-program-artifact-store",
                    "/tmp/a",
                    "--run-program-artifact-store",
                    "/tmp/b",
                    "main.omg",
                ],
                "duplicate artifact store",
            ),
            (
                vec![
                    "run",
                    "--run-program",
                    "/tools/omega",
                    "./omega",
                    "--run-program-artifact-store",
                    "/tmp/a",
                    "main.omg",
                ],
                "--run-allow ProgramLaunch",
            ),
        ] {
            let error = parse(tokens.into_iter().map(OsString::from)).err().unwrap();
            assert_eq!(error.exit, USAGE_ERROR_EXIT);
            assert!(
                error.message.contains(diagnostic),
                "expected `{diagnostic}` in `{}`",
                error.message
            );
        }
    }
}
