// Support submodule for `arguments`: parses Build and runtime Product `Network` and `ProgramLaunch` coarse trust-gate flags.
use package_compilation::build_execution::{BuildNetworkInvocation, BuildProgramInvocation};
use std::ffi::OsStr;

// Shared parser for `--run-allow ProgramLaunch`, `--run-allow CompilerInvocation`,
// and `--run-allow ProviderLoader`.
#[derive(Default)]
pub(super) struct RunProgramGrantArguments {
    pub(super) allow_program_launch: bool,
    pub(super) allow_compiler_invocation: bool,
    pub(super) allow_provider_loader: bool,
}

impl RunProgramGrantArguments {
    pub(super) fn take(
        &mut self,
        argument: &OsStr,
        arguments: &mut super::Arguments,
    ) -> Result<bool, String> {
        if argument.to_str() == Some("--run-allow") {
            let name = super::take_text(arguments, "--run-allow")?;
            match name.as_str() {
                "ProgramLaunch" => {
                    super::set_flag(&mut self.allow_program_launch, "--run-allow ProgramLaunch")?;
                    return Ok(true);
                }
                "CompilerInvocation" => {
                    super::set_flag(
                        &mut self.allow_compiler_invocation,
                        "--run-allow CompilerInvocation",
                    )?;
                    return Ok(true);
                }
                "ProviderLoader" => {
                    super::set_flag(
                        &mut self.allow_provider_loader,
                        "--run-allow ProviderLoader",
                    )?;
                    return Ok(true);
                }
                _ => return Err(format!("unsupported runtime Product service `{name}`")),
            }
        }
        Ok(false)
    }

    pub(super) fn finish(self) -> (bool, bool, bool) {
        (
            self.allow_program_launch,
            self.allow_compiler_invocation,
            self.allow_provider_loader,
        )
    }
}

#[derive(Default)]
pub(super) struct Arguments {
    allow_program_launch: bool, // Explicit `--allow ProgramLaunch` ceiling for the root Build.
    allow_network: bool,        // Explicit `--allow Network` ceiling for the root Build.
}

impl Arguments {
    pub(super) fn take(
        &mut self,
        argument: &OsStr,
        arguments: &mut super::Arguments,
    ) -> Result<bool, String> {
        if argument.to_str() == Some("--allow") {
            let name = super::take_text(arguments, "--allow")?;
            match name.as_str() {
                "ProgramLaunch" => {
                    super::set_flag(&mut self.allow_program_launch, "--allow ProgramLaunch")?
                }
                "Network" => super::set_flag(&mut self.allow_network, "--allow Network")?,
                _ => return Err(format!("unsupported root Build service `{name}`")),
            }
            return Ok(true);
        }
        Ok(false)
    }

    pub(super) fn finish(self) -> Result<(BuildProgramInvocation, BuildNetworkInvocation), String> {
        let mut programs = BuildProgramInvocation {
            allow: self.allow_program_launch,
            ..Default::default()
        };

        // Build-time `ProgramLaunch` runs child programs under a supervisor
        // mode of this same `omega` executable, so record its path up front.
        if programs.allow {
            programs.worker = Some(
                std::env::current_exe()
                    .map_err(|error| format!("cannot locate the program supervisor: {error}"))?
                    .into(),
            );
        }
        Ok((
            programs,
            if self.allow_network {
                BuildNetworkInvocation::Granted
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
    fn network_flags_reject_duplicate_and_removed_options() {
        for (flags, diagnostic) in [
            ("--allow Network --allow Network", "duplicate"),
            ("--network-peer 127.0.0.1:9", "unrecognized option"),
            (
                "--allow Network --network-max-datagram 25",
                "unrecognized option",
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
    fn program_flags_accept_coarse_ceiling_and_reject_removed_micro_flags() {
        for (flags, diagnostic) in [
            ("--allow ProgramLaunch --allow ProgramLaunch", "duplicate"),
            ("--program /tools/packer ./packer", "unrecognized option"),
            (
                "--allow ProgramLaunch --program /tools/packer ./packer",
                "unrecognized option",
            ),
            (
                "--allow ProgramLaunch --program-read a.txt",
                "unrecognized option",
            ),
            (
                "--allow ProgramLaunch --program-write out.txt",
                "unrecognized option",
            ),
            (
                "--allow ProgramLaunch --program-timeout 5000",
                "unrecognized option",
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
            ["build", "--allow", "ProgramLaunch", "build.omg"]
                .into_iter()
                .map(OsString::from),
        )
        .unwrap();
        let crate::arguments::Invocation::Compile(arguments) = parsed.0 else {
            panic!("expected compile invocation");
        };
        assert!(arguments.programs.allow);
        assert!(arguments.programs.worker.is_some());

        let run_parsed = parse(
            ["run", "--run-allow", "ProgramLaunch", "main.omg"]
                .into_iter()
                .map(OsString::from),
        )
        .unwrap();
        let crate::arguments::Invocation::Run(run_arguments) = run_parsed.0 else {
            panic!("expected run invocation");
        };
        assert!(run_arguments.run_allow_program_launch);

        for tokens in [
            vec![
                "run",
                "--run-allow",
                "ProgramLaunch",
                "--run-program",
                "/tools/omega",
                "./omega",
                "main.omg",
            ],
            vec![
                "run",
                "--run-allow",
                "ProgramLaunch",
                "--run-program-read",
                "workloads",
                "main.omg",
            ],
            vec![
                "run",
                "--run-allow",
                "ProgramLaunch",
                "--run-program-write",
                "out.txt",
                "main.omg",
            ],
            vec![
                "run",
                "--run-allow",
                "ProgramLaunch",
                "--run-program-timeout",
                "5000",
                "main.omg",
            ],
            vec![
                "run",
                "--run-allow",
                "ProgramLaunch",
                "--run-program-artifact-store",
                "/tmp/store",
                "main.omg",
            ],
        ] {
            let error = parse(tokens.into_iter().map(OsString::from)).err().unwrap();
            assert_eq!(error.exit, USAGE_ERROR_EXIT);
            assert!(
                error.message.contains("unrecognized option"),
                "expected unrecognized option in `{}`",
                error.message
            );
        }
    }
}
