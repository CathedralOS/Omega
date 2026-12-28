// Structured command preparation (`BoundedProcessPrepared`,
// `BoundedProcessLimits`) that seals `std::process::Command` before spawn.
//
// Callers build a `BoundedProcessPrepared` from a `Command` and limits, and
// cannot extract or replace the inner `Command` afterward. Before spawn we
// validate that all three standard streams (`stdin`, `stdout`, `stderr`) were
// explicitly set to `Null` or `Piped`, that argument count (`<= 4,096`),
// environment entry count (`<= 1,024`), and aggregate configuration bytes
// (`<= 4 MiB`) stay within fixed ceilings, and that every limit in
// `BoundedProcessLimits` is non-zero and internally consistent. On Linux we
// lower the prepared command into a `LinuxLaunchSpec` for the sealed `memfd`
// trampoline; on other Unix targets we register `pre_exec` hooks for
// `setrlimit`, ambient `CLOEXEC` closure, and explicit descriptor retention
// (`>= 3`).

#[cfg(not(target_os = "linux"))]
use crate::process_child::limits;
use std::ffi::OsStr;
use std::io;
use std::path::Path;
use std::process::{Command, Stdio};

const MAXIMUM_COMMAND_ARGUMENTS: usize = 4 * 1024;
const MAXIMUM_COMMAND_ENVIRONMENT_ENTRIES: usize = 1024;
const MAXIMUM_COMMAND_CONFIGURATION_BYTES: usize = 4 * 1024 * 1024;

#[derive(Debug)]
pub struct BoundedProcessPrepared {
    // Caller-configured command and policy.
    command: Command,
    limits: BoundedProcessLimits,
    boundary: &'static str, // Diagnostic label naming the caller boundary in validation errors.
    observe_resources: bool,
    observe_abnormal_exit: bool,
    #[cfg(target_os = "linux")]
    create_private_files: bool,
    #[cfg(target_os = "linux")]
    env_cleared: bool, // Snapshot of `Command::env_clear()` captured at construction time.
    private_root: Option<crate::private_root::Setup>,

    // Explicit stream dispositions and retained descriptors validated before spawn.
    stdin: Option<BoundedStandardStreamDisposition>,
    stdout: Option<BoundedStandardStreamDisposition>,
    stderr: Option<BoundedStandardStreamDisposition>,
    #[cfg(target_os = "linux")]
    retained_descriptors: Vec<(std::os::fd::RawFd, std::os::fd::OwnedFd)>, // `(target_fd, owned_fd)` with `target_fd >= 3`.
    #[cfg(all(unix, not(target_os = "linux")))]
    retained_descriptors: Vec<std::os::fd::RawFd>, // Parent descriptors (>= 3) kept open across exec.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BoundedStandardStreamDisposition {
    Null,
    Piped,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundedProcessLimits {
    pub cpu_seconds: u64,            // Must be > 0.
    pub address_space_bytes: u64,    // Must be > 0; enforced via `RLIMIT_AS` on Linux.
    pub file_size_bytes: u64,        // Must be > 0; enforced via `RLIMIT_FSIZE` on Unix.
    pub open_files: u64,             // Must be >= 3 so stdin, stdout, and stderr can remain open.
    pub active_processes: u64, // Must be > 0; enforced via Windows Job Object active-process limit.
    pub process_memory_bytes: u64, // Must be > 0.
    pub aggregate_memory_bytes: u64, // Must be >= `process_memory_bytes`.
}

impl BoundedProcessLimits {
    pub const fn new(
        cpu_seconds: u64,
        address_space_bytes: u64,
        file_size_bytes: u64,
        open_files: u64,
        active_processes: u64,
        process_memory_bytes: u64,
        aggregate_memory_bytes: u64,
    ) -> Self {
        Self {
            cpu_seconds,
            address_space_bytes,
            file_size_bytes,
            open_files,
            active_processes,
            process_memory_bytes,
            aggregate_memory_bytes,
        }
    }
}

macro_rules! standard_stream_disposition {
    ($stream:ident, $null:ident, $piped:ident) => {
        pub fn $null(&mut self) -> &mut Self {
            self.command.$stream(Stdio::null());
            self.$stream = Some(BoundedStandardStreamDisposition::Null);
            self
        }

        pub fn $piped(&mut self) -> &mut Self {
            self.command.$stream(Stdio::piped());
            self.$stream = Some(BoundedStandardStreamDisposition::Piped);
            self
        }
    };
}

impl BoundedProcessPrepared {
    #[cfg_attr(target_os = "linux", allow(unused_mut))]
    pub fn new(
        mut command: Command,
        limits: BoundedProcessLimits,
        boundary: &'static str,
    ) -> io::Result<Self> {
        validate_limits(limits)?;
        #[cfg(target_os = "linux")]
        let environment_cleared = is_environment_cleared(&command);
        #[cfg(not(target_os = "linux"))]
        limits::configure_child_resource_limits(&mut command, limits)?;
        Ok(Self {
            command,
            limits,
            boundary,
            observe_resources: false,
            observe_abnormal_exit: false,
            #[cfg(target_os = "linux")]
            create_private_files: false,
            #[cfg(target_os = "linux")]
            env_cleared: environment_cleared,
            private_root: None,
            stdin: None,
            stdout: None,
            stderr: None,
            #[cfg(unix)]
            retained_descriptors: Vec::new(),
        })
    }

    pub fn env(&mut self, key: impl AsRef<OsStr>, value: impl AsRef<OsStr>) -> &mut Self {
        self.command.env(key, value);
        self
    }

    pub fn arg(&mut self, argument: impl AsRef<OsStr>) -> &mut Self {
        self.command.arg(argument);
        self
    }

    pub fn args<I, S>(&mut self, arguments: I) -> &mut Self
    where
        I: IntoIterator<Item = S>,
        S: AsRef<OsStr>,
    {
        self.command.args(arguments);
        self
    }

    standard_stream_disposition!(stdin, stdin_null, stdin_piped);
    standard_stream_disposition!(stdout, stdout_null, stdout_piped);
    standard_stream_disposition!(stderr, stderr_null, stderr_piped);
    #[cfg(unix)]
    pub fn retain_descriptor(
        &mut self,
        descriptor: std::os::fd::OwnedFd,
    ) -> io::Result<std::os::fd::RawFd> {
        use std::os::fd::AsRawFd;
        let raw = descriptor.as_raw_fd();
        if raw < 3 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "retained private descriptors must be separate from standard streams",
            ));
        }
        #[cfg(target_os = "linux")]
        {
            self.retained_descriptors.push((raw, descriptor));
        }
        #[cfg(all(unix, not(target_os = "linux")))]
        {
            use std::os::unix::process::CommandExt;
            self.retained_descriptors.push(raw);
            // SAFETY: the pre_exec closure only borrows `descriptor` to keep its
            // OwnedFd alive inside Command until fork/exec completes.
            unsafe {
                self.command.pre_exec(move || {
                    let _keep_alive = &descriptor;
                    Ok(())
                });
            }
        }
        Ok(raw)
    }

    /// Make every file and directory the child creates private to its user,
    /// whatever umask the parent inherited. A resolver writing into a cache
    /// whose custody check refuses group- or world-writable entries needs
    /// this: under the common umask 002 its children would otherwise create
    /// entries the next check refuses.
    pub fn create_private_files(&mut self) -> &mut Self {
        #[cfg(target_os = "linux")]
        {
            self.create_private_files = true;
        }
        #[cfg(all(unix, not(target_os = "linux")))]
        {
            use std::os::unix::process::CommandExt;
            // SAFETY: the pre-exec closure makes one async-signal-safe
            // `umask` call and captures nothing.
            unsafe {
                self.command.pre_exec(|| {
                    libc::umask(0o077);
                    Ok(())
                });
            }
        }
        self
    }

    pub fn get_program(&self) -> &OsStr {
        self.command.get_program()
    }

    pub fn get_args(&self) -> impl Iterator<Item = &OsStr> {
        self.command.get_args()
    }

    pub fn get_envs(&self) -> impl Iterator<Item = (&OsStr, Option<&OsStr>)> {
        self.command.get_envs()
    }

    pub fn get_current_dir(&self) -> Option<&Path> {
        self.command.get_current_dir()
    }

    pub const fn limits(&self) -> BoundedProcessLimits {
        self.limits
    }

    pub fn observe_resources(&mut self) -> &mut Self {
        self.observe_resources = true;
        self
    }

    pub(crate) const fn should_observe_resources(&self) -> bool {
        self.observe_resources
    }

    /// Observe OS-reported abnormal termination (unhandled exceptions on
    /// Windows) rather than inferring crashes from exit status values.
    pub fn observe_abnormal_exit(&mut self) -> &mut Self {
        self.observe_abnormal_exit = true;
        self
    }

    pub(crate) const fn should_observe_abnormal_exit(&self) -> bool {
        self.observe_abnormal_exit
    }

    /// Install a fresh filesystem for this invocation. The caller owns the
    /// scratch directory until process cleanup and may then read the declared
    /// outputs through the returned capture.
    pub fn use_private_filesystem(
        &mut self,
        scratch: &Path,
        files: crate::PrivateFilesystemFiles,
        purpose: crate::PrivateFilesystemPurpose,
    ) -> io::Result<crate::PrivateFilesystemOutputs> {
        let (setup, capture) = crate::private_root::Setup::new(scratch, files, purpose)?;
        self.private_root = Some(setup);
        Ok(capture)
    }

    #[cfg(target_os = "linux")]
    pub(crate) fn into_linux_launch_spec(
        self,
    ) -> io::Result<crate::process_child::linux_spawn::LinuxLaunchSpec> {
        use crate::process_child::limits;
        use crate::process_child::linux_spawn::{LinuxLaunchSpec, LinuxStreamDisposition};

        self.validate()?;
        if self.private_root.is_some() && !self.retained_descriptors.is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "a retained descriptor has no grant in the private test filesystem",
            ));
        }

        let to_disposition =
            |disposition: Option<BoundedStandardStreamDisposition>| match disposition {
                Some(BoundedStandardStreamDisposition::Null) => LinuxStreamDisposition::Null,
                Some(BoundedStandardStreamDisposition::Piped) => LinuxStreamDisposition::Piped,
                None => unreachable!("validated standard streams"),
            };

        let private_root = self
            .private_root
            .map(|setup| crate::private_root::prepare_linux(self.command.get_program(), setup))
            .transpose()?;

        let arguments = self
            .command
            .get_args()
            .map(|argument| argument.to_os_string())
            .collect::<Vec<_>>();
        let environment_entries = self
            .command
            .get_envs()
            .map(|(name, value)| (name.to_os_string(), value.map(|value| value.to_os_string())))
            .collect::<Vec<_>>();

        LinuxLaunchSpec::build(
            self.command.get_program(),
            arguments,
            environment_entries,
            self.env_cleared,
            self.command.get_current_dir(),
            to_disposition(self.stdin),
            to_disposition(self.stdout),
            to_disposition(self.stderr),
            self.create_private_files,
            limits::linux_rlimits(self.limits),
            self.retained_descriptors,
            private_root,
        )
    }

    #[cfg(not(target_os = "linux"))]
    pub(crate) fn into_command(self) -> io::Result<(Command, BoundedProcessLimits)> {
        self.validate()?;
        let mut command = self.command;
        #[cfg(unix)]
        {
            use crate::process_child::descriptors;
            if self.private_root.is_some() && !self.retained_descriptors.is_empty() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "a retained descriptor has no grant in the private test filesystem",
                ));
            }
            descriptors::mark_ambient_close_on_exec(&mut command)?;
            descriptors::retain_descriptors(&mut command, self.retained_descriptors)?;
        }
        if let Some(scratch) = self.private_root {
            crate::private_root::install(&mut command, scratch)?;
        }
        Ok((command, self.limits))
    }

    fn validate(&self) -> io::Result<()> {
        if !matches!(
            (self.stdin, self.stdout, self.stderr),
            (Some(_), Some(_), Some(_))
        ) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "{} standard streams must each be explicitly null or piped",
                    self.boundary
                ),
            ));
        }

        let mut configuration_bytes = charge_bytes(
            0,
            os_str_bytes(self.command.get_program(), self.boundary)?,
            self.boundary,
        )?;
        let mut argument_count = 0usize;
        for argument in self.command.get_args() {
            argument_count += 1;
            if argument_count > MAXIMUM_COMMAND_ARGUMENTS {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!(
                        "{} command exceeds its argument-count ceiling",
                        self.boundary
                    ),
                ));
            }
            configuration_bytes = charge_bytes(
                configuration_bytes,
                os_str_bytes(argument, self.boundary)?,
                self.boundary,
            )?;
        }
        let mut environment_entry_count = 0usize;
        for (name, value) in self.command.get_envs() {
            environment_entry_count += 1;
            if environment_entry_count > MAXIMUM_COMMAND_ENVIRONMENT_ENTRIES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!(
                        "{} command exceeds its environment-entry ceiling",
                        self.boundary
                    ),
                ));
            }
            validate_environment_variable_name(name, self.boundary)?;
            configuration_bytes = charge_bytes(
                configuration_bytes,
                os_str_bytes(name, self.boundary)?,
                self.boundary,
            )?;
            if let Some(value) = value {
                validate_environment_variable_value(value, self.boundary)?;
                configuration_bytes = charge_bytes(
                    configuration_bytes,
                    os_str_bytes(value, self.boundary)?,
                    self.boundary,
                )?;
            }
        }
        if let Some(directory) = self.command.get_current_dir() {
            let _ = charge_bytes(
                configuration_bytes,
                os_str_bytes(directory.as_os_str(), self.boundary)?,
                self.boundary,
            )?;
        }
        Ok(())
    }
}

// @Hack @Volatile: `std::process::Command` exposes `get_envs()` but has no
// getter for whether `env_clear()` was called. Because the Linux trampoline
// constructs `envp` directly instead of calling `Command::spawn()`, we probe
// `Command`'s `Debug` prefix (`"env -i "` or `"cd ... && env -i "`) with a
// short-circuiting `fmt::Write` matcher that aborts on the first mismatch or
// full prefix match without formatting the rest of the command.
#[cfg(target_os = "linux")]
fn is_environment_cleared(command: &Command) -> bool {
    use std::fmt::{self, Write as _};

    struct PrefixMatcher<'a> {
        expected: &'a [u8],
        matched_bytes: usize,
        mismatch: bool,
    }

    impl fmt::Write for PrefixMatcher<'_> {
        fn write_str(&mut self, fragment: &str) -> fmt::Result {
            for &byte in fragment.as_bytes() {
                if self.matched_bytes == self.expected.len() {
                    return Err(fmt::Error);
                }
                if byte != self.expected[self.matched_bytes] {
                    self.mismatch = true;
                    return Err(fmt::Error);
                }
                self.matched_bytes += 1;
            }
            if self.matched_bytes == self.expected.len() {
                return Err(fmt::Error);
            }
            Ok(())
        }
    }

    if let Some(directory) = command.get_current_dir() {
        let mut expected_prefix = String::new();
        let _ = write!(&mut expected_prefix, "cd {directory:?} && env -i ");
        let mut matcher = PrefixMatcher {
            expected: expected_prefix.as_bytes(),
            matched_bytes: 0,
            mismatch: false,
        };
        let _ = write!(&mut matcher, "{command:?}");
        !matcher.mismatch && matcher.matched_bytes == matcher.expected.len()
    } else {
        let mut matcher = PrefixMatcher {
            expected: b"env -i ",
            matched_bytes: 0,
            mismatch: false,
        };
        let _ = write!(&mut matcher, "{command:?}");
        !matcher.mismatch && matcher.matched_bytes == matcher.expected.len()
    }
}

fn charge_bytes(observed: usize, additional: usize, boundary: &str) -> io::Result<usize> {
    let observed = observed.checked_add(additional).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{boundary} command configuration byte count overflowed"),
        )
    })?;
    if observed > MAXIMUM_COMMAND_CONFIGURATION_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{boundary} command exceeds its configuration-byte ceiling"),
        ));
    }
    Ok(observed)
}

fn validate_limits(limits: BoundedProcessLimits) -> io::Result<()> {
    if limits.cpu_seconds == 0
        || limits.address_space_bytes == 0
        || limits.file_size_bytes == 0
        || limits.open_files < 3
        || limits.active_processes == 0
        || limits.process_memory_bytes == 0
        || limits.aggregate_memory_bytes < limits.process_memory_bytes
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "bounded process limits are internally inconsistent",
        ));
    }
    Ok(())
}

fn validate_environment_variable_name(name: &OsStr, boundary: &str) -> io::Result<()> {
    #[cfg(unix)]
    let invalid = {
        use std::os::unix::ffi::OsStrExt;
        let bytes = name.as_bytes();
        bytes.is_empty() || bytes.contains(&b'=') || bytes.contains(&0)
    };
    #[cfg(windows)]
    let invalid = {
        use std::os::windows::ffi::OsStrExt;
        let mut units = name.encode_wide().peekable();
        units.peek().is_none() || units.any(|unit| unit == u16::from(b'=') || unit == 0)
    };
    #[cfg(not(any(unix, windows)))]
    let invalid = {
        let text = name.to_string_lossy();
        text.is_empty() || text.contains('=') || text.contains('\0')
    };
    if invalid {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!(
                "{boundary} environment variable name must be non-empty and exclude '=' and NUL"
            ),
        ));
    }
    Ok(())
}

fn validate_environment_variable_value(value: &OsStr, boundary: &str) -> io::Result<()> {
    #[cfg(unix)]
    let has_nul = {
        use std::os::unix::ffi::OsStrExt;
        value.as_bytes().contains(&0)
    };
    #[cfg(windows)]
    let has_nul = {
        use std::os::windows::ffi::OsStrExt;
        value.encode_wide().any(|unit| unit == 0)
    };
    #[cfg(not(any(unix, windows)))]
    let has_nul = value.to_string_lossy().contains('\0');
    if has_nul {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{boundary} environment variable value must not contain NUL"),
        ));
    }
    Ok(())
}

fn os_str_bytes(value: &OsStr, _boundary: &str) -> io::Result<usize> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        Ok(value.as_bytes().len())
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStrExt;
        value.encode_wide().count().checked_mul(2).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("{_boundary} command string byte count overflowed"),
            )
        })
    }
    #[cfg(not(any(unix, windows)))]
    {
        Ok(value.to_string_lossy().len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
    #[test]
    fn prefix_matcher_detects_env_clear_with_and_without_current_dir() {
        let mut plain = Command::new("/bin/true");
        plain.arg("alpha").env("KEY", "VALUE");
        assert!(!is_environment_cleared(&plain));

        let mut cleared = Command::new("/bin/true");
        cleared.env_clear().arg("alpha").env("KEY", "VALUE");
        assert!(is_environment_cleared(&cleared));

        let mut plain_in_directory = Command::new("/bin/true");
        plain_in_directory.current_dir("/tmp").arg("alpha");
        assert!(!is_environment_cleared(&plain_in_directory));

        let mut cleared_in_directory = Command::new("/bin/true");
        cleared_in_directory
            .current_dir("/tmp")
            .env_clear()
            .arg("alpha");
        assert!(is_environment_cleared(&cleared_in_directory));
    }

    #[test]
    fn validate_limits_rejects_zero_or_inconsistent_memory_ceilings() {
        let valid = BoundedProcessLimits::new(10, 64 << 20, 1 << 20, 16, 4, 32 << 20, 64 << 20);
        assert!(validate_limits(valid).is_ok());

        let invalid_open_files = BoundedProcessLimits {
            open_files: 2,
            ..valid
        };
        assert!(validate_limits(invalid_open_files).is_err());

        let invalid_aggregate = BoundedProcessLimits {
            aggregate_memory_bytes: valid.process_memory_bytes - 1,
            ..valid
        };
        assert!(validate_limits(invalid_aggregate).is_err());
    }

    #[test]
    fn validate_rejects_malformed_environment_entries_and_accepts_equals_in_values() {
        let limits = BoundedProcessLimits::new(10, 64 << 20, 1 << 20, 16, 4, 32 << 20, 64 << 20);
        let prepare = |configure: &dyn Fn(&mut Command)| -> io::Result<()> {
            let mut command = Command::new("/bin/true");
            configure(&mut command);
            let mut prepared = BoundedProcessPrepared::new(command, limits, "test")?;
            prepared.stdin_null().stdout_null().stderr_null();
            prepared.validate()
        };

        assert!(
            prepare(&|command| {
                command.env("VALID_KEY", "a=b=c").env("EMPTY_VALUE", "");
            })
            .is_ok()
        );

        for bad_name in ["", "BAD=NAME", "NUL\0NAME"] {
            let error = prepare(&|command| {
                command.env(bad_name, "value");
            })
            .expect_err("malformed environment variable name must be rejected");
            assert_eq!(error.kind(), io::ErrorKind::InvalidInput);

            let remove_error = prepare(&|command| {
                command.env_remove(bad_name);
            })
            .expect_err("malformed environment variable removal name must be rejected");
            assert_eq!(remove_error.kind(), io::ErrorKind::InvalidInput);
        }

        let value_error = prepare(&|command| {
            command.env("GOOD_KEY", "bad\0value");
        })
        .expect_err("environment variable value containing NUL must be rejected");
        assert_eq!(value_error.kind(), io::ErrorKind::InvalidInput);
    }
}
