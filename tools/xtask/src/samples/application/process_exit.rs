/*
Support module for `samples::application`: recovers the full signed native exit
status before `wait(2)` truncates it to 8 bits, using `strace` (and `strace -k`
mapped through ELF64 `PT_LOAD` headers for libc exits) on Linux and delegating
to `darwin_exit` on macOS.
*/

use crate::execution;
use std::ops::Range;
use std::path::Path;
use std::process::{Command, Output, Stdio};
use std::sync::OnceLock;

pub(in crate::samples) enum ExitEvidence {
    Explicit(i32),
    #[cfg(target_os = "macos")]
    SignedZero,
}

// @Volatile: Must stay in sync with the exit-site record prefixes emitted by the native build report.
const SITE_PREFIXES: &[&str] = &["linux-exit-site ", "linux-x64-exit-site "];
const RETURN_PREFIXES: &[&str] = &["linux-exit-return ", "linux-x64-exit-return "];

// Where the published image can end the process: its inline exit system calls,
// and the return addresses of foreign exit calls (a dynamically linked program
// exits inside libc, below one of those calls).
struct ExitSites {
    inline: Vec<Range<u64>>, // Virtual address ranges covering inline `syscall`/`svc #0` exit instructions.
    foreign_returns: Vec<u64>, // Virtual return addresses immediately after foreign exit calls in the image.
    loads: Vec<LoadSegment>, // ELF64 `PT_LOAD` segments used to map strace file offsets back to virtual addresses.
}

// One `PT_LOAD` program header: file bytes `offset..offset + size` appear at
// `address`. `strace -k` reports stack frames as file offsets of the mapped file.
#[derive(Clone, Copy)]
struct LoadSegment {
    offset: u64,  // `p_offset` in the ELF file.
    address: u64, // `p_vaddr` where this segment is mapped.
    size: u64,    // `p_filesz` (file-backed byte length).
}

/// Why this host could not attribute a possible process exit. The comparison
/// stays unavailable; the reason names the missing host capability.
pub(super) const UNTRACEABLE_FOREIGN_EXIT: &str = "this host's strace cannot print stack traces (-k), so an exit inside libc cannot be attributed to the program's foreign exit call; install a strace built with libdw or libunwind";

pub(super) fn run(
    artifact: &Path,
    scratch: &Path,
    stdin: Stdio,
    evidence: &Path,
    report: &super::native_report::Publication,
    fixture: Option<&crate::samples::foreign_fixture::Fixture>,
) -> Result<(Output, Option<ExitEvidence>, Option<&'static str>), String> {
    #[cfg(target_os = "macos")]
    if report.process_exit == "possible" {
        return super::super::darwin_exit::run(artifact, scratch, stdin, evidence, fixture)
            .map(|(output, evidence)| (output, evidence, None));
    }
    let address = |s: &str| u64::from_str_radix(s.strip_prefix("0x")?, 16).ok();
    let mut sites = ExitSites {
        inline: Vec::new(),
        foreign_returns: Vec::new(),
        loads: Vec::new(),
    };
    for line in report.records.lines() {
        if let Some(line) = SITE_PREFIXES
            .iter()
            .find_map(|prefix| line.strip_prefix(prefix))
        {
            let (start, end) = line.split_once("..").ok_or("invalid process exit site")?;
            let start = address(start).ok_or("invalid process exit start address")?;
            let end = address(end).ok_or("invalid process exit end address")?;
            if start >= end {
                return Err("empty process exit site".into());
            }
            sites.inline.push(start..end);
        } else if let Some(line) = RETURN_PREFIXES
            .iter()
            .find_map(|prefix| line.strip_prefix(prefix))
        {
            let at = address(line).ok_or("invalid process exit return address")?;
            sites.foreign_returns.push(at);
        }
    }
    if !sites.foreign_returns.is_empty() {
        let bytes = execution::read_bounded(artifact)?;
        sites.loads = load_segments(&bytes)
            .ok_or("published executable has no readable ELF64 program headers")?;
    }
    let is_supported_linux = cfg!(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ));
    let trace_foreign_returns =
        is_supported_linux && !sites.foreign_returns.is_empty() && can_trace_stack(evidence);
    let limitation = (is_supported_linux
        && sites.inline.is_empty()
        && !sites.foreign_returns.is_empty()
        && !trace_foreign_returns)
        .then_some(UNTRACEABLE_FOREIGN_EXIT);
    if !is_supported_linux
        || (sites.inline.is_empty() && !trace_foreign_returns)
        || !can_trace(evidence)
    {
        let mut command = Command::new(artifact);
        if let Some(fixture) = fixture {
            fixture.configure_loader(&mut command)?;
        }
        return execution::output(
            command.current_dir(scratch).stdin(stdin),
            evidence,
            "run-native",
        )
        .map(|output| (output, None, limitation));
    }
    let trace = evidence.join("native-process.trace");
    let mut strace = Command::new("strace");
    if let Some(fixture) = fixture {
        fixture.configure_loader(&mut strace)?;
    }
    if trace_foreign_returns {
        // The exit system call happens inside libc; its stack shows which
        // program call reached it.
        strace.arg("-k");
    }
    let output = execution::output(
        strace
            .args([
                "-f",
                "-q",
                "-i",
                "-e",
                "trace=%process",
                "-e",
                "raw=execve,execveat",
                "-o",
            ])
            .arg(&trace)
            .arg("--")
            .arg(artifact)
            .current_dir(scratch)
            .stdin(stdin),
        evidence,
        "run-native",
    )?;
    let bytes = execution::read_bounded(&trace)?;
    let trace = std::str::from_utf8(&bytes).map_err(|err| err.to_string())?;
    let code = observed_exit(trace, &sites, artifact, output.status.code())?;
    Ok((output, code.map(ExitEvidence::Explicit), None))
}

/// Read the `PT_LOAD` program headers of a little-endian ELF64 executable.
fn load_segments(bytes: &[u8]) -> Option<Vec<LoadSegment>> {
    let word = |at: usize, width: usize| -> Option<u64> {
        let mut value = [0u8; 8];
        value[..width].copy_from_slice(bytes.get(at..at.checked_add(width)?)?);
        Some(u64::from_le_bytes(value))
    };
    if bytes.get(..6)? != b"\x7fELF\x02\x01" {
        return None;
    }
    let table = usize::try_from(word(0x20, 8)?).ok()?;
    let entry = usize::try_from(word(0x36, 2)?).ok()?;
    let count = usize::try_from(word(0x38, 2)?).ok()?;
    if entry < 0x38 {
        return None;
    }
    let mut loads = Vec::new();
    for index in 0..count {
        let header = table.checked_add(index.checked_mul(entry)?)?;
        const PT_LOAD: u64 = 1;
        if word(header, 4)? == PT_LOAD {
            loads.push(LoadSegment {
                offset: word(header + 8, 8)?,
                address: word(header + 16, 8)?,
                size: word(header + 32, 8)?,
            });
        }
    }
    Some(loads)
}

/// Whether the first program frame of an exit system call's stack returns to
/// a foreign exit call, with only libc frames above it. Anything else, such
/// as a unit return passing through `__libc_start_main`, is not attributed.
fn foreign_exit_frames(frames: &[&str], sites: &ExitSites, artifact: &Path) -> bool {
    for frame in frames {
        let Some((place, offset)) = frame.rsplit_once(" [0x") else {
            return false;
        };
        let Some(offset) = offset
            .strip_suffix(']')
            .and_then(|hex| u64::from_str_radix(hex, 16).ok())
        else {
            return false;
        };
        let Some((file, _symbol)) = place.rsplit_once('(') else {
            return false;
        };
        if Path::new(file) == artifact {
            return sites
                .loads
                .iter()
                .find(|load| offset >= load.offset && offset - load.offset < load.size)
                .and_then(|load| load.address.checked_add(offset - load.offset))
                .is_some_and(|address| sites.foreign_returns.contains(&address));
        }
        if !file.ends_with("/libc.so.6") {
            return false;
        }
    }
    false
}

fn can_trace(evidence: &Path) -> bool {
    static AVAILABLE: OnceLock<bool> = OnceLock::new();
    *AVAILABLE.get_or_init(|| {
        execution::run_with_timeout(
            Command::new("strace")
                .args([
                    "-qq",
                    "-e",
                    "trace=none",
                    "-o",
                    "/dev/null",
                    "--",
                    "/bin/true",
                ])
                .stdin(Stdio::null()),
            evidence,
            "probe-strace",
            std::time::Duration::from_secs(10),
        )
        .is_ok_and(|status| status.success())
    })
}

fn can_trace_stack(evidence: &Path) -> bool {
    static AVAILABLE: OnceLock<bool> = OnceLock::new();
    *AVAILABLE.get_or_init(|| {
        execution::run_with_timeout(
            Command::new("strace")
                .args([
                    "-qq",
                    "-k",
                    "-e",
                    "trace=none",
                    "-o",
                    "/dev/null",
                    "--",
                    "/bin/true",
                ])
                .stdin(Stdio::null()),
            evidence,
            "probe-strace-stack",
            std::time::Duration::from_secs(10),
        )
        .is_ok_and(|status| status.success())
    })
}

/// Only attribute a single execution of the published image. A later exec
/// can reuse the same addresses. A different thread or child can exit with a
/// different status. Their traces remain available for manual inspection.
fn observed_exit(
    trace: &str,
    sites: &ExitSites,
    artifact: &Path,
    wait_code: Option<i32>,
) -> Result<Option<i32>, String> {
    fn event(line: &str) -> Option<(&str, &str, &str)> {
        let (pid, rest) = line.split_once(' ')?;
        let (ip, call) = rest.trim_start().strip_prefix('[')?.split_once("] ")?;
        Some((pid, ip, call))
    }
    // `strace -k` prints each system call's stack frames (lines starting
    // with " > ") after it, and after an interleaved "+++ exited" line for
    // the final call. Frames belong to the latest system call.
    let mut events: Vec<(&str, Vec<&str>)> = Vec::new();
    let mut latest_call: Option<usize> = None;
    for line in trace.lines() {
        if let Some(frame) = line.strip_prefix(" > ") {
            let at = latest_call.ok_or("strace stack frame without a system call")?;
            events[at].1.push(frame);
            continue;
        }
        if !line.contains("] +++ ") {
            latest_call = Some(events.len());
        }
        events.push((line, Vec::new()));
    }
    let mut lines = events.iter().map(|(line, _)| *line);
    let (pid, _, launch) = lines
        .next()
        .and_then(event)
        .ok_or("missing native launch in strace")?;
    if !launch.starts_with("execve(") || !launch.ends_with("= 0") {
        return Err("strace did not observe the published native program starting".into());
    }
    let (Some(call), Some(end), None) = (
        lines.next().and_then(event),
        lines.next().and_then(event),
        lines.next(),
    ) else {
        return Ok(None);
    };
    let Some(wait_code) = wait_code else {
        return Ok(None);
    };
    if call.0 != pid || end.0 != pid || end.2 != format!("+++ exited with {wait_code} +++") {
        return Ok(None);
    }
    let Some((argument, result)) = call
        .2
        .strip_prefix("exit_group(")
        .and_then(|s| s.split_once(')'))
    else {
        return Ok(None);
    };
    let ip =
        u64::from_str_radix(call.1, 16).map_err(|_| "invalid native exit instruction address")?;
    // strace reports the instruction pointer after the syscall (x86-64 `syscall`
    // or aarch64 `svc #0`).
    let inline = ip
        .checked_sub(1)
        .is_some_and(|byte| sites.inline.iter().any(|site| site.contains(&byte)));
    let foreign = || foreign_exit_frames(&events[1].1, sites, artifact);
    if result.trim() != "= ?" || !(inline || foreign()) {
        return Ok(None);
    }
    let code = argument
        .parse::<i32>()
        .map_err(|_| "invalid native exit_group argument")?;
    if code & 255 != wait_code {
        return Err("native exit_group argument disagrees with wait status".into());
    }
    Ok(Some(code))
}

#[cfg(test)]
mod tests {
    use super::*;

    const PROGRAM: &str = "/run/sample/native-build/omega-program";

    fn inline_sites() -> ExitSites {
        ExitSites {
            inline: vec![0x401780..0x401790, 0x402800..0x402810],
            foreign_returns: Vec::new(),
            loads: Vec::new(),
        }
    }

    #[test]
    fn only_an_exit_from_the_published_site_supplies_the_full_signed_status() {
        let sites = inline_sites();
        let observed_exit = |trace: &str, sites: &ExitSites, wait| {
            observed_exit(trace, sites, Path::new(PROGRAM), wait)
        };
        let launch = "57 [00007fc234567890] execve(0x1234, 0x2000, 0x3000) = 0\n";
        for code in [-1i32, 0, 70, 326] {
            let wait = code & 255;
            let finish = format!("57 [????????????????] +++ exited with {wait} +++\n");
            let syscall = format!("57 [000000000040178f] exit_group({code}) = ?\n");
            let trace = format!("{launch}{syscall}{finish}");
            assert_eq!(
                observed_exit(&trace, &sites, Some(wait)).unwrap(),
                Some(code)
            );
            assert!(
                observed_exit(&trace, &sites, Some(wait ^ 1))
                    .unwrap()
                    .is_none()
            );
            let elsewhere = trace.replace("40178f", "4023d5");
            assert!(
                observed_exit(&elsewhere, &sites, Some(wait))
                    .unwrap()
                    .is_none()
            );
            let replaced = format!("{launch}{trace}");
            assert!(
                observed_exit(&replaced, &sites, Some(wait))
                    .unwrap()
                    .is_none()
            );
            let child = trace.replace("57 [000000000040178f]", "58 [000000000040178f]");
            assert!(observed_exit(&child, &sites, Some(wait)).unwrap().is_none());
        }
        assert!(observed_exit("", &sites, Some(1)).is_err());
    }

    /// A dynamically linked program exits inside libc. Its status counts only
    /// when the stack runs from libc straight back to a reported foreign exit
    /// call; a unit return through `__libc_start_main` does not count.
    #[test]
    fn a_libc_exit_counts_only_below_a_reported_foreign_exit_call() {
        let sites = ExitSites {
            inline: Vec::new(),
            foreign_returns: vec![0x4120e9],
            loads: vec![
                LoadSegment {
                    offset: 0,
                    address: 0x400000,
                    size: 0x280,
                },
                LoadSegment {
                    offset: 0x10000,
                    address: 0x410000,
                    size: 0x3bae0,
                },
            ],
        };
        let trace = |caller: &str| {
            let lines = [
                format!("9 [00007a0fa94eeffb] execve(\"{PROGRAM}\", [\"x\"], 0x7ffc) = 0"),
                " > /usr/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2(_dl_mcount+0x1590) [0x1f530]"
                    .into(),
                "9 [00007d9a314ee2dd] exit_group(326) = ?".into(),
                "9 [????????????????] +++ exited with 70 +++".into(),
                " > /usr/lib/x86_64-linux-gnu/libc.so.6(_exit+0x1d) [0xee2dd]".into(),
                " > /usr/lib/x86_64-linux-gnu/libc.so.6(exit+0x1e) [0x47bbe]".into(),
                format!(" > {caller}"),
            ];
            lines.join("\n") + "\n"
        };
        let program = Path::new(PROGRAM);
        let attributed = trace(&format!("{PROGRAM}(+0x0) [0x120e9]"));
        assert_eq!(
            observed_exit(&attributed, &sites, program, Some(70)).unwrap(),
            Some(326)
        );
        for caller in [
            format!("{PROGRAM}(+0x0) [0x120f0]"),
            "/usr/lib/x86_64-linux-gnu/libc.so.6(__libc_start_main+0x8b) [0x2a28b]".to_owned(),
            "/usr/lib/libother.so(+0x10) [0x120e9]".to_owned(),
        ] {
            assert!(
                observed_exit(&trace(&caller), &sites, program, Some(70))
                    .unwrap()
                    .is_none()
            );
        }
        let elsewhere = Path::new("/run/other/omega-program");
        assert!(
            observed_exit(&attributed, &sites, elsewhere, Some(70))
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn aarch64_svc_exit_site_supplies_the_full_signed_status() {
        let sites = ExitSites {
            inline: vec![0x40010c..0x400118, 0x400200..0x40020c],
            foreign_returns: Vec::new(),
            loads: Vec::new(),
        };
        let trace = concat!(
            "42 [0000eb5fbc44dccc] execve(0xfffff105a368, 0xfffff105b990, 0xfffff105b9a0) = 0\n",
            "42 [0000000000400118] exit_group(326)       = ?\n",
            "42 [????????????????] +++ exited with 70 +++\n",
        );
        assert_eq!(
            observed_exit(trace, &sites, Path::new(PROGRAM), Some(70)).unwrap(),
            Some(326)
        );
    }

    #[test]
    fn load_segments_read_elf64_program_headers() {
        let mut image = vec![0u8; 0x40 + 2 * 0x38];
        image[..6].copy_from_slice(b"\x7fELF\x02\x01");
        image[0x20..0x28].copy_from_slice(&0x40u64.to_le_bytes());
        image[0x36..0x38].copy_from_slice(&0x38u16.to_le_bytes());
        image[0x38..0x3a].copy_from_slice(&2u16.to_le_bytes());
        for (index, kind, offset, address, size) in [
            (0usize, 1u32, 0x10000u64, 0x410000u64, 0x3bae0u64),
            (1, 6, 0x40, 0x400040, 0x70),
        ] {
            let header = 0x40 + index * 0x38;
            image[header..header + 4].copy_from_slice(&kind.to_le_bytes());
            image[header + 8..header + 16].copy_from_slice(&offset.to_le_bytes());
            image[header + 16..header + 24].copy_from_slice(&address.to_le_bytes());
            image[header + 32..header + 40].copy_from_slice(&size.to_le_bytes());
        }
        let loads = load_segments(&image).unwrap();
        assert_eq!(loads.len(), 1);
        assert_eq!(
            (loads[0].offset, loads[0].address, loads[0].size),
            (0x10000, 0x410000, 0x3bae0)
        );
        assert!(load_segments(b"\x7fELF\x01\x01").is_none());
    }
}
