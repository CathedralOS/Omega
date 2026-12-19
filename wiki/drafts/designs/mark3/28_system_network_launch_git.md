# Engineering Blueprint: System Library Networking, Program Launch & Live Git Acquisition

## 1. Portable & Raw-Host Networking (`source/library/system/`)
- Match `filesystem.omg`'s three-layer split with zero `Unsafe`:
  1. `network.omg`: ZII-valid portable types (`NetworkErrorKind`, `AddressFamily`, `EndpointAddress`, `FlowOutcome`, `ListenerOutcome`, `DatagramSocketOutcome`, `TransferOutcome`, `ResolveOutcome`), linear handles (`SocketHandle`, `ConnectedFlow`, `ListenerSocket`, `DatagramSocket`), and `NetworkService` with exact `platform_services.md` reaches (`NetworkResolveName`, `NetworkInitiateContact`, `NetworkServe`, `NetworkSend`, `NetworkReceive`; unconnected UDP `send_datagram_to` requires `NetworkInitiateContact + NetworkSend`; `close_*` reaches `none`).
  2. `windows_network_host.omg` (`ws2_32.dll` via `PeByName`) and `posix_network_host.omg` (`libc.so.6` / `libSystem.B.dylib` via `ElfVersioned` / `MachODylibSymbol`).
  3. Target adapters and `source/library/system/build.omg` provider selections.

## 2. Program Launch (`source/library/system/program_launch/program_launch.omg`)
- Define ZII-valid `RunResult { NotRun=0, Exited(u32), StartFailed, AbnormalExit, TimedOut }` (`ensures !(result in RunResult::NotRun)`), `CapturedRunResult`, `LaunchTable` (frozen path grants, subset delegation with directory remapping, positive timeouts), and `ProgramLauncher` (`reaches ProgramLaunch`, direct exec only — never shell / `.bat` / `.cmd`).
- Back on Windows (`CreateProcessW`, `PROC_THREAD_ATTRIBUTE_HANDLE_LIST`, Job Object `KILL_ON_JOB_CLOSE`) and POSIX (`posix_spawn`, `POSIX_SPAWN_SETPGROUP`, `poll`, `kill(-pid, SIGKILL)`).

## 3. Live Git Acquisition (`source/subsystems/package-manager/fetch_git.omg`)
- Run a 6-step fail-closed pipeline: (1) check transport/exec/commit via `security.omg`, (2) pass hardened `-c` flags (`core.hooksPath=/dev/null`, `protocol.allow=never`, `https`/`ssh` only, `http.followRedirects=false`, `submodule.recurse=false`, `transfer.fsckObjects=true`), (3) quarantine `init --bare` + exact-commit `fetch --depth=1` + `rev-parse` check, (4) scan `ls-tree -r -z` for gitlinks, `.gitmodules`, and escapes, (5) materialize via filter-free `git cat-file --batch` and `Filesystem`, (6) compute canonical SHA-256 hashes.
