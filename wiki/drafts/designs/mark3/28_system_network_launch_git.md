# Engineering Blueprint: System Library Networking, Program Launch & Live Git Acquisition

## 1. Portable & Raw-Host Networking (`source/library/system/`)
- Three-layer split matching `filesystem.omg` with zero `Unsafe`:
  1. `network.omg`: ZII-valid portable shapes (`NetworkErrorKind`, `AddressFamily`, `EndpointAddress`, `FlowOutcome`, `ListenerOutcome`, `DatagramSocketOutcome`, `TransferOutcome`, `ResolveOutcome`), linear handles (`SocketHandle`, `ConnectedFlow`, `ListenerSocket`, `DatagramSocket`), and `NetworkService` boundary trait with exact `platform_services.md` reach separation (`NetworkResolveName`, `NetworkInitiateContact`, `NetworkServe`, `NetworkSend`, `NetworkReceive`, unconnected UDP `send_datagram_to` requiring `NetworkInitiateContact + NetworkSend`, `close_*` reaching `none`).
  2. `windows_network_host.omg` (`ws2_32.dll` via `PeByName`) & `posix_network_host.omg` (`libc.so.6` / `libSystem.B.dylib` via `ElfVersioned` / `MachODylibSymbol`).
  3. Target adapters & `source/library/system/build.omg` provider selections.

## 2. Program Launch (`source/library/system/program_launch.omg`)
- ZII-valid `RunResult { NotRun=0, Exited(u32), StartFailed, AbnormalExit, TimedOut }` (`ensures !(result in RunResult::NotRun)`), `CapturedRunResult`, `LaunchTable` (frozen logical-path grants, subset delegation with directory remapping, positive timeout ceilings), `ProgramLauncher` boundary trait (`reaches ProgramLaunch`, direct exec only — never shell / `.bat` / `.cmd`).
- Windows host (`CreateProcessW` + `PROC_THREAD_ATTRIBUTE_HANDLE_LIST` + Win32 Job Object `KILL_ON_JOB_CLOSE`) and POSIX host (`posix_spawn` + `POSIX_SPAWN_SETPGROUP` + `poll` + `kill(-pid, SIGKILL)`).

## 3. Live Git Acquisition (`source/subsystems/package-manager/fetch_git.omg`)
- 6-step fail-closed pipeline: (1) pre-launch transport/exec/commit validation via `security.omg`, (2) hardened `-c` prefix (`core.hooksPath=/dev/null`, `protocol.allow=never`, `https`/`ssh` only, `http.followRedirects=false`, `submodule.recurse=false`, `transfer.fsckObjects=true`), (3) quarantine `init --bare` + exact-commit `fetch --depth=1` + `rev-parse` verify, (4) `ls-tree -r -z` gitlink/`.gitmodules`/escape gate, (5) filter-free `git cat-file --batch` materialization via `Filesystem`, (6) canonical SHA-256 content capture.
