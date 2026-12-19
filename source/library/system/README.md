# System services

Start with the public service named by the import. For example,
`use {system}/arguments.omg;` names [the command-line service](arguments.omg).
The [package plan](build.omg) selects providers for each target. Its
[bindings](bindings/README.md) are grouped by platform, then by service.
For example, [Windows filesystem imports](bindings/windows/filesystem.omg)
and [Linux filesystem calls](bindings/linux/filesystem.omg) both support
the same [filesystem service](filesystem.omg).

| What are you tracing? | Shared interface | Next step |
| --- | --- | --- |
| Passing values at program entry | [Calling policy](calling.omg) and [entry shapes](entry_shapes.omg) | [Target-specific entry points](targets), such as [Linux x86-64](targets/linux_x86_64/entry.omg) |
| Reading files or directories | [Filesystem](filesystem.omg) and [path rules](filesystem_host.omg) | [Platform families](families) and [Windows filesystem calls](families/windows/filesystem/raw/README.md) |
| Listing local processes | [Process IDs, UTF-8 names and visible window owners](process_list.omg) | [Windows provider](families/windows/process_list.omg), [Tool Help](families/windows/tool_help.omg) and [User32](families/windows/window_management.omg) |
| Interacting with a process | [Console](console.omg), [standard error](stderr.omg), [launch](program_launch.omg) and [exit](process_exit.omg) | [Platform bindings](bindings/README.md) |
| Scheduling work | [Worker pool](worker_pool.omg), [strip pool](strip_pool.omg) and [thread](thread.omg) | [Wait and wake](wait_wake.omg) and [CPU topology](cpu_topology.omg) |
| Computing on vectors | [SIMD operations](simd/README.md) | [Architecture-specific operations](arch) |

[Source libraries](../README.md)
