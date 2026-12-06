# Installation-bound service reach

The `Logger::log` requirement permits its selected provider to reach at most `Console`. The valid Build selects `SilentLogger`, whose `log` reaches no services. The program can call it even though the Build excludes `Console`. Its native executable exits 0 and Psi returns unit.

The invalid Build selects `BadLogger`. Its `log` calls `Disk::sync`, so its declared reach includes `Disk` and exceeds the requirement's `Console` ceiling.

[Installation-bound reach](../../../../wiki/spec/build/external_roots.md#installation-bound-reach)
