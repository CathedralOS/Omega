# Target-specific provider availability

The four targets named in the Build have a `Picker` supply. The two x86-64 targets
also have a `Delta` supply. Build binds the entry on those two targets,
where it can call both requirements. Each implementation is checked
once under its own declared requirement.

The entry exits 0 when the selected implementations return 63 and 7.

```sh
mbx xtask sample-gate --filter samples/cli/probes/target_scoped_family
```
