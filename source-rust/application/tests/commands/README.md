# CLI integration tests

The [application manifest](../../Cargo.toml) names each test target.
Start in [the command dispatcher](../../src/main.rs) to see which path a request takes.

| Request | Tests | Example test target |
| --- | --- | --- |
| Build or check a project | [Diagnostics and target selection](checks/main.rs) | `checks` |
| Read or change a source file | [Parse](source/parse.rs), [rewrite](source/rewrite.rs), [complexity](source/complexity.rs) and [analyze](source/analyze/main.rs) | `source_parse` |
| Open a saved program | [Psi inspection](psi/named_psi_inspection.rs) and [runtime admission](psi/psi_runtime_admission.rs) | `named_psi_inspection` |
| Resolve a package | [Package commands](packages/main.rs) | `packages` |

Run one target with `mbx test -p omega --test source_parse`.
The [hosted CLI guide](../../../../source/application/README.md) pairs each parser with its handler.
