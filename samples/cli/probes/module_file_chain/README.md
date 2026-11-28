# Module File Chain

Directory-module file imports — the first
sample spanning multiple source files under one package.

- `chain/` is a directory module: each file is imported by its own
  `use chain::<file>` spelling, and only `pub` declarations cross the
  file boundary — nothing is re-exported implicitly.
- `chain/right.omg` imports `chain::left` for its field type; the root
  imports both files for its own names.

The machine builds `Right { value: Left { value: 7 } }` across the file
boundary, reads through both levels, and accepts on 7.

The program exits 0 when its checks pass and traps on a wrong result.

```sh
mbx xtask sample-gate --filter samples/cli/probes/module_file_chain
```
