# Source analyzer validation

These checks separate the cost of ordinary compilation from the cost of
requesting advice. The test host was a shared Linux x86-64 Cloud machine
with a four-CPU quota and a 16 GiB memory limit. The compilers are development
builds. Wall times include startup, Build evaluation and dependency checking.
No application entry ran during analysis.

## Ordinary compilation

Before edits, the preinstalled compiler (unrecorded revision) emitted Psi
for the collection sample in 13.224 s at 813 MiB peak RSS, the numerical
benchmark in 10.666 s at 840 MiB and the generics benchmark in 2.755 s at
407 MiB. Use the matched builds below for comparisons.

Reproduce in the respective checkouts with `mbx build -p omega`.
Use zsh 5.9's `TIMEFMT='%*E %M'` for elapsed seconds and peak MiB,
run from the same directory and keep output files outside the sources.

```sh
time timeout -k 2s 60s omega --emit-psi "$file.psi" "$entry" </dev/null
sha256sum "$file.psi"
time timeout -k 2s 60s omega source analyze --wire "$file.omanalysis" "$entry" --details </dev/null
wc -c "$file.omanalysis"
```

## Inputs and counting

The Omega tree starts at `ca06db0de8b83d5c3eb1c8453f775b03542c4aa4`.
The other two checkouts were available locally and unchanged.

| Workload | Entry relative to checkout, append `/build.omg` |
| --- | --- |
| Generics | `tools/bench/workloads/generics_heavy` |
| Collection | `samples/programs/collections/open_address_map` |
| Numerical | `tools/bench/runtime/numerical` |
| Game | `samples/programs/games/score_tracker` |
| Compiler | `source/application` |
| Interpreter | `source/subsystems/interpreter` |
| Graph | `source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph-egraph` |
| Allocation library | `source/library/allocation` |
| Squalr CLI and scanning | Squalr-Omega `a69cc151fd49846c36214fc84d7d4254bfea5b46`, `squalr-cli` and `squalr-engine-scanning` |
| Prism CLI and frame scaling | omega-prism `5351a9ec9ed99149f0cc87ff6fb4c31eb585ec60`, `cli` and `tests/frame/scale/bench` |

One cycle here means one cyclic strongly connected component, even when
several loops share it. Type and machine counts describe the Psi inventory.
Only records with resolved layouts and loops meeting each rule's evidence
requirements can produce advice. Densities use 1,000 physical lines in
selected non-toolchain Product sources, including imports. Two roots can
share dependencies, so summing their results can double-count code.

## Independent field-order experiment

This synthetic Linux x86-64 pair isolates data placement. Use the Build
bindings from `samples/spec/layouts/mixed_width_record_padding_geometry/local`
with the application name `geometry` and this `main.omg`.

```omega
data Row { first: u8; red: u64; second: u8; green: u64; third: u8; blue: u64; }
data Rows { values: [Row; 1024]; }
machine read_last(rows: @Rows) -> u64 { rows.values[1023].blue }
machine check_last() crashes? Trap {
    mutable rows: Rows;
    rows.values[1023].blue = 99u64;
    let last: u64 = read_last(@rows);
    transition last == 99u64 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
machine main() crashes? Trap {
    transition { _ -> repeat(100000u64) }
    machine repeat(remaining: u64) requires remaining > 0 terminates by remaining crashes? Trap {
        check_last();
        transition remaining > 1 {
            true -> repeat(remaining - 1),
            _ -> {}
        }
    }
}
```

In the second copy, put `red, green, blue` first, followed by
`first, second, third`. Compile each in its own directory.

```sh
timeout 30s omega build --target linux_x86_64 --build-dir out build.omg </dev/null
readelf -Wl out/omega-program
objdump -D -b binary -m i386:x86-64 --no-show-raw-insn --start-address=4096 out/omega-program
time timeout 5s taskset -c 1 out/omega-program </dev/null
```
