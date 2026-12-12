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
| Membership | `source/subsystems/compiler/psi/semantics/membership-inputs` |
| Dependency closure | `source/subsystems/package-manager/dependency-graph-closure` |
| Allocation library | `source/library/allocation` |
| Squalr CLI and scanning | Squalr-Omega `a69cc151fd49846c36214fc84d7d4254bfea5b46`, `squalr-cli` and `squalr-engine-scanning` |
| Prism CLI and frame scaling | omega-prism `5351a9ec9ed99149f0cc87ff6fb4c31eb585ec60`, `cli` and `tests/frame/scale/bench` |
| Prism HLS | `tests/containers/hls` in the same Prism checkout |

One cycle here means one cyclic strongly connected component, even when
several loops share it. Type and machine counts describe the Psi inventory.
Only records with resolved layouts and loops meeting each rule's evidence
requirements can produce advice. Densities use 1,000 physical lines in
selected non-toolchain Product sources, including imports. Two roots can
share dependencies, so summing their results can double-count code.

See the [allocation experiment](allocation.md#native-claim-experiment) for
a separate measurement of repeated activation requests versus shared storage.

## Threshold sweep

Reanalyze the saved baseline artifacts with
`--artifact file.psi --details --min-padding 8 --min-padding-percent 10 --min-element-size 32 --max-access-percent 50`.
For Graph, Generics, Collection, Numerical and Prism frame scaling, the
relaxed thresholds gave 2, 1, 0, 2 and 1 padding findings respectively
and no additional sparse findings. Each saving was eight bytes.
The benchmark console paths alone contributed three of six findings,
including `ConsoleChunkWrite` in two distinct reports. The default 16-byte
cutoff avoids this repeated dependency advice at the cost of missing
smaller array elements.

For example, `enode.omg` in Graph interleaves one byte, four 64-bit fields
and two bytes. Moving `kind` immediately after `imm` in a scratch copy
left one finding (`Rewrite`) on the same relaxed settings. An independent
native probe imported each version of `ENode` into the example below,
used 32 elements and read/wrote `imm` at index 31 once. The checked
sizes were 48 and 40 bytes per node, and 1,536 and 1,280 bytes for the
arrays. The ELF writable segment fell from 1,584 to 1,328 bytes. Both
executables occupied 4,296 bytes. The probe measures a type from a real
package in isolation. Compatibility with every client of the public
declaration and application performance remain untested.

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
`first, second, third`. The first report measured 21 interior padding
bytes and proposed this order for 16 bytes of savings. The second
reported no finding. Compile each in its own directory.

```sh
timeout 30s omega build --target linux_x86_64 --build-dir out build.omg </dev/null
readelf -Wl out/omega-program
objdump -D -b binary -m i386:x86-64 --no-show-raw-insn --start-address=4096 out/omega-program
time timeout 5s taskset -c 1 out/omega-program </dev/null
```

The paired programs came from the baseline compiler. After one warmup
each, nine pairs alternated launch order on CPU 1 of a Xeon Platinum
8573C. All runs exited successfully. Time includes startup. Disassembly
confirmed a 100,000-iteration call loop, zeroing of the complete array per
call and a checked readback. The smaller frame needs four fewer page probes.

| Quantity | Alternating | Grouped |
| --- | ---: | ---: |
| Native row size in bytes | 48 | 32 |
| 1,024-row array in bytes | 49,152 | 32,768 |
| ELF writable segment in bytes | 49,232 | 32,848 |
| ELF file in bytes | 4,520 | 4,472 |
| Code from file offset 4,096 in bytes | 424 | 376 |
| Static instructions | 89 | 80 |
| Median process wall time in ms (range) | 290 (285–327) | 215 (200–276) |

Separate copies checked each size with `size_of` by subtracting the
expected and queried unsigned byte counts in both directions. Both yielded
byte-identical native code to their respective unasserted versions.
Expecting 32 bytes for the alternating row failed native constant checking
with a difference of −16. Portable Psi emission accepted this control.
An advisory report cannot replace native admission.

The test changes field order only. It includes stack initialization and
readback, and deliberately magnifies the cost of initializing the complete
array. The writable segment measures reserved bytes in the image. Static
instruction counts include alignment instructions and the entry stub.
No heap requests occur in either version. No memory bus counters were
available, so no physical bandwidth or cache improvement is inferred.
