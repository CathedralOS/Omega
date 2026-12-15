# Fact preservation in native code

This ledger records individual native code experiments. The [transport inventory](fact_transport_inventory.md) describes which representations carry the facts. The [fact-preservation skill](../../.agents/skills/fact-preservation/SKILL.md) describes how to extend this table. A proof can justify correctness even when the native optimizer leaves the operation in place.

## Preservation matrix

| Run | Established fact and witness | Consumer and scope | Outcome on Linux x86-64 | Application check |
| --- | --- | --- | --- | --- |
| [1](https://github.com/CathedralOS/Omega/pull/17285) | Unsigned word below 256 clears bit eight. At 256 XOR can differ from OR. | Guarded interval → demand at selection → return if-conversion using the incoming word on the other path | Both guarded masks fell from nine instructions to four. All nine widened controls kept their bytes. | Bitset and string hash gave the same binaries in the initial comparison. |

## Run 1. Guarded masks

[Range sweep](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/range_sweep/main.omg) covers nine guarded, direct and widened groups. The registered checks cover cutoffs. The native entry compares each pair for 65,536 inputs. [The measured change](https://github.com/CathedralOS/Omega/pull/17285) on `d20f562f19c` reduced the two mask bodies from 35 bytes each to 11 and 13 bytes through return. Independent calls and dependent calls responded differently. Keep the [profitability study](../drafts/measurements/guarded_profitability.md) separate from the measurements on that PR.

## Reproduction

From a clean worker, set `case_name=range_sweep` for the first run. Use a separate output directory for each compiler and record the revision, target and profile. These measurements used dev compilers with `CARGO_PROFILE_DEV_OPT_LEVEL=0`. The generated native program uses the fixture's normal optimization settings.

```sh
export OMEGA_LIBRARY_ROOT=$PWD/source/library
export CARGO_PROFILE_DEV_OPT_LEVEL=0 CARGO_PROFILE_TEST_OPT_LEVEL=0
timeout 1200 mbx build --locked -p omega --bin omega </dev/null
compiler=target/debug/omega
case_name=range_sweep
cases=source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive
out=$(mktemp -d)
timeout 240 "$compiler" build --target linux_x86_64 --compare-tests --build-dir "$out/tests" "$cases/$case_name/build.omg" </dev/null
timeout 240 "$compiler" build --target linux_x86_64 --timings-tsv --validator TargetOperationCorrespondence --validator FixedFrameCorrespondence --build-dir "$out/image" "$cases/$case_name/build.omg" </dev/null
timeout 10 "$out/image/omega-program" </dev/null
objdump -D -b binary -m i386:x86-64 --start-address=4096 "$out/image/omega-program"
```

Use the call targets in the emitted entry to locate each function. Follow jumps to loop bodies and count work inside the back edge separately. Compare selected, optimized, framed and encoded counts in the timing table. A change in a leaf can disappear into alignment padding. An unchanged application can still be useful as a correctness control.
