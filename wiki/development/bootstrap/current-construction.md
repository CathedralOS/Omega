# Constructing the Omega bootstrap compiler

**Both cold builds passed.** The pure Alpha build produced a
100,475,953-byte raw Omega constructor. The Alpha and native
constructors compiled the same package to an identical 22-byte tape.
That program exited 42 on the Linux x86-64 seed with empty output. Both
constructors rejected an undeclared name with the same nine bytes.

## What ran

The [cold routes](../../../bootstrap/README.md) used the same
2,852,010-byte Epsilon input assembled from the Omega
compiler manifest and [construction entry](../../../bootstrap/omega/construct_omega.epsilon).
The run used the compiler sources in this change with the Omega closure
from [#28306](https://github.com/CathedralOS/Omega/pull/28306).
The host launcher and installed CLI built the runner and handled files,
processes and framing. Each route used a new directory with no stage cache.
On the pure Alpha route every language implementation ran on the same
seed, starting with Beta. The three Gamma compiler generations matched
byte for byte. The native route used Linux live pair storage.

## Alpha tape budget

Alpha reads a 64-bit length followed by the raw tape, leaving the rest
of stdin to the guest. The 33,586,320-byte Gamma program
compiled directly to instructions starting at address zero. This uses
the [Gamma compiler's 128 MiB output buffer](../../../bootstrap/gamma/compiler/README.md#alpha-memory-layout).
The VM reserves 128 GiB. Individual programs must keep code, stacks and
data disjoint. The bootstrap compiler's own output capacity still limits
the programs it can generate.

These are elapsed seconds for individual invocations from `result.json`
on a shared four-CPU Linux host. Each had a 7,200-second timeout. Other
builds and tests ran concurrently, so these times describe these runs only.

| Stage | Native seconds | Pure Alpha seconds |
| --- | ---: | ---: |
| Cold Gamma compiler | 25.157 | 95.414 |
| Omega source to Delta | 36.268 | 957.280 |
| Delta to Gamma | 37.731 | 790.466 |
| Gamma to constructor | 44.417 | 1387.082 |
| Compile the package | 0.626 | 2.759 |

## Artifacts

The two runs agreed through the Gamma source, then used their respective
code generators. The program and observation matched again at the end.
Sizes and hashes cover the files themselves, excluding the VM load frame.

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| `subject.epsilon` | 2,852,010 | `072080cf7799cfd3d4b72f2da44e6c386075a2465455ac4f5725e512b9a81ff2` |
| `stdin.bin` | 111 | `6b0e2c118f5ed4b9b68c21013e79724f89ddedf53e97764a4c72bce292c6d69e` |
| `cold/gamma-compiler.tape` | 185,122 | `fcb7cb43b8f62c16bcdd7f09433b79076c667a53d12333a1a1d5834edbee2d8a` |
| `delta-compiler.tape` | 494,279 | `596e637976e7e254ea4577e88ac9a5f04f9c48169559aaf09e76ace05b442a24` |
| `epsilon-compiler.tape` | 3,246,222 | `5e6cd6d0be2c8759becc08b24f8ff06662899c5770705046d3300e9c0215d2e3` |
| `module.out` | 17,086,772 | `63a81f0891f0898d550f87d5b9d643af08553ad7fc75f1010598bbaae1a6e8c9` |
| `subject.delta` | 17,200,058 | `5d04a9b2879af3ea8032d7d1bc3ecc3fb6263b80f2c163cdf9bb7522b6e1c451` |
| `subject.gamma` | 33,586,320 | `4613e3bf3a17dd47f52de2fdabb61f14cee4f5972e9e9f6c15a26f8d804ac2a7` |
| `subject.elf` | 47,056,455 | `adc5463ddd0c788aa5854064dc53b65933fbec97a05a2235dde27a53974b2881` |
| `subject.tape` | 100,475,953 | `1b1dc4ee16b9b1ea144d680dcc1432c62b5227c4d5ba0110b9f570e919b69956` |
| `guest.eeout` | 27 | `405b922ca60e8bc110ec662ee5aee0353bb3d4c2ca4a7fce5d8ade1bbdef23bd` |
| `omega-program.tape` | 22 | `25c789ed6ce473847a1dc82854aad7b59d3ff336d4ed73a64a56c540b5d78384` |
| `negative.bin` | 111 | `b203f171509d2f50a0064b7d727f29a1fd761a8ecd10923e9c7a9cc81d4afc40` |
| `refused` | 9 | `26d0a37cf8d11313c44efb35a4fa72c24441b5f7cb1ab8709efff19ffde9eeff` |

## Repeat the controls

Run both commands in the [seed guide](../../../bootstrap/README.md#run-the-compiled-chain)
in the same shell. The 111-byte request contains `machine main() -> u8 { 42 }`.
The negative control replaces the two digits with `zz`, preserving all lengths.
Both constructors exit successfully on either request. Check the complete
observation to distinguish a refusal from an accepted program.

```sh
set -eu
export OMEGA_REPO_ROOT=$PWD
. tools/bootstrap/paths.sh
. tools/bootstrap/alpha/seed_env.sh
compare_builds() {
  for file in subject.epsilon stdin.bin module.out subject.delta subject.gamma guest.eeout omega-program.tape; do
    cmp "$1/$file" "$2/$file"
  done
  cp "$1/stdin.bin" "$1/negative.bin"
  printf zz | dd of="$1/negative.bin" bs=1 seek=98 conv=notrunc 2>/dev/null
  "$1/subject.elf" < "$1/negative.bin" > "$1/refused"
  run_alpha "$2/subject.tape" < "$1/negative.bin" > "$2/refused"
  printf '\000\001\000\000\000\036\000\000\000' | cmp - "$2/refused"
  cmp "$1/refused" "$2/refused"
  status=0
  run_alpha "$2/omega-program.tape" </dev/null || status=$?
  test "$status" -eq 42
}
compare_builds "$work/native" "$work/alpha"
```

This checks the bootstrap constructor on one small package. Building and
rebuilding the ordinary Omega CLI on Alpha remains a separate milestone.

## Smaller Alpha controls

Revision `a959d4734ceb` completed two cold pure-Alpha controls using the
Omega lexer's byte classifier. These exercise the three compiled rungs
independently of the full constructor. The positive case ran all 256 input
values on a 518,104-byte tape and exited 42. The wrong-base case returned
the expected rejection 18 at source offset 1,605.

| Case | Epsilon input bytes | Observation | Observation SHA-256 |
| --- | ---: | --- | --- |
| `omega-byte-classes` | 3,321 | 3,077-byte `guest.eeout` | `9e66d3ae8c042ba3c425a4f559e85c4850608fda04d0640110eaf20599f5e225` |
| `omega-wrong-base` | 3,318 | `rejected 18 1605` | `b9147f803289fe7c1415fdb8fada1bc6022c856b7c2a2d34a315f1f8d7f653f2` |

```sh
for probe in omega-byte-classes omega-wrong-base
do
  "$route" "$work/$probe" --gamma alpha --delta alpha --epsilon alpha --case "$probe" --profile construction --seconds 7200
done
```
