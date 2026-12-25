# Constructing the Omega bootstrap compiler

**Native passes both package controls. Pure Alpha stops before the package
runs.** The two builds agree through the 33,786,746-byte Gamma source.
The compiled constructor is too large for the Alpha seed.

The [two cold routes](../../../bootstrap/README.md) use the same source and
package. This run used Linux x86-64 and commit
`a959d4734ceb61869f0cb5f2604f813064f0db64`. The two runs started together
on a shared four-CPU host. Wall times include the cold Gamma builds and
exclude building the route runner. Each invocation had a 7,200-second budget.
No stage cache was supplied. The Linux compiler used live pair storage.

The runner packed the Epsilon members and appended
[construct_omega.epsilon](../../../bootstrap/omega/construct_omega.epsilon).
The native constructor received a 111-byte application request containing
`machine main() -> u8 { 42 }`. The native route completed in 117 seconds.
Its 47,322,276-byte constructor emitted a 22-byte Alpha program that exited 42.

The negative control changes offsets 98 and 99 of the request from `42` to
`zz`. The undeclared name preserves all frame lengths. The native constructor
returned the nine bytes `00 01 00 00 00 1e 00 00 00` and no executable payload.
The process exited zero in both cases, so the result bytes matter. The
positive result starts with five zero bytes followed by the Alpha program.

## Alpha tape budget

The Alpha build stopped after 2,037.108 seconds. The last invocation took
914.247 seconds. It returned a nonzero status without publishing
`subject.tape`. Both packages need the same constructor, so neither could
run on this route. The stage times below come from each `result.json`.

| Translation | Native seconds | Alpha seconds |
| --- | ---: | ---: |
| Epsilon to Delta | 22.857 | 468.802 |
| Delta to Gamma | 29.686 | 546.947 |
| Gamma to constructor | 33.285 | 914.247 (refused) |

The [Alpha backend](../../../bootstrap/gamma/compiler/alpha/alpha_backend.gamma)
also refused the same Gamma input when compiled for a native host. A
count-only diagnostic measured 101,046,124 bytes of expanded instructions.
They fit the 128 MiB code area. The two packing attempts both exceeded the
[16,777,212-byte raw tape limit](../../../bootstrap/alpha/SEMANTICS.md).

| Dictionary entries | Decoder | Table | Token stream | Total bytes |
| ---: | ---: | ---: | ---: | ---: |
| 100 | 340 | 1,600 | 39,552,642 | 39,554,582 |
| 240 | 340 | 3,840 | 27,849,892 | 27,854,072 |

The smaller encoding exceeds the limit by **11,076,860 bytes**. A longer
timeout cannot make it fit. The normal compiler stops counting at the
limit. To reproduce the full counts, use a scratch copy of
`alpha/cold/compiler.gamma`. In `alpha_stream` change the condition
`(lt length (i_limit))` to `(eq emit 0)` for a count-only traversal. In `alpha_try_packed`, replace
the publication branch after computing `total` with the following expression.
It writes four little-endian u64 values per attempt and never writes a tape.

```text
    (let ((a Int (i_word size 8)) (b Int (i_word count 8))
          (c Int (i_word packed 8)) (d Int (i_word total 8)))
      (if (lt count 240)
        (let expanded Int (alpha_frame_entries 0 index (p_reverse entries))
          (alpha_try_packed fields size labels (first expanded) (second expanded)))
        (pair 0 1)))))
```

Save the diagnostic as `$work/counts.gamma` and use the already built
native Gamma compiler to run the count on the Alpha-produced input.

```sh
"$work/native/cold/gamma-compiler" < "$work/counts.gamma" > "$work/counts"
chmod +x "$work/counts"
"$work/counts" < "$work/alpha/subject.gamma" | od -An -tu8 -w32
```

## Artifacts

The source, request, Delta program and Gamma program match across both
runs. The executable, package observations and generated program below
come from native construction.

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| `subject.epsilon` | 2871416 | `194fa3538afaac14c9484178e0fff5c82d5ac7b396827f961f8d4a2b0b87f443` |
| `stdin.bin` | 111 | `6b0e2c118f5ed4b9b68c21013e79724f89ddedf53e97764a4c72bce292c6d69e` |
| `subject.delta` | 17304036 | `7de6f035851df3dcc50c5aebc7d93595fd1e9e46549960a3647a09534af18abf` |
| `subject.gamma` | 33786746 | `7b71063e5bae67c0e7ec665755eccffc7d1d6f54c8d5f31ddeacb3747b50fc9c` |
| `subject.elf` | 47322276 | `972619dfe4376e5f54308d01f740a8ec6e37dde118d82d10f13785a7cc31dc72` |
| `guest.eeout` | 27 | `405b922ca60e8bc110ec662ee5aee0353bb3d4c2ca4a7fce5d8ade1bbdef23bd` |
| `omega-program.tape` | 22 | `25c789ed6ce473847a1dc82854aad7b59d3ff336d4ed73a64a56c540b5d78384` |
| `negative.bin` | 111 | `b203f171509d2f50a0064b7d727f29a1fd761a8ecd10923e9c7a9cc81d4afc40` |
| `native-negative` | 9 | `26d0a37cf8d11313c44efb35a4fa72c24441b5f7cb1ab8709efff19ffde9eeff` |

## Repeat the controls

Use both commands in the [seed guide](../../../bootstrap/README.md#run-the-compiled-chain).
For the exact inputs above, run those commands in a checkout of the measured
revision. Keep the same shell and `work` directory. Compare the programs, inspect the refusal
bytes and run the generated program on the seed.

```sh
set -eu
cmp "$work/native/subject.epsilon" "$work/alpha/subject.epsilon"
cmp "$work/native/subject.delta" "$work/alpha/subject.delta"
cmp "$work/native/subject.gamma" "$work/alpha/subject.gamma"
cp "$work/native/stdin.bin" "$work/negative.bin"
printf zz | dd of="$work/negative.bin" bs=1 seek=98 conv=notrunc 2>/dev/null
"$work/native/subject.elf" < "$work/negative.bin" > "$work/native-negative"
od -An -tx1 "$work/native-negative"
. tools/bootstrap/paths.sh
. tools/bootstrap/alpha/seed_env.sh
stamp_seed "$work/native/omega-program.tape" "$OMEGA_PATH_ALPHA/$ALPHA_SEED" "$work/program"
status=0
"$work/program" </dev/null || status=$?
test "$status" -eq 42
```

## Smaller Alpha controls

The same revision also completed two cold pure-Alpha controls using the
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
