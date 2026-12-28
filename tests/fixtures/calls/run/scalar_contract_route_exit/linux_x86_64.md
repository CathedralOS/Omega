# Saved Linux x86-64 Psi

The source compiler published `linux_x86_64.psi` from this fixture’s ordinary Build entry nomination and the bundled library. Its authenticated entry declaration is `toolchain-contract::targets::linux_x86_64::LinuxX86_64Application`. The native compiler regression reopens the artifact, checks the requested validators and executes the resulting ELF with the status in [expected_native_exit.txt](expected_native_exit.txt).

## Republish the current program

After a wire format or bundled entry change, use the matching release compiler
and library. From this directory, publish twice and compare the bytes.

```sh
export OMEGA_LIBRARY_ROOT="$(git rev-parse --show-toplevel)/source/library"
scratch=$(mktemp -d)
for name in first second
do
    omega --emit-psi "$scratch/$name.psi" --target linux_x86_64 \
        --build-input build.omg --build-input main.omg build.omg </dev/null || exit 1
done
cmp "$scratch/first.psi" "$scratch/second.psi"
```

If the two files match, replace `linux_x86_64.psi` and update the digests below.
The [codec round trip](../../../../../source-rust/subsystems/compiler/psi/artifact/codec/codec.rs)
checks the semantic bytes, program fingerprint, manifest and saved file.
The [native test](../../../../../source-rust/subsystems/compiler/psi-to-code/tests/saved_linux_program.rs)
also pins the manifest and checks the executable's exit status.
Keep the [historical specimen](#historical-wire-specimen) unchanged.

## Current publication

The release compiler built on `e2b4b74e7ef` (PSIOEVD format marker 3, Section 6 rev 4) published semantic format 330. Two runs with the bundled library at `e2b4b74e7ef` produced identical bytes from 67 source files.

| Input or receipt | Digest (BLAKE3) |
| --- | --- |
| Canonical artifact manifest | `b4295b8628654a2ae6ba6187c5befa07e02c9a4db9e418899f3666a12ff20e41` |
| Saved file BLAKE3, 19982 bytes | `aa09c8ca8971338b870d27dcbabbcc7963f62c69459af17bd23b9120f1860baa` |
| main.omg BLAKE3 | `455b6c55a254c9e455e60e0c2f5ad041e886e034bf0d5d161f4fe4aa6b06c25f` |
| build.omg BLAKE3 | `c6671a79100921271f350cf5f8ff886fc6a4f5d11b0bec872fdb7c2575fd5b1e` |
| `source/library/system/entry/platforms/linux/x86_64/entry.omg` BLAKE3 | `e01966c79ba323c6528906d88f9bd81cee933ed96dee72505a88c176f43233a7` |

## Historical wire specimen

`linux_x86_64.pre_namespace.psi` records the saved program from
`43499fe37809c7318739414a97c86697028e4786` under semantic format marker 289. Format 290 retired that marker, and the encoding rejects older markers before reading their payload ([encoding](../../../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#machine-rows)). The codec and native regressions check that the specimen is refused that way, so its unqualified physical arrival never reaches native admission.

The program was issued through source stages 00–07 using this directory's
`main.omg`, the sorted top-level Omega sources in `source/library/core`, and
three bundled standard-library sources, `calling.omg`, `entry_shapes.omg` and
`entry/platforms/linux/x86_64/entry.omg`. The source caller supplied the fixture's
`linux_x86_64::ProgramEntry -> main` nomination directly. It did not execute
the outer Build. Source publication authenticated the selected
`LinuxX86_64Application` schema with `ToolchainContract` custody. The test
package identity is 32 repetitions of byte `bc`. No host providers are needed.

| Input or receipt | Digest |
| --- | --- |
| Canonical artifact manifest | `b0e903a139095a3e99ccaf9771df7036d403983b81191df1615731fc21d1d721` |
| Saved file SHA-256, 226205 bytes | `9c0b0799e91b0097e51173b6c58377a18b499c89eeda46a024172aa91e1ea4d7` |
| main.omg SHA-256 | `abe2e510430a8bf7caf7abc2641bd18e4f6b40b09a82b69c554158e675a66280` |
| build.omg SHA-256 | `94fc742d3f10426152b6d4f232cafa9c0d45233eeb631c34ed3f92c3c736d35f` |
| Linux entry source SHA-256 | `3957491d886fc3c92ff5266dddd473339906fb2f43cf1d57442d346abd6fa591` |
