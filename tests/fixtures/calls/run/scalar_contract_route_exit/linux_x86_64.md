# Saved Linux x86-64 Psi

The source compiler published `linux_x86_64.psi` from this fixture’s ordinary Build entry nomination and the bundled library. Its authenticated entry declaration is `toolchain-contract::targets::linux_x86_64::LinuxX86_64Application`. The native compiler regression reopens the artifact, checks the requested validators and executes the resulting ELF with the status in [expected_native_exit.txt](expected_native_exit.txt).

From this directory, publish the selected Build with the bundled library.

```sh
omega --emit-psi /tmp/linux_x86_64.psi --target linux_x86_64 --build-input build.omg --build-input main.omg build.omg
```

The compiler republished this fixture at `4131f2e7` under the current format and proof-system markers (57 source files, BLAKE3 structural commitments) after `source/library/system/targets/linux_x86_64/entry.omg` changed its source digest. Two independent compilations produced identical bytes. `OMEGA_LIBRARY_ROOT` selected `source/library`.

| Input or receipt | Digest (BLAKE3) |
| --- | --- |
| Canonical artifact manifest | `f0dc1c1422667477ae32cd0d7e38d386f24902749a48e505a791639f76ce6bbc` |
| Saved file BLAKE3, 188795 bytes | `309b3abcb070cacd084b22159ba72f188731543fcb2b9af38b84041ae1506b1f` |
| main.omg BLAKE3 | `ea3cf2a2f58e6c0f3d0d9d77732a3f66b283ed5bb309d01d7dad66ee9a858dec` |
| build.omg BLAKE3 | `c6671a79100921271f350cf5f8ff886fc6a4f5d11b0bec872fdb7c2575fd5b1e` |
| `source/library/system/targets/linux_x86_64/entry.omg` BLAKE3 | `f412e109f682bc5ad0410529ce8cd526f95a5a03af6030fe4b6abe59c7b98ee4` |

## Historical wire specimen

`linux_x86_64.pre_namespace.psi` records the saved program from
`43499fe37809c7318739414a97c86697028e4786` under semantic format marker 289. Format 290 retired that marker, and the encoding rejects older markers before reading their payload ([encoding](../../../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#machine-rows)). The codec and native regressions check that the specimen is refused that way, so its unqualified physical arrival never reaches native admission.

The program was issued through source stages 00–07 using this directory's
`main.omg`, the sorted top-level Omega sources in `source/library/core`, and
three bundled standard-library sources, `calling.omg`, `entry_shapes.omg` and
`targets/linux_x86_64/entry.omg`. The source caller supplied the fixture's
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
