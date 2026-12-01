# Saved Linux x86-64 Psi

The source compiler published `linux_x86_64.psi` from this fixture’s ordinary Build entry nomination and the bundled library. Its authenticated entry declaration is `toolchain-contract::targets::linux_x86_64::LinuxX86_64Application`. The native compiler regression reopens the artifact, checks the requested validators and executes the resulting ELF with the status in [expected_native_exit.txt](expected_native_exit.txt).

From this directory, publish the selected Build with the bundled library.

```sh
omega --emit-psi /tmp/linux_x86_64.psi --target linux_x86_64 --build-input build.omg --build-input main.omg build.omg
```

The compiler built from `62c96cbbec870a07d107b719a0f1540f27ff3e9b` read 51 source files and published this fixture under semantic format marker 317 and proof-system marker 10. Two independent compilations produced identical bytes. The compiler executable SHA-256 was `67f8c1e8b6dfe0e89482b29ea3acff510d856625c48c5775d6253a367d93ea29`. `OMEGA_LIBRARY_ROOT` selected `source/library` from `62c96cbbec870a07d107b719a0f1540f27ff3e9b`, tree `f8d477e493c6f6ef1c5da65fccdec48c1d0b7af0`.

Format 317 removes retired target-family metadata (`source_target`, `authored_target`, `family_interface`, and `family_members`) from callable headers and proof-scope machine rows.

| Input or receipt | Digest |
| --- | --- |
| Canonical artifact manifest | `7d34bcceddb63ff7b699daee3981e6d1a7c44c1ae11f372f332cade1b89f3b56` |
| Saved file SHA-256, 218167 bytes | `9f854cc90938865b1dc5d4ec5c6558a598cdbab7102d22511689bdd699f7613a` |
| main.omg SHA-256 | `073768333496caabb3c28a753482d2888a9a527b0765f7f12941332eba6c8e58` |
| build.omg SHA-256 | `95e9fe2fa4d640385511dfecef410202674234e1fd9181a02caaea77cc862e54` |
| `source/library/system/targets/linux_x86_64/entry.omg` SHA-256 | `6cb0c25835eaa2cbebd60015e10f7c8c2b9e87b95ca691186ffefdc3b90e8993` |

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
