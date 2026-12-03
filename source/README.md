# Omega in Omega

The Omega implementation has a hosted application, shared foundations and
compiler subsystems corresponding to the [Rust implementation](../source-rust).
This tree also ships the language libraries that Omega programs import.

| Directory | Responsibility |
| --- | --- |
| [application](application) | Hosted `omega` CLI, project loading, command dispatch and output. |
| [foundation/wire](foundation/wire) | Shared little-endian wire decoding foundation. |
| [subsystems/source](subsystems/source) | Source lexer and lexical tests (`omega_source`). |
| [subsystems/compiler/foundation](subsystems/compiler/foundation) | Shared compiler arenas and flat IR representations (`compiler_foundation`). |
| [subsystems/compiler/source-to-psi](subsystems/compiler/source-to-psi) | The [driver](subsystems/compiler/source-to-psi/driver/driver.omg) checks a source file or indexed project using the indexer, monomorphizer, lowerer and lowered-form checker (`compiler_source_to_psi`). |
| [subsystems/compiler/psi-to-native](subsystems/compiler/psi-to-native) | x86-64 and ARM64 code emitters and PE32+/ELF64/Mach-O64 object/image writers (`compiler_psi_to_native`). |
| [subsystems/interpreter](subsystems/interpreter) | Psi wire encoder and interpreter support (`omega_interpreter`). |
| [subsystems/package-manager](subsystems/package-manager) | Package manager subsystem placeholder mirroring `source-rust/subsystems/package-manager/` (M19). |
| [library](library) | Expose core, allocation and standard-library code to Omega programs. |
