# Omega in Omega

The Omega implementation keeps its hosted applications, compiler packages and
shared foundations in the same roles as the [Rust implementation](../source-rust).
It also ships the language libraries that Omega programs import.

| Directory | Responsibility |
| --- | --- |
| [application/omega](application/omega) | Hosted `omega` CLI application and driver wiring the Omega compiler subsystems. |
| [application/ocreq](application/ocreq) | Read a sealed compiler request from stdin and publish its outcome on stdout. |
| [application/construction](application/construction) | Read a closed set of source files and ask the compiler to emit an Alpha tape. |
| [subsystems/source](subsystems/source) | Source lexer and lexical tests (`omega_source`). |
| [subsystems/compiler/foundation](subsystems/compiler/foundation) | Shared compiler arenas and flat IR representations (`compiler_foundation`). |
| [subsystems/compiler/source-to-psi](subsystems/compiler/source-to-psi) | Indexer, monomorphizer, DAG-CFG lowerer, and lowered-form checker (`compiler_source_to_psi`). |
| [subsystems/compiler/psi-to-native](subsystems/compiler/psi-to-native) | x86-64 and ARM64 code emitters and PE32+/ELF64/Mach-O64 object/image writers (`compiler_psi_to_native`). |
| [subsystems/interpreter](subsystems/interpreter) | Psi wire encoder and interpreter support (`omega_interpreter`). |
| [subsystems/package-manager](subsystems/package-manager) | Package manager subsystem placeholder mirroring `source-rust/subsystems/package-manager/` (M19). |
| [subsystems/compiler/request](subsystems/compiler/request) | Decode request bytes and construct outcomes independently of console I/O. |
| [subsystems/compiler/driver](subsystems/compiler/driver) | Run the frontend and hand its lowered program to the Alpha backend. |
| [subsystems/compiler/source_to_psi](subsystems/compiler/source_to_psi) | Own the source representations and the stages that parse, resolve, check and lower a program. |
| [subsystems/compiler/alpha](subsystems/compiler/alpha) | Encode the supported scalar operations as Alpha tape. |
| [foundation/wire](foundation/wire) | Decode little-endian words for both compiler inputs. |
| [library](library) | Expose core, allocation and standard-library code to Omega programs. |

A well-framed public request currently reaches the unimplemented request
semantics phase and produces an Incomplete outcome. The construction application
can exercise more of the compiler by taking package ownership, dependencies
and an entry point as inputs. Compiling the compiler's own sources into a
runnable tape remains open. [Construction input and limits](application/construction/README.md)
