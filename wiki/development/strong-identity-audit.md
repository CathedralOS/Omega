# Compiler identity audit in progress

The compiler can select the wrong declaration when several modules share a name. The changes in [PR #20490](https://github.com/CathedralOS/Omega/pull/20490) carry declaration IDs through entry selection, variant typing, specialization and boundary lowering.

This working inventory refers to source-rust/subsystems/compiler/ at 3d3054365c7b5eb778c2725a7dda4b90fde52d80, which includes #20310. Line numbers identify the original code. The original examples are at side_table_pipeline.rs:1222, bodies.rs:1211, declarations.rs:2038, compile_product.rs:1518–1531 and native_binding_declarations.rs:66–67 at this revision. The inventory tracks candidates in that revision. Further scans of the changed code and verification are still in progress. It expressly excludes typed slice operations, ordinary filesystem operations, byte framing, the lexical grammar of numeric literals and test code from the semantic match count. Some candidates require tracing the producer to tell a grammar decoder from a semantic match.

Of 505 candidates, 490 have draft changes, 15 concern output or explicit user selection and 0 remain open. Changes are pending verification. A row with a draft change records its intended mechanism and does not establish that all uses of that mechanism are correct.

### `build/build-time/projection.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [projection.rs:88](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/build-time/projection.rs#L88) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Match the exact case declared by the selected sum and reject foreign owners. |
| [projection.rs:358](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/build-time/projection.rs#L358) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use StructuralRecordStorage::FiniteFamily and validate the table of callable fields and common template. |
| [projection.rs:361](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/build-time/projection.rs#L361) | <code>.trim_end_matches([')</code> | WEAK STRING HEURISTIC | Use StructuralRecordStorage::FiniteFamily and validate the table of callable fields and common template. |
| [projection.rs:362](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/build-time/projection.rs#L362) | <code>.strip_prefix("$finite_family_")</code> | WEAK STRING HEURISTIC | Use StructuralRecordStorage::FiniteFamily and validate the table of callable fields and common template. |
| [projection.rs:389](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/build-time/projection.rs#L389) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use StructuralRecordStorage::FiniteFamily and validate the table of callable fields and common template. |
| [projection.rs:392](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/build-time/projection.rs#L392) | <code>.trim_end_matches([')</code> | WEAK STRING HEURISTIC | Use StructuralRecordStorage::FiniteFamily and validate the table of callable fields and common template. |
| [projection.rs:393](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/build-time/projection.rs#L393) | <code>.strip_prefix("row_")</code> | WEAK STRING HEURISTIC | Use StructuralRecordStorage::FiniteFamily and validate the table of callable fields and common template. |

### `build/evaluation/activation/project.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [project.rs:49](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/evaluation/activation/project.rs#L49) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Match the exact case declared by the selected sum and reject foreign owners. |
| [project.rs:170](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/evaluation/activation/project.rs#L170) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Match the exact case declared by the selected sum and reject foreign owners. |

### `build/inputs/build_execution/build_value/configuration.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [configuration.rs:50](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/inputs/build_execution/build_value/configuration.rs#L50) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Match the exact case declared by the selected sum and reject foreign owners. |
| [configuration.rs:71](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/inputs/build_execution/build_value/configuration.rs#L71) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Match the exact case declared by the selected sum and reject foreign owners. |

### `build/inputs/build_execution/build_value/cpu_features.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [cpu_features.rs:99](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/inputs/build_execution/build_value/cpu_features.rs#L99) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Match the exact case declared by the selected sum and reject foreign owners. |

### `build/inputs/source/assembly/checkpoint.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [checkpoint.rs:157](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/inputs/source/assembly/checkpoint.rs#L157) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Read the alias field from SourceLocator. |
| [checkpoint.rs:158](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/inputs/source/assembly/checkpoint.rs#L158) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Read the alias field from SourceLocator. |

### `build/inputs/source/entry.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [entry.rs:227](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/inputs/source/entry.rs#L227) | <code>.strip_prefix(source_compiler::BuildStageSource::PROFILE_PREFIX)</code> | WEAK STRING HEURISTIC | Parse the spec's named CLI profile once through BuildStageSource::named_profile. Keep the free declaration span for execution. |

### `build/inputs/source/source_imports/product_queries/declaration.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [declaration.rs:32](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/inputs/source/source_imports/product_queries/declaration.rs#L32) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Decode SourceLocator and retain the selected SourceId and full declaration. |
| [declaration.rs:33](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/inputs/source/source_imports/product_queries/declaration.rs#L33) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Decode SourceLocator and retain the selected SourceId and full declaration. |

### `build/planning/product/outgoing_operations.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [outgoing_operations.rs:914](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/outgoing_operations.rs#L914) | <code>.rsplit_once(",path\\(")</code> | WEAK STRING HEURISTIC | Replace the name query with CheckedEntry::Callable(TerminalIdentityIndex) or Machine(MachineId). Adapter selection requires a matching provider candidate for the boundary. |
| [outgoing_operations.rs:915](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/outgoing_operations.rs#L915) | <code>.split("\\)</code> | WEAK STRING HEURISTIC | Replace the name query with CheckedEntry::Callable(TerminalIdentityIndex) or Machine(MachineId). Adapter selection requires a matching provider candidate for the boundary. |
| [outgoing_operations.rs:917](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/outgoing_operations.rs#L917) | <code>.rsplit_once(",path(")</code> | WEAK STRING HEURISTIC | Replace the name query with CheckedEntry::Callable(TerminalIdentityIndex) or Machine(MachineId). Adapter selection requires a matching provider candidate for the boundary. |
| [outgoing_operations.rs:918](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/outgoing_operations.rs#L918) | <code>.split(')</code> | WEAK STRING HEURISTIC | Replace the name query with CheckedEntry::Callable(TerminalIdentityIndex) or Machine(MachineId). Adapter selection requires a matching provider candidate for the boundary. |
| [outgoing_operations.rs:935](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/outgoing_operations.rs#L935) | <code>.ends_with("::entry")</code> | WEAK STRING HEURISTIC | Replace the name query with CheckedEntry::Callable(TerminalIdentityIndex) or Machine(MachineId). Adapter selection requires a matching provider candidate for the boundary. |
| [outgoing_operations.rs:960](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/outgoing_operations.rs#L960) | <code>.ends_with("::entry")</code> | WEAK STRING HEURISTIC | Replace the name query with CheckedEntry::Callable(TerminalIdentityIndex) or Machine(MachineId). Adapter selection requires a matching provider candidate for the boundary. |
| [outgoing_operations.rs:965](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/outgoing_operations.rs#L965) | <code>.strip_suffix(name)</code> | WEAK STRING HEURISTIC | Replace the name query with CheckedEntry::Callable(TerminalIdentityIndex) or Machine(MachineId). Adapter selection requires a matching provider candidate for the boundary. |
| [outgoing_operations.rs:966](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/outgoing_operations.rs#L966) | <code>.ends_with("::")</code> | WEAK STRING HEURISTIC | Replace the name query with CheckedEntry::Callable(TerminalIdentityIndex) or Machine(MachineId). Adapter selection requires a matching provider candidate for the boundary. |
| [outgoing_operations.rs:971](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/outgoing_operations.rs#L971) | <code>.strip_suffix("::entry")</code> | WEAK STRING HEURISTIC | Replace the name query with CheckedEntry::Callable(TerminalIdentityIndex) or Machine(MachineId). Adapter selection requires a matching provider candidate for the boundary. |

### `build/planning/product/product.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [product.rs:279](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/product.rs#L279) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Resolve the slot through ProgramEntrySlots. |
| [product.rs:593](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/product.rs#L593) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Require a unique provider TerminalIdentityIndex. |
| [product.rs:605](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/product.rs#L605) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Require a unique provider TerminalIdentityIndex. |
| [product.rs:612](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/product.rs#L612) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Require a unique provider TerminalIdentityIndex. |
| [product.rs:679](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/product/product.rs#L679) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Resolve the slot through ProgramEntrySlots. |

### `build/planning/source/product_queries.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [product_queries.rs:156](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/source/product_queries.rs#L156) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Decode SourceLocator and retain the selected SourceId and full declaration. |
| [product_queries.rs:157](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/source/product_queries.rs#L157) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Decode SourceLocator and retain the selected SourceId and full declaration. |
| [product_queries.rs:284](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/planning/source/product_queries.rs#L284) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Decode SourceLocator and retain the selected SourceId and full declaration. |

### `build/settings/settings.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [settings.rs:171](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/build/settings/settings.rs#L171) | <code>.rsplit_once('@')</code> | WEAK STRING HEURISTIC | Read the source name from the accepted invocation’s StructuralTypeId table. Generated and applied records retain the full label. |

### `foundation/declaration-identity/src/builtin.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [builtin.rs:67](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/declaration-identity/src/builtin.rs#L67) | <code>.strip_prefix(['i', 'u'])</code> | WEAK STRING HEURISTIC | Use the BuiltinTypeAtom spelling table and the decimal integer-family grammar in modules.md, including reserved invalid widths. |

### `foundation/language-core/src/catalogs/builtin_function.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [builtin_function.rs:535](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/language-core/src/catalogs/builtin_function.rs#L535) | <code>.starts_with("asm#")</code> | WEAK STRING HEURISTIC | Match the enumerated assembly operations directly. |

### `foundation/language-core/src/catalogs/sealed_intrinsics/sealed_intrinsics.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [sealed_intrinsics.rs:362](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/language-core/src/catalogs/sealed_intrinsics/sealed_intrinsics.rs#L362) | <code>.strip_prefix("::")</code> | WEAK STRING HEURISTIC | The sealed owner and direct member are fields of a parsed RequirementName. File qualifiers and nested owners do not qualify. |

### `foundation/language-core/src/inline_assembly/scratch_registers.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [scratch_registers.rs:189](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/language-core/src/inline_assembly/scratch_registers.rs#L189) | <code>.strip_prefix('x')</code> | WEAK STRING HEURISTIC | Use the AArch64 register view catalog. |

### `foundation/measurements/src/compile_timings/compile_timings.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [compile_timings.rs:46](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/measurements/src/compile_timings/compile_timings.rs#L46) | <code>.strip_prefix(self.name)</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Display or emission of an already selected identity. |
| [compile_timings.rs:49](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/measurements/src/compile_timings/compile_timings.rs#L49) | <code>.strip_prefix(": ")</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Display or emission of an already selected identity. |
| [compile_timings.rs:52](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/measurements/src/compile_timings/compile_timings.rs#L52) | <code>.strip_prefix(self.input)</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Display or emission of an already selected identity. |
| [compile_timings.rs:55](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/measurements/src/compile_timings/compile_timings.rs#L55) | <code>.strip_prefix(" -&gt; ")</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Display or emission of an already selected identity. |

### `foundation/numerics/src/float_semantics.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [float_semantics.rs:818](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/numerics/src/float_semantics.rs#L818) | <code>.strip_prefix("to_")</code> | WEAK STRING HEURISTIC | Check the full declaration name generated for the signature’s FixedInteger and FloatSemanticOperationIdentity. |
| [float_semantics.rs:823](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/numerics/src/float_semantics.rs#L823) | <code>.strip_prefix("to_")</code> | WEAK STRING HEURISTIC | Check the full declaration name generated for the signature’s FixedInteger and FloatSemanticOperationIdentity. |
| [float_semantics.rs:824](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/numerics/src/float_semantics.rs#L824) | <code>.strip_suffix("_saturating")</code> | WEAK STRING HEURISTIC | Check the full declaration name generated for the signature’s FixedInteger and FloatSemanticOperationIdentity. |
| [float_semantics.rs:1477](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/numerics/src/float_semantics.rs#L1477) | <code>.strip_prefix("to_")</code> | WEAK STRING HEURISTIC | Replace the untyped name-only API with the existing signature and carrier admission API. Test same names with differing parameter types. |
| [float_semantics.rs:1480](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/numerics/src/float_semantics.rs#L1480) | <code>.strip_suffix("_saturating")</code> | WEAK STRING HEURISTIC | Replace the untyped name-only API with the existing signature and carrier admission API. Test same names with differing parameter types. |

### `foundation/semantic-records/src/declaration_contracts/dependency_reach.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [dependency_reach.rs:7](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/semantic-records/src/declaration_contracts/dependency_reach.rs#L7) | <code>.strip_prefix(DEFERRED_SERVICE_PREFIX)</code> | WEAK STRING HEURISTIC | Keep deferred and concrete service dependencies in separate fields and distinct wire records. |
| [dependency_reach.rs:8](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/foundation/semantic-records/src/declaration_contracts/dependency_reach.rs#L8) | <code>.strip_suffix(')</code> | WEAK STRING HEURISTIC | Keep deferred and concrete service dependencies in separate fields and distinct wire records. |

### `psi-to-code/driver/driver.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [driver.rs:131](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/driver/driver.rs#L131) | <code>.ends_with("x86_64")</code> | WEAK STRING HEURISTIC | Select the native architecture enum. |

### `psi-to-code/driver/inputs/published_application.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [published_application.rs:584](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/driver/inputs/published_application.rs#L584) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Select the resolved MachineId or data object by target and full published export key. |
| [published_application.rs:585](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/driver/inputs/published_application.rs#L585) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Select the resolved MachineId or data object by target and full published export key. |
| [published_application.rs:613](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/driver/inputs/published_application.rs#L613) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select the resolved MachineId or data object by target and full published export key. |
| [published_application.rs:621](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/driver/inputs/published_application.rs#L621) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select the resolved MachineId or data object by target and full published export key. |
| [published_application.rs:634](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/driver/inputs/published_application.rs#L634) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select the resolved MachineId or data object by target and full published export key. |

### `psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/calling_policy_plans/build_time_decoding.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [build_time_decoding.rs:533](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/calling_policy_plans/build_time_decoding.rs#L533) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Match the exact case declared by the selected sum and reject foreign owners. |

### `psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/published_application/published_application.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [published_application.rs:93](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/published_application/published_application.rs#L93) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Select the resolved MachineId or data object by target and full published export key. |
| [published_application.rs:94](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/published_application/published_application.rs#L94) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Select the resolved MachineId or data object by target and full published export key. |
| [published_application.rs:96](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/published_application/published_application.rs#L96) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select the resolved MachineId or data object by target and full published export key. |
| [published_application.rs:105](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/published_application/published_application.rs#L105) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select the resolved MachineId or data object by target and full published export key. |
| [published_application.rs:119](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/published_application/published_application.rs#L119) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select the resolved MachineId or data object by target and full published export key. |

### `psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/frame_planning/frame_protocol/frame_protocol.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [frame_protocol.rs:179](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/frame_planning/frame_protocol/frame_protocol.rs#L179) | <code>.strip_prefix("xmm")</code> | WEAK STRING HEURISTIC | Map RegisterViewId to MachineRegister in the target owner. |
| [frame_protocol.rs:185](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/frame_planning/frame_protocol/frame_protocol.rs#L185) | <code>.strip_prefix('x')</code> | WEAK STRING HEURISTIC | Map RegisterViewId to MachineRegister in the target owner. |
| [frame_protocol.rs:190](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/frame_planning/frame_protocol/frame_protocol.rs#L190) | <code>.strip_prefix('d')</code> | WEAK STRING HEURISTIC | Map RegisterViewId to MachineRegister in the target owner. |

### `psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/src/unwind_check.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [unwind_check.rs:137](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/src/unwind_check.rs#L137) | <code>.strip_prefix("xmm")</code> | WEAK STRING HEURISTIC | Map RegisterViewId to MachineRegister in the target owner. |
| [unwind_check.rs:143](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/src/unwind_check.rs#L143) | <code>.strip_prefix('x')</code> | WEAK STRING HEURISTIC | Map RegisterViewId to MachineRegister in the target owner. |
| [unwind_check.rs:149](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/src/unwind_check.rs#L149) | <code>.strip_prefix('d')</code> | WEAK STRING HEURISTIC | Map RegisterViewId to MachineRegister in the target owner. |

### `psi-to-code/representations/object-file/src/relocation_free_object.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [relocation_free_object.rs:215](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/representations/object-file/src/relocation_free_object.rs#L215) | <code>.strip_prefix("__omega_terminal_machine_")</code> | WEAK STRING HEURISTIC | Validate the complete emitted spelling using MachineId or BoundaryMachineId with its import ordinal. |
| [relocation_free_object.rs:224](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/representations/object-file/src/relocation_free_object.rs#L224) | <code>.strip_prefix("__omega_terminal_normalized_foreign_import_")</code> | WEAK STRING HEURISTIC | Validate the complete emitted spelling using MachineId or BoundaryMachineId with its import ordinal. |
| [relocation_free_object.rs:225](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/representations/object-file/src/relocation_free_object.rs#L225) | <code>.split_once('_')</code> | WEAK STRING HEURISTIC | Validate the complete emitted spelling using MachineId or BoundaryMachineId with its import ordinal. |

### `psi-to-code/representations/program-entry-contracts/storage_binding.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [storage_binding.rs:31](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/representations/program-entry-contracts/storage_binding.rs#L31) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Validate RequirementName and keep its entire owner and method. |

### `psi-to-code/representations/target-bound-program/entry_settlement/calling_plans.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [calling_plans.rs:220](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/representations/target-bound-program/entry_settlement/calling_plans.rs#L220) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Validate RequirementName and keep its entire owner and method. |

### `psi-to-code/targets/isa-aarch64/src/selected_form_encoding/calls/scalar_call.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [scalar_call.rs:366](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-aarch64/src/selected_form_encoding/calls/scalar_call.rs#L366) | <code>.starts_with('d') .starts_with('q')</code> | WEAK STRING HEURISTIC | Test canonical AArch64 D and Q register banks by RegisterViewId. |

### `psi-to-code/targets/isa-aarch64/src/selected_form_encoding/core_encoding/selected_forms.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [selected_forms.rs:584](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-aarch64/src/selected_form_encoding/core_encoding/selected_forms.rs#L584) | <code>.strip_prefix('x')</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |

### `psi-to-code/targets/isa-aarch64/src/selected_form_encoding/float_forms/float_bits.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [float_bits.rs:40](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-aarch64/src/selected_form_encoding/float_forms/float_bits.rs#L40) | <code>.strip_prefix('d')</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |

### `psi-to-code/targets/isa-aarch64/src/selected_form_encoding/float_forms/scalar_float_reg.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [scalar_float_reg.rs:53](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-aarch64/src/selected_form_encoding/float_forms/scalar_float_reg.rs#L53) | <code>.strip_prefix('d')</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |

### `psi-to-code/targets/isa-aarch64/src/selected_form_encoding/operations/memory.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [memory.rs:81](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-aarch64/src/selected_form_encoding/operations/memory.rs#L81) | <code>.strip_prefix('q')</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |
| [memory.rs:96](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-aarch64/src/selected_form_encoding/operations/memory.rs#L96) | <code>.strip_prefix('d')</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |

### `psi-to-code/targets/isa-aarch64/src/selected_form_encoding/packed_neon.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [packed_neon.rs:379](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-aarch64/src/selected_form_encoding/packed_neon.rs#L379) | <code>.strip_prefix('q')</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |
| [packed_neon.rs:394](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-aarch64/src/selected_form_encoding/packed_neon.rs#L394) | <code>.strip_prefix('d')</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |
| [packed_neon.rs:442](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-aarch64/src/selected_form_encoding/packed_neon.rs#L442) | <code>.strip_prefix('q')</code> | WEAK STRING HEURISTIC | Use MachineRegister or typed scratch ranges for implied writes. |

### `psi-to-code/targets/isa-x86_64/src/frame_protocol.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [frame_protocol.rs:232](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-x86_64/src/frame_protocol.rs#L232) | <code>.strip_prefix("xmm")</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |
| [frame_protocol.rs:476](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-x86_64/src/frame_protocol.rs#L476) | <code>.strip_prefix("xmm")</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |

### `psi-to-code/targets/isa-x86_64/src/selected_form_encoding/calls/scalar_call.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [scalar_call.rs:291](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-x86_64/src/selected_form_encoding/calls/scalar_call.rs#L291) | <code>.starts_with("xmm")</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |

### `psi-to-code/targets/isa-x86_64/src/selected_form_encoding/float_forms/float_bits.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [float_bits.rs:29](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-x86_64/src/selected_form_encoding/float_forms/float_bits.rs#L29) | <code>.strip_prefix("xmm")</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |

### `psi-to-code/targets/isa-x86_64/src/selected_form_encoding/float_forms/scalar_float_reg.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [scalar_float_reg.rs:70](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-x86_64/src/selected_form_encoding/float_forms/scalar_float_reg.rs#L70) | <code>.strip_prefix("xmm")</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |

### `psi-to-code/targets/isa-x86_64/src/selected_form_encoding/memory/frame.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [frame.rs:64](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-x86_64/src/selected_form_encoding/memory/frame.rs#L64) | <code>.strip_prefix("xmm")</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |

### `psi-to-code/targets/isa-x86_64/src/selected_form_encoding/packed_integer/avx2_vector256.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [avx2_vector256.rs:17](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-x86_64/src/selected_form_encoding/packed_integer/avx2_vector256.rs#L17) | <code>.strip_prefix("zmm")</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |
| [avx2_vector256.rs:35](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-x86_64/src/selected_form_encoding/packed_integer/avx2_vector256.rs#L35) | <code>.strip_prefix("ymm")</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |

### `psi-to-code/targets/isa-x86_64/src/selected_form_encoding/packed_integer/packed_integer.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [packed_integer.rs:58](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-x86_64/src/selected_form_encoding/packed_integer/packed_integer.rs#L58) | <code>.strip_prefix("xmm")</code> | WEAK STRING HEURISTIC | Use the canonical register bank and RegisterViewId to select an encoding. |
| [packed_integer.rs:2526](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/isa-x86_64/src/selected_form_encoding/packed_integer/packed_integer.rs#L2526) | <code>.strip_prefix("xmm")</code> | WEAK STRING HEURISTIC | Use MachineRegister or typed scratch ranges for implied writes. |

### `psi-to-code/targets/target-x86_64/src/register_model/physical_model.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [physical_model.rs:139](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/target-x86_64/src/register_model/physical_model.rs#L139) | <code>.strip_prefix("xmm")</code> | WEAK STRING HEURISTIC | Use the canonical model’s exact register catalog. |
| [physical_model.rs:143](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/target-x86_64/src/register_model/physical_model.rs#L143) | <code>.strip_prefix("ymm")</code> | WEAK STRING HEURISTIC | Use the canonical model’s exact register catalog. |
| [physical_model.rs:147](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/target-x86_64/src/register_model/physical_model.rs#L147) | <code>.strip_prefix("zmm")</code> | WEAK STRING HEURISTIC | Use the canonical model’s exact register catalog. |

### `psi-to-code/targets/target/src/float_realization.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [float_realization.rs:164](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/target/src/float_realization.rs#L164) | <code>.split_once("::")</code> | WEAK STRING HEURISTIC | Use FloatOperationKind recorded by the language catalog. |
| [float_realization.rs:166](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/target/src/float_realization.rs#L166) | <code>.starts_with("fused_multiply_add")</code> | WEAK STRING HEURISTIC | Use FloatOperationKind recorded by the language catalog. |

### `psi-to-code/targets/target/src/target_profile.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [target_profile.rs:228](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/target/src/target_profile.rs#L228) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Resolve the exact ProgramEntrySlotName through TargetProfile. |

### `psi-to-code/targets/wasm/src/component/wasi_p2.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [wasi_p2.rs:389](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/wasm/src/component/wasi_p2.rs#L389) | <code>.strip_prefix("[resource-drop]")</code> | WEAK STRING HEURISTIC | Decode the complete interface and member as a WasiResource variant. An import on another interface or with an extra suffix is not a resource drop. |

### `psi-to-code/targets/wasm/src/component/wit.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [wit.rs:264](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/wasm/src/component/wit.rs#L264) | <code>.ends_with('-')</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Display or emission of an already selected identity. |
| [wit.rs:331](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/wasm/src/component/wit.rs#L331) | <code>.contains("string")</code> | WEAK STRING HEURISTIC | Derive WIT list&lt;u8&gt; only for a borrowed byte sequence or a view of u8. A descriptor name cannot establish UTF-8. |
| [wit.rs:332](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/wasm/src/component/wit.rs#L332) | <code>.contains("str")</code> | WEAK STRING HEURISTIC | Derive WIT list&lt;u8&gt; only for a borrowed byte sequence or a view of u8. A descriptor name cannot establish UTF-8. |
| [wit.rs:333](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/wasm/src/component/wit.rs#L333) | <code>.contains("utf8")</code> | WEAK STRING HEURISTIC | Derive WIT list&lt;u8&gt; only for a borrowed byte sequence or a view of u8. A descriptor name cannot establish UTF-8. |
| [wit.rs:393](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/targets/wasm/src/component/wit.rs#L393) | <code>.rsplit("::")</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | WIT spelling emitted for a type. |

### `psi-to-code/verification/behavior-exclusions/closure.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [closure.rs:294](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/verification/behavior-exclusions/closure.rs#L294) | <code>.rsplit_once("::")</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Format the name in a diagnostic after the decision. |

### `psi-to-code/verification/provider-admission/src/authority/terminal_authority_policy/host_cohorts.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [host_cohorts.rs:163](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/verification/provider-admission/src/authority/terminal_authority_policy/host_cohorts.rs#L163) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Require the exact owner from the declared service schema. |

### `psi-to-code/verification/provider-admission/src/entries/static_interrupts/scopes.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [scopes.rs:1272](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/verification/provider-admission/src/entries/static_interrupts/scopes.rs#L1272) | <code>.ends_with("/core/assembly.omg::InterruptControl")</code> | WEAK STRING HEURISTIC | Select ControlService from the operation and require a complete admitted identity. |

### `psi-to-code/verification/provider-correspondence/direct-boundaries/schemas.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [schemas.rs:257](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi-to-code/verification/provider-correspondence/direct-boundaries/schemas.rs#L257) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use FloatDeclaration owner and member metadata. |

### `psi/artifact/declaration-encoding/src/fields.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [fields.rs:49](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/artifact/declaration-encoding/src/fields.rs#L49) | <code>.rsplit("::")</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Format the name in a diagnostic after the decision. |

### `psi/artifact/wire/src/foundation_validation/calls/installed_interrupts.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [installed_interrupts.rs:210](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/artifact/wire/src/foundation_validation/calls/installed_interrupts.rs#L210) | <code>.strip_prefix("toolchain::")</code> | WEAK STRING HEURISTIC | Select ControlService from the operation and require a complete admitted identity. |

### `psi/artifact/wire/src/foundation_validation/declarations/native_layouts.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [native_layouts.rs:10](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/artifact/wire/src/foundation_validation/declarations/native_layouts.rs#L10) | <code>.strip_prefix(declaration_identity)</code> | WEAK STRING HEURISTIC | Validate the complete canonical slot encoding against the selected declaration and u64 fingerprint. |
| [native_layouts.rs:11](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/artifact/wire/src/foundation_validation/declarations/native_layouts.rs#L11) | <code>.strip_prefix('#')</code> | WEAK STRING HEURISTIC | Validate the complete canonical slot encoding against the selected declaration and u64 fingerprint. |

### `psi/identities/applications/src/type_identity.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [type_identity.rs:603](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/identities/applications/src/type_identity.rs#L603) | <code>.starts_with("constrained(")</code> | WEAK STRING HEURISTIC | The type grammar handles every root TypeForm, including nested constraints. |
| [type_identity.rs:739](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/identities/applications/src/type_identity.rs#L739) | <code>.strip_prefix(declared.get(start..from)</code> | WEAK STRING HEURISTIC | Validate parsed region ordinals, then compare the full carrier against the projection of the grammar’s byte ranges. |
| [type_identity.rs:740](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/identities/applications/src/type_identity.rs#L740) | <code>.strip_prefix(replacement)</code> | WEAK STRING HEURISTIC | Validate parsed region ordinals, then compare the full carrier against the projection of the grammar’s byte ranges. |

### `psi/identities/applications/src/type_identity/callable_display.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [callable_display.rs:190](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/identities/applications/src/type_identity/callable_display.rs#L190) | <code>.rsplit("::")</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Display or emission of an already selected identity. |
| [callable_display.rs:191](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/identities/applications/src/type_identity/callable_display.rs#L191) | <code>.split('#')</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Display or emission of an already selected identity. |

### `psi/interfaces/service-surface/service_surface.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [service_surface.rs:326](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/interfaces/service-surface/service_surface.rs#L326) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Validate RequirementName and keep its entire owner and method. |

### `psi/semantics/proofs/bounded/bounded_denotation/denotation.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [denotation.rs:1222](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/proofs/bounded/bounded_denotation/denotation.rs#L1222) | <code>.split_once("&lt;=")</code> | WEAK STRING HEURISTIC | Replace the formula language with typed LawAtom, RelOp and LawExpression tables. Exercise all laws and their deliberately false twins. |
| [denotation.rs:1225](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/proofs/bounded/bounded_denotation/denotation.rs#L1225) | <code>.split_once('&lt;')</code> | WEAK STRING HEURISTIC | Replace the formula language with typed LawAtom, RelOp and LawExpression tables. Exercise all laws and their deliberately false twins. |

### `psi/semantics/proofs/bounded/bounded_denotation/propositions/float_meaning.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [float_meaning.rs:1536](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/proofs/bounded/bounded_denotation/propositions/float_meaning.rs#L1536) | <code>.ends_with("_toward_zero")</code> | WEAK STRING HEURISTIC | Use the complete operation catalog to choose RoundingDir. Unknown operations return no direction. |
| [float_meaning.rs:1538](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/proofs/bounded/bounded_denotation/propositions/float_meaning.rs#L1538) | <code>.ends_with("_toward_positive")</code> | WEAK STRING HEURISTIC | Use the complete operation catalog to choose RoundingDir. Unknown operations return no direction. |
| [float_meaning.rs:1540](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/proofs/bounded/bounded_denotation/propositions/float_meaning.rs#L1540) | <code>.ends_with("_toward_negative")</code> | WEAK STRING HEURISTIC | Use the complete operation catalog to choose RoundingDir. Unknown operations return no direction. |

### `psi/semantics/src/invocations/calls/callable_refinement.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [callable_refinement.rs:1019](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/invocations/calls/callable_refinement.rs#L1019) | <code>.strip_prefix('$')</code> | WEAK STRING HEURISTIC | Use the typed lane kind, position and evidence term. Validate the whole canonical serialized output label for that position. |

### `psi/semantics/src/invocations/calls/closed_conformances.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [closed_conformances.rs:646](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/invocations/calls/closed_conformances.rs#L646) | <code>.starts_with("runtime-value-carrier(")</code> | WEAK STRING HEURISTIC | The static argument reader requires the RuntimeValueCarrier tag and a complete valid argument. |

### `psi/semantics/src/invocations/calls/owned_activation/lease.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [lease.rs:311](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/invocations/calls/owned_activation/lease.rs#L311) | <code>.split_once('\0')</code> | WEAK STRING HEURISTIC | Parse the reference TypeForm and referent, enforce the declared outer region ordinal and consume the entire schema. |

### `psi/semantics/src/invocations/calls/program_launcher.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [program_launcher.rs:307](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/invocations/calls/program_launcher.rs#L307) | <code>.ends_with("::ProgramLauncher::launch_program")</code> | WEAK STRING HEURISTIC | Validate the exact checked callable and nominal owner, then select LaunchOperation. Reject an extra path component. |
| [program_launcher.rs:312](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/invocations/calls/program_launcher.rs#L312) | <code>.ends_with("::ProgramLauncher::launch_captured")</code> | WEAK STRING HEURISTIC | Validate the exact checked callable and nominal owner, then select LaunchOperation. Reject an extra path component. |

### `psi/semantics/src/proofs/membership_facts/service.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [service.rs:209](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/proofs/membership_facts/service.rs#L209) | <code>.strip_suffix(carrier)</code> | WEAK STRING HEURISTIC | StructuralDomainDeclaration now owns both encoding and decoding. Decode both length-delimited fields in order, then check the entire carrier and trailing input. |
| [service.rs:210](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/proofs/membership_facts/service.rs#L210) | <code>.strip_suffix(':')</code> | WEAK STRING HEURISTIC | StructuralDomainDeclaration now owns both encoding and decoding. Decode both length-delimited fields in order, then check the entire carrier and trailing input. |
| [service.rs:211](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/proofs/membership_facts/service.rs#L211) | <code>.rsplit_once('@')</code> | WEAK STRING HEURISTIC | StructuralDomainDeclaration now owns both encoding and decoding. Decode both length-delimited fields in order, then check the entire carrier and trailing input. |
| [service.rs:215](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/proofs/membership_facts/service.rs#L215) | <code>.split_once(':')</code> | WEAK STRING HEURISTIC | StructuralDomainDeclaration now owns both encoding and decoding. Decode both length-delimited fields in order, then check the entire carrier and trailing input. |

### `psi/semantics/src/scalars/numeric_primitives.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [numeric_primitives.rs:1087](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/scalars/numeric_primitives.rs#L1087) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the float declaration catalog member. |

### `psi/semantics/src/supply/logical_providers/fixed_image.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [fixed_image.rs:119](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/supply/logical_providers/fixed_image.rs#L119) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Check both RequirementName components against the typed sealed intrinsic and provider. |
| [fixed_image.rs:122](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/supply/logical_providers/fixed_image.rs#L122) | <code>.split_once("::")</code> | WEAK STRING HEURISTIC | Check both RequirementName components against the typed sealed intrinsic and provider. |
| [fixed_image.rs:330](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/supply/logical_providers/fixed_image.rs#L330) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Check both RequirementName components against the typed sealed intrinsic and provider. |
| [fixed_image.rs:333](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/psi/semantics/src/supply/logical_providers/fixed_image.rs#L333) | <code>.split_once("::")</code> | WEAK STRING HEURISTIC | Check both RequirementName components against the typed sealed intrinsic and provider. |

### `source-to-psi/compile_time_invocations/constants/side_table.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [side_table.rs:305](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/compile_time_invocations/constants/side_table.rs#L305) | <code>.strip_prefix("string:")</code> | WEAK STRING HEURISTIC | Convert the structured PreparedPayload variants directly. |

### `source-to-psi/compile_time_invocations/domain_access_plans/side_table.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [side_table.rs:152](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/compile_time_invocations/domain_access_plans/side_table.rs#L152) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Match the exact case of the expected plan. Reject foreign qualified case names. |

### `source-to-psi/compile_time_invocations/fixed_layouts/placements.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [placements.rs:18](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts/placements.rs#L18) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Match the exact case of the expected plan. Reject foreign qualified case names. |

### `source-to-psi/compile_time_invocations/side_table.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [side_table.rs:184](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/compile_time_invocations/side_table.rs#L184) | <code>.strip_prefix("symbol:")</code> | WEAK STRING HEURISTIC | Preserve the typed constant and its declaration. Refuse synthetic case names that impersonate SymbolIds. |

### `source-to-psi/driver/compile_product/bindings/native_binding_declarations.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [native_binding_declarations.rs:66](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/bindings/native_binding_declarations.rs#L66) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Retain the selected file and resolve the boundary service by declaration and StateSignatureHandle. |
| [native_binding_declarations.rs:67](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/bindings/native_binding_declarations.rs#L67) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Retain the selected file and resolve the boundary service by declaration and StateSignatureHandle. |

### `source-to-psi/driver/compile_product/bindings/native_export_data.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [native_export_data.rs:163](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/bindings/native_export_data.rs#L163) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the SourceLocator against the source and declaration. |
| [native_export_data.rs:169](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/bindings/native_export_data.rs#L169) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the SourceLocator against the source and declaration. |
| [native_export_data.rs:262](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/bindings/native_export_data.rs#L262) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use the parsed ProgramEntrySlotName. |

### `source-to-psi/driver/compile_product/compile_product.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [compile_product.rs:702](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L702) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use resolved parent traits, policies and boundary service facts from the admitted target contract. |
| [compile_product.rs:706](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L706) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use resolved parent traits, policies and boundary service facts from the admitted target contract. |
| [compile_product.rs:715](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L715) | <code>.split_once("::")</code> | WEAK STRING HEURISTIC | Resolve the exact ProgramEntrySlotName through TargetProfile. |
| [compile_product.rs:777](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L777) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use resolved parent traits, policies and boundary service facts from the admitted target contract. |
| [compile_product.rs:791](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L791) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use resolved parent traits, policies and boundary service facts from the admitted target contract. |
| [compile_product.rs:807](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L807) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use resolved parent traits, policies and boundary service facts from the admitted target contract. |
| [compile_product.rs:846](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L846) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use the target profile’s physical trait and the selected service declaration. |
| [compile_product.rs:990](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L990) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the trait owner and signature ordinal. |
| [compile_product.rs:1518](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L1518) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Removed. Select through the service declaration and boundary IDs. |
| [compile_product.rs:1519](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L1519) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Removed. Select through the service declaration and boundary IDs. |
| [compile_product.rs:1522](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L1522) | <code>.ends_with(&format!("::{owner}::{method}")</code> | WEAK STRING HEURISTIC | Removed. Select through the service declaration and boundary IDs. |
| [compile_product.rs:1529](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L1529) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Removed. Join the selected trait method to BoundaryMachineId. |
| [compile_product.rs:1530](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L1530) | <code>.starts_with(&format!("{slot_path}::")</code> | WEAK STRING HEURISTIC | Removed. Join the selected trait method to BoundaryMachineId. |
| [compile_product.rs:1531](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/compile_product.rs#L1531) | <code>.starts_with(&format!("{slot_leaf}::")</code> | WEAK STRING HEURISTIC | Removed. Join the selected trait method to BoundaryMachineId. |

### `source-to-psi/driver/compile_product/entries/entry_contracts.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [entry_contracts.rs:23](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/entries/entry_contracts.rs#L23) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use the resolved target contract and exact entry slot. |
| [entry_contracts.rs:254](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/entries/entry_contracts.rs#L254) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use the resolved target contract and exact entry slot. |

### `source-to-psi/driver/compile_product/entries/entry_shapes.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [entry_shapes.rs:44](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/entries/entry_shapes.rs#L44) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Resolve the owning target, physical source and unique signature. |
| [entry_shapes.rs:142](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/entries/entry_shapes.rs#L142) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Resolve the owning target, physical source and unique signature. |
| [entry_shapes.rs:144](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/entries/entry_shapes.rs#L144) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the owning target, physical source and unique signature. |
| [entry_shapes.rs:188](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/entries/entry_shapes.rs#L188) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Resolve the owning target, physical source and unique signature. |
| [entry_shapes.rs:190](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/entries/entry_shapes.rs#L190) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the owning target, physical source and unique signature. |

### `source-to-psi/driver/compile_product/entries/source_targets.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [source_targets.rs:55](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/entries/source_targets.rs#L55) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | ProgramEntrySlotName and exact target membership. |

### `source-to-psi/driver/compile_product/package_selections.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [package_selections.rs:86](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/package_selections.rs#L86) | <code>.strip_prefix('&#124;') .split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Use the rejoined importer and SourceLocator selected by Stage 02. |
| [package_selections.rs:227](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/package_selections.rs#L227) | <code>.split_once("::")</code> | WEAK STRING HEURISTIC | Share the authored requirement resolver and capture its exact signature span. |

### `source-to-psi/driver/compile_product/policy/declaration_lookup/declaration_lookup.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [declaration_lookup.rs:238](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/policy/declaration_lookup/declaration_lookup.rs#L238) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | SideTableProductScope checks a resolved file or dependency against the whole declaration. |

### `source-to-psi/driver/compile_product/policy/declaration_lookup/root_bindings.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [root_bindings.rs:114](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/policy/declaration_lookup/root_bindings.rs#L114) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the path through the importer and selected SymbolId. |

### `source-to-psi/driver/compile_product/policy/declaration_lookup/root_grants.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [root_grants.rs:84](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/policy/declaration_lookup/root_grants.rs#L84) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Retain the file alias on the complete owner and require an exact declaration and signature. |

### `source-to-psi/driver/compile_product/policy/layout_scopes.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [layout_scopes.rs:93](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/policy/layout_scopes.rs#L93) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use the parsed ProgramEntrySlotName. |

### `source-to-psi/driver/compile_product/product_members.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [product_members.rs:72](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/product_members.rs#L72) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Decode SourceLocator and retain the selected SourceId and full declaration. |
| [product_members.rs:73](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/product_members.rs#L73) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Decode SourceLocator and retain the selected SourceId and full declaration. |
| [product_members.rs:164](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/product_members.rs#L164) | <code>.split("::")</code> | WEAK STRING HEURISTIC | Require the exact member or parameter arity on SourceLocator and use ItemHandle. |

### `source-to-psi/driver/compile_product/providers/provider_choices/authored_defaults.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [authored_defaults.rs:40](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/providers/provider_choices/authored_defaults.rs#L40) | <code>.ends_with("::provider_defaults")</code> | WEAK STRING HEURISTIC | Validate the attached data owner and selected declaration. |

### `source-to-psi/driver/compile_product/providers/provider_declarations/record.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [record.rs:63](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/compile_product/providers/provider_declarations/record.rs#L63) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select the exact declaration and imported SourceId. |

### `source-to-psi/driver/declaration_usage.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [declaration_usage.rs:199](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/declaration_usage.rs#L199) | <code>.starts_with(crate::BuildStageSource::PROFILE_PREFIX)</code> | WEAK STRING HEURISTIC | Parse the spec's named CLI profile once through BuildStageSource::named_profile. Keep the free declaration span for execution. |

### `source-to-psi/driver/side_table_pipeline.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [side_table_pipeline.rs:173](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L173) | <code>.split_once("BuildProduct::Package")</code> | WEAK STRING HEURISTIC | Read the package product record from the parsed Build syntax tree. |
| [side_table_pipeline.rs:174](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L174) | <code>.split_once("name:")</code> | WEAK STRING HEURISTIC | Read the package product record from the parsed Build syntax tree. |
| [side_table_pipeline.rs:175](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L175) | <code>.strip_prefix('"')</code> | WEAK STRING HEURISTIC | Read the package product record from the parsed Build syntax tree. |
| [side_table_pipeline.rs:201](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L201) | <code>.rsplit('\n')</code> | WEAK STRING HEURISTIC | Resolve dependency operations and their local SymbolIds in the Build entry. |
| [side_table_pipeline.rs:203](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L203) | <code>.strip_prefix("mutable ")</code> | WEAK STRING HEURISTIC | Resolve dependency operations and their local SymbolIds in the Build entry. |
| [side_table_pipeline.rs:204](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L204) | <code>.strip_prefix("let ")</code> | WEAK STRING HEURISTIC | Resolve dependency operations and their local SymbolIds in the Build entry. |
| [side_table_pipeline.rs:205](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L205) | <code>.split([':', '=', ' '])</code> | WEAK STRING HEURISTIC | Resolve dependency operations and their local SymbolIds in the Build entry. |
| [side_table_pipeline.rs:211](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L211) | <code>.strip_prefix('"')</code> | WEAK STRING HEURISTIC | Resolve dependency operations and their local SymbolIds in the Build entry. |
| [side_table_pipeline.rs:250](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L250) | <code>.split_once(',')</code> | WEAK STRING HEURISTIC | Resolve dependency operations and their local SymbolIds in the Build entry. |
| [side_table_pipeline.rs:255](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L255) | <code>.trim_start_matches("@mutable")</code> | WEAK STRING HEURISTIC | Resolve dependency operations and their local SymbolIds in the Build entry. |
| [side_table_pipeline.rs:256](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L256) | <code>.trim_start_matches('@')</code> | WEAK STRING HEURISTIC | Resolve dependency operations and their local SymbolIds in the Build entry. |
| [side_table_pipeline.rs:260](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L260) | <code>.strip_prefix('"')</code> | WEAK STRING HEURISTIC | Resolve dependency operations and their local SymbolIds in the Build entry. |
| [side_table_pipeline.rs:261](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L261) | <code>.strip_suffix('"')</code> | WEAK STRING HEURISTIC | Resolve dependency operations and their local SymbolIds in the Build entry. |
| [side_table_pipeline.rs:283](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L283) | <code>.trim_start_matches("./")</code> | WEAK STRING HEURISTIC | Consume the parsed import root and filesystem path components. |
| [side_table_pipeline.rs:301](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L301) | <code>.strip_prefix("language/")</code> | WEAK STRING HEURISTIC | Consume the parsed import root and filesystem path components. |
| [side_table_pipeline.rs:302](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L302) | <code>.strip_prefix("build/")</code> | WEAK STRING HEURISTIC | Consume the parsed import root and filesystem path components. |
| [side_table_pipeline.rs:304](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L304) | <code>.starts_with("build/")</code> | WEAK STRING HEURISTIC | Consume the parsed import root and filesystem path components. |
| [side_table_pipeline.rs:312](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L312) | <code>.split('/')</code> | WEAK STRING HEURISTIC | Consume the parsed import root and filesystem path components. |
| [side_table_pipeline.rs:1183](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L1183) | <code>.ends_with(&format!("/{last}/mod.omg")</code> | WEAK STRING HEURISTIC | Removed filename inference. Stage 02 now selects an admitted SourceId. |
| [side_table_pipeline.rs:1186](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L1186) | <code>.starts_with(&format!("{root}/")</code> | WEAK STRING HEURISTIC | Removed filename inference. Stage 02 now selects an admitted SourceId. |
| [side_table_pipeline.rs:1222](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L1222) | <code>.find(&#124;binding&#124; binding.slot.starts_with(&format!("{target_name}::")</code> | WEAK STRING HEURISTIC | Select a TargetProfile slot and carry the implementation SymbolId to its SpecId. |
| [side_table_pipeline.rs:1229](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L1229) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select a TargetProfile slot and carry the implementation SymbolId to its SpecId. |
| [side_table_pipeline.rs:1288](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline.rs#L1288) | <code>.strip_prefix(&file.package_root)</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Display or emission of an already selected identity. |

### `source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/src/assembly/parse.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [parse.rs:282](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/src/assembly/parse.rs#L282) | <code>.ends_with("&#124;::Nat")</code> | WEAK STRING HEURISTIC | Accept exactly a parsed Nat path and its Descending view. Reject an unrelated owner ending in Nat. |

### `source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/src/declarations/data/nested.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [nested.rs:90](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/src/declarations/data/nested.rs#L90) | <code>.contains(&text.split_once("::")</code> | WEAK STRING HEURISTIC | Only qualify a local nominal root from SourceLocator. An imported alias cannot select a nested declaration. |

### `source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/src/token_input/file_qualifiers.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [file_qualifiers.rs:190](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/src/token_input/file_qualifiers.rs#L190) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Check the complete locator and Build binding at the source. |
| [file_qualifiers.rs:191](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/src/token_input/file_qualifiers.rs#L191) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Check the complete locator and Build binding at the source. |

### `source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [bodies.rs:924](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L924) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Resolve the alias component in the importer and retain the bound file. |
| [bodies.rs:925](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L925) | <code>.strip_suffix('&#124;')</code> | WEAK STRING HEURISTIC | Resolve the alias component in the importer and retain the bound file. |
| [bodies.rs:1410](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L1410) | <code>.starts_with('\'')</code> | WEAK STRING HEURISTIC | Use the parser’s separate lifetime argument list and enumerate only actual TypeReferenceHandle values. Do not infer a lifetime from its spelling. |
| [bodies.rs:1530](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L1530) | <code>.starts_with('\'')</code> | WEAK STRING HEURISTIC | Use the parser’s separate lifetime argument list and enumerate only actual TypeReferenceHandle values. Do not infer a lifetime from its spelling. |
| [bodies.rs:1598](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L1598) | <code>.starts_with('\'')</code> | WEAK STRING HEURISTIC | Use the parser’s separate lifetime argument list and enumerate only actual TypeReferenceHandle values. Do not infer a lifetime from its spelling. |
| [bodies.rs:1889](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L1889) | <code>.starts_with('\'')</code> | WEAK STRING HEURISTIC | Use the parser’s separate lifetime argument list and enumerate only actual TypeReferenceHandle values. Do not infer a lifetime from its spelling. |
| [bodies.rs:1914](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L1914) | <code>.starts_with('\'')</code> | WEAK STRING HEURISTIC | Use the parser’s separate lifetime argument list and enumerate only actual TypeReferenceHandle values. Do not infer a lifetime from its spelling. |
| [bodies.rs:1983](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L1983) | <code>.starts_with('\'')</code> | WEAK STRING HEURISTIC | Use the parser’s separate lifetime argument list and enumerate only actual TypeReferenceHandle values. Do not infer a lifetime from its spelling. |
| [bodies.rs:2005](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L2005) | <code>.starts_with('&#124;')</code> | WEAK STRING HEURISTIC | Resolve the explicit SourceLocator alias against the importer. |
| [bodies.rs:2930](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L2930) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Resolve the SourceLocator and verify the imported Build declaration. |
| [bodies.rs:2931](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L2931) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Resolve the SourceLocator and verify the imported Build declaration. |
| [bodies.rs:2973](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L2973) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Resolve the SourceLocator and verify the imported Build declaration. |
| [bodies.rs:2974](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L2974) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Resolve the SourceLocator and verify the imported Build declaration. |
| [bodies.rs:3093](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L3093) | <code>.starts_with('&#124;')</code> | WEAK STRING HEURISTIC | Resolve the explicit SourceLocator alias against the importer. |
| [bodies.rs:3384](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L3384) | <code>.strip_suffix(segments[1])</code> | WEAK STRING HEURISTIC | Compare the carrier SymbolId with the resolved owner of the variant. |
| [bodies.rs:3385](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L3385) | <code>.strip_suffix("::")</code> | WEAK STRING HEURISTIC | Compare the carrier SymbolId with the resolved owner of the variant. |

### `source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [declarations.rs:81](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L81) | <code>.strip_prefix(&file.package_root)</code> | WEAK STRING HEURISTIC | Select authenticated BundledFile variants and the admitted prelude module path. |
| [declarations.rs:145](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L145) | <code>.strip_prefix(&file.package_root)</code> | WEAK STRING HEURISTIC | Select authenticated BundledFile variants and the admitted prelude module path. |
| [declarations.rs:149](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L149) | <code>.ends_with("/math/nat.omg")</code> | WEAK STRING HEURISTIC | Select authenticated BundledFile variants and the admitted prelude module path. |
| [declarations.rs:153](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L153) | <code>.starts_with("authority/")</code> | WEAK STRING HEURISTIC | Select authenticated BundledFile variants and the admitted prelude module path. |
| [declarations.rs:156](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L156) | <code>.ends_with("/memory/unsafe.omg")</code> | WEAK STRING HEURISTIC | Select authenticated BundledFile variants and the admitted prelude module path. |
| [declarations.rs:158](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L158) | <code>.ends_with("/process/process_exit.omg")</code> | WEAK STRING HEURISTIC | Select authenticated BundledFile variants and the admitted prelude module path. |
| [declarations.rs:164](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L164) | <code>.ends_with("/proof/foundation.omg")</code> | WEAK STRING HEURISTIC | Select authenticated BundledFile variants and the admitted prelude module path. |
| [declarations.rs:504](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L504) | <code>.strip_prefix("language/core/")</code> | WEAK STRING HEURISTIC | Match path components and the exact selected SourceId. |
| [declarations.rs:505](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L505) | <code>.strip_prefix("build/")</code> | WEAK STRING HEURISTIC | Match path components and the exact selected SourceId. |
| [declarations.rs:890](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L890) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the bound member and declaring trait symbol with its signature ordinal. |
| [declarations.rs:1180](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L1180) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Parse a SourceLocator and index the member under the resolved owner. |
| [declarations.rs:1257](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L1257) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use the declared owner and member of a SourceLocator. Refuse an unknown owner. |
| [declarations.rs:1356](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L1356) | <code>.ends_with("::provider_defaults")</code> | WEAK STRING HEURISTIC | Use the parsed entry state token and record the attached machine’s owner SymbolId. |
| [declarations.rs:1440](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/declarations.rs#L1440) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the parsed entry state token and record the attached machine’s owner SymbolId. |

### `source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/symbols.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [symbols.rs:1114](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/symbols.rs#L1114) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Resolve SourceLocator aliases in the importer, then traverse member SymbolIds. |
| [symbols.rs:1115](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/symbols.rs#L1115) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Resolve SourceLocator aliases in the importer, then traverse member SymbolIds. |
| [symbols.rs:1145](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/symbols.rs#L1145) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Resolve SourceLocator aliases in the importer, then traverse member SymbolIds. |
| [symbols.rs:1146](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/symbols.rs#L1146) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Resolve SourceLocator aliases in the importer, then traverse member SymbolIds. |
| [symbols.rs:1152](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/symbols.rs#L1152) | <code>.split("::")</code> | WEAK STRING HEURISTIC | Resolve SourceLocator aliases in the importer, then traverse member SymbolIds. |
| [symbols.rs:1167](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/symbols.rs#L1167) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Resolve SourceLocator aliases in the importer, then traverse member SymbolIds. |
| [symbols.rs:1168](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/symbols.rs#L1168) | <code>.strip_suffix('&#124;')</code> | WEAK STRING HEURISTIC | Resolve SourceLocator aliases in the importer, then traverse member SymbolIds. |
| [symbols.rs:1467](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/symbols.rs#L1467) | <code>.split("::")</code> | WEAK STRING HEURISTIC | Use SourceLocator at the syntax boundary. Validate the entire path and hand all components to scoped symbol lookup, preserving the import alias. |
| [symbols.rs:1488](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/symbols.rs#L1488) | <code>.split("::")</code> | WEAK STRING HEURISTIC | Use SourceLocator at the syntax boundary. Validate the entire path and hand all components to scoped symbol lookup, preserving the import alias. |
| [symbols.rs:1512](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/symbols.rs#L1512) | <code>.split("::")</code> | WEAK STRING HEURISTIC | Use SourceLocator at the syntax boundary. Validate the entire path and hand all components to scoped symbol lookup, preserving the import alias. |

### `source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [side_table.rs:135](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L135) | <code>.split_once("::")</code> | WEAK STRING HEURISTIC | Use ProgramEntrySlotName or resolved static descriptors. Remove the inferred alias cache. |
| [side_table.rs:159](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L159) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Use ProgramEntrySlotName or resolved static descriptors. Remove the inferred alias cache. |
| [side_table.rs:665](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L665) | <code>.trim_start_matches('\'') .trim_start_matches('\'')</code> | WEAK STRING HEURISTIC | Resolve lifetime parameters by binder position and compare LifetimeBinding values. |
| [side_table.rs:1657](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L1657) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select a unique exact data symbol. |
| [side_table.rs:1664](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L1664) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the file SourceId before exact data symbol lookup. |
| [side_table.rs:1730](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L1730) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the variant SymbolId to get its owner and ordinal. |
| [side_table.rs:1757](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L1757) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the variant SymbolId to get its owner and ordinal. |
| [side_table.rs:1997](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L1997) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | The resolved variant already records its owner. |
| [side_table.rs:2224](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L2224) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select IntrinsicDeclaration by the resolved SymbolId. Match mathematical declarations by the same ID. |
| [side_table.rs:2314](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L2314) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use SymbolId for trait ancestry, conformance aliases and satisfied traits, and the resolved method ordinal for callbacks. |
| [side_table.rs:2330](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L2330) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use SymbolId for trait ancestry, conformance aliases and satisfied traits, and the resolved method ordinal for callbacks. |
| [side_table.rs:2415](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L2415) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use SymbolId for trait ancestry, conformance aliases and satisfied traits, and the resolved method ordinal for callbacks. |
| [side_table.rs:2570](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L2570) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use Stage 02’s implemented trait SymbolId. |
| [side_table.rs:2791](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L2791) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use SymbolId for trait ancestry, conformance aliases and satisfied traits, and the resolved method ordinal for callbacks. |
| [side_table.rs:3082](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L3082) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use SymbolId for trait ancestry, conformance aliases and satisfied traits, and the resolved method ordinal for callbacks. |
| [side_table.rs:3120](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L3120) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use SymbolId for trait ancestry, conformance aliases and satisfied traits, and the resolved method ordinal for callbacks. |
| [side_table.rs:3121](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L3121) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use SymbolId for trait ancestry, conformance aliases and satisfied traits, and the resolved method ordinal for callbacks. |
| [side_table.rs:3181](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L3181) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the attached owner SymbolId and the entry token retained by the parser. |
| [side_table.rs:3810](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L3810) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use SymbolId for trait ancestry, conformance aliases and satisfied traits, and the resolved method ordinal for callbacks. |
| [side_table.rs:3812](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L3812) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use SymbolId for trait ancestry, conformance aliases and satisfied traits, and the resolved method ordinal for callbacks. |
| [side_table.rs:3994](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L3994) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the fixed array's resolved symbol for constant values and callable result signatures. |
| [side_table.rs:4270](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L4270) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select IntrinsicDeclaration by the resolved SymbolId. Match mathematical declarations by the same ID. |
| [side_table.rs:5086](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L5086) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Record the domain SymbolId per type occurrence and constraint ordinal. Compare the IDs. |
| [side_table.rs:5271](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L5271) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Record the domain SymbolId per type occurrence and constraint ordinal. Compare the IDs. |
| [side_table.rs:5277](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L5277) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Record the domain SymbolId per type occurrence and constraint ordinal. Compare the IDs. |
| [side_table.rs:5534](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L5534) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Join the exact callable and alias symbols to their ItemHandles before checking ensures. |
| [side_table.rs:5622](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L5622) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Record the domain SymbolId per type occurrence and constraint ordinal. Compare the IDs. |
| [side_table.rs:5654](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L5654) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Record the domain SymbolId per type occurrence and constraint ordinal. Compare the IDs. |
| [side_table.rs:5664](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L5664) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select IntrinsicDeclaration by the resolved SymbolId. Match mathematical declarations by the same ID. |
| [side_table.rs:5942](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L5942) | <code>.trim_start_matches('\'')</code> | WEAK STRING HEURISTIC | Resolve lifetime parameters by binder position and compare LifetimeBinding values. |
| [side_table.rs:5943](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L5943) | <code>.trim_start_matches('\'')</code> | WEAK STRING HEURISTIC | Resolve lifetime parameters by binder position and compare LifetimeBinding values. |
| [side_table.rs:6537](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L6537) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select IntrinsicDeclaration by the resolved SymbolId. Match mathematical declarations by the same ID. |
| [side_table.rs:6559](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L6559) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select IntrinsicDeclaration by the resolved SymbolId. Match mathematical declarations by the same ID. |
| [side_table.rs:6681](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L6681) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Supply the resolved variant from its owner and ordinal to locator inference. |
| [side_table.rs:6780](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L6780) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved receiver or the member’s declaring SymbolId and signature ordinal. Delete source guessing and nearest-number selection. |
| [side_table.rs:6804](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L6804) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved variant symbol and its declaration ordinal. |
| [side_table.rs:6832](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L6832) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved receiver or the member’s declaring SymbolId and signature ordinal. Delete source guessing and nearest-number selection. |
| [side_table.rs:6842](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L6842) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved receiver or the member’s declaring SymbolId and signature ordinal. Delete source guessing and nearest-number selection. |
| [side_table.rs:7001](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L7001) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select IntrinsicDeclaration by the resolved SymbolId. Match mathematical declarations by the same ID. |
| [side_table.rs:7143](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L7143) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select IntrinsicDeclaration by the resolved SymbolId. Match mathematical declarations by the same ID. |
| [side_table.rs:7289](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L7289) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use the resolved variant symbol and its declaration ordinal. |
| [side_table.rs:7290](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L7290) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved variant symbol and its declaration ordinal. |
| [side_table.rs:7399](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L7399) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select IntrinsicDeclaration by the resolved SymbolId. Match mathematical declarations by the same ID. |
| [side_table.rs:7570](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L7570) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved receiver or the member’s declaring SymbolId and signature ordinal. Delete source guessing and nearest-number selection. |
| [side_table.rs:8320](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L8320) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved receiver or the member’s declaring SymbolId and signature ordinal. Delete source guessing and nearest-number selection. |
| [side_table.rs:8335](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L8335) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved receiver or the member’s declaring SymbolId and signature ordinal. Delete source guessing and nearest-number selection. |
| [side_table.rs:8357](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L8357) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved receiver or the member’s declaring SymbolId and signature ordinal. Delete source guessing and nearest-number selection. |
| [side_table.rs:8371](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L8371) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved receiver or the member’s declaring SymbolId and signature ordinal. Delete source guessing and nearest-number selection. |
| [side_table.rs:8390](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L8390) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved receiver or the member’s declaring SymbolId and signature ordinal. Delete source guessing and nearest-number selection. |
| [side_table.rs:8429](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L8429) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Dispatch only on the resolved BuildCall::Service route. |
| [side_table.rs:8656](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L8656) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select IntrinsicDeclaration by the resolved SymbolId. Match mathematical declarations by the same ID. |
| [side_table.rs:8705](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L8705) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select IntrinsicDeclaration by the resolved SymbolId. Match mathematical declarations by the same ID. |
| [side_table.rs:8718](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L8718) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select IntrinsicDeclaration by the resolved SymbolId. Match mathematical declarations by the same ID. |
| [side_table.rs:8748](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/side_table.rs#L8748) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select IntrinsicDeclaration by the resolved SymbolId. Match mathematical declarations by the same ID. |

### `source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [side_table_preparation.rs:1289](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs#L1289) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use resolved declaration and binder symbols and trait signature ordinals through preparation. |
| [side_table_preparation.rs:1342](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs#L1342) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use resolved declaration and binder symbols and trait signature ordinals through preparation. |
| [side_table_preparation.rs:1801](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs#L1801) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use resolved declaration and binder symbols and trait signature ordinals through preparation. |
| [side_table_preparation.rs:2629](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs#L2629) | <code>.ends_with("f32")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [side_table_preparation.rs:2630](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs#L2630) | <code>.ends_with("f64")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [side_table_preparation.rs:2639](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs#L2639) | <code>.trim_end_matches("f32")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [side_table_preparation.rs:2640](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs#L2640) | <code>.trim_end_matches("f64")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [side_table_preparation.rs:3271](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs#L3271) | <code>.starts_with("layout_query:")</code> | WEAK STRING HEURISTIC | Check the DeferredLayout variant. |
| [side_table_preparation.rs:4912](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs#L4912) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Keep the complete qualifier or use the static argument SymbolId. |
| [side_table_preparation.rs:5624](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs#L5624) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Keep the complete qualifier or use the static argument SymbolId. |
| [side_table_preparation.rs:5732](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs#L5732) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Keep the complete qualifier or use the static argument SymbolId. |
| [side_table_preparation.rs:5780](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs#L5780) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Read the resolved static argument SymbolId and its prepared constant. |

### `source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/access.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [access.rs:51](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/access.rs#L51) | <code>.split_once("::")</code> | WEAK STRING HEURISTIC | Consume a validated SourceLocator or a segmented name. Require the exact importing source, import root, module and member. |
| [access.rs:163](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/access.rs#L163) | <code>.split("::")</code> | WEAK STRING HEURISTIC | Resolve the policy argument in Stage 02. Select the exact machine item or the trait owner and signature ordinal, then check package and source scope. |
| [access.rs:376](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/access.rs#L376) | <code>.split_once("::")</code> | WEAK STRING HEURISTIC | Carry the selected trait owner alongside its schema at construction. Intern it directly. |
| [access.rs:665](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/access.rs#L665) | <code>.rsplit_once('@')</code> | WEAK STRING HEURISTIC | Use the recorded carrier SymbolId and require an exact domain owner. |

### `source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [bodies.rs:1185](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L1185) | <code>.trim_end_matches("f32")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [bodies.rs:1186](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L1186) | <code>.trim_end_matches("f64")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [bodies.rs:1211](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L1211) | <code>.starts_with(&format!("{}&lt;", src_record.identity)</code> | WEAK STRING HEURISTIC | Check the declaration owning the concrete StructuralTypeId in data_instances. |
| [bodies.rs:3280](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L3280) | <code>.ends_with("f32")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [bodies.rs:3282](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L3282) | <code>.ends_with("f64")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [bodies.rs:3292](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L3292) | <code>.trim_end_matches("f32")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [bodies.rs:3293](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L3293) | <code>.trim_end_matches("f64")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [bodies.rs:4179](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L4179) | <code>.trim_end_matches("f32")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [bodies.rs:4180](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L4180) | <code>.trim_end_matches("f64")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [bodies.rs:4201](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L4201) | <code>.trim_end_matches("f32")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [bodies.rs:4202](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L4202) | <code>.trim_end_matches("f64")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [bodies.rs:4785](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L4785) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use selected expression symbols, closed call targets, state symbols and the resolved callback parameter ordinal. Compare domain symbols independently. |
| [bodies.rs:5053](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L5053) | <code>.rsplit_once("&#124;::")</code> | WEAK STRING HEURISTIC | Use selected expression symbols, closed call targets, state symbols and the resolved callback parameter ordinal. Compare domain symbols independently. |
| [bodies.rs:5073](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L5073) | <code>.rsplit_once("&#124;::")</code> | WEAK STRING HEURISTIC | Use selected expression symbols, closed call targets, state symbols and the resolved callback parameter ordinal. Compare domain symbols independently. |
| [bodies.rs:5076](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L5076) | <code>.starts_with('&#124;')</code> | WEAK STRING HEURISTIC | Use selected expression symbols, closed call targets, state symbols and the resolved callback parameter ordinal. Compare domain symbols independently. |
| [bodies.rs:5101](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L5101) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use selected expression symbols, closed call targets, state symbols and the resolved callback parameter ordinal. Compare domain symbols independently. |
| [bodies.rs:5685](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L5685) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the variant SymbolId and ordinal within the selected StructuralTypeId, or an exact local member on that record. |
| [bodies.rs:6069](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L6069) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the variant SymbolId and ordinal within the selected StructuralTypeId, or an exact local member on that record. |
| [bodies.rs:7604](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L7604) | <code>.strip_prefix("value_index::")</code> | WEAK STRING HEURISTIC | Store the value parameter ordinal on the erased field. Check the owning ItemHandle and parameter kind. |
| [bodies.rs:8012](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L8012) | <code>.strip_prefix("b:")</code> | WEAK STRING HEURISTIC | Replace the scalar and aggregate text parser with typed PreparedPayload dispatch. |
| [bodies.rs:8025](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L8025) | <code>.strip_prefix("i:")</code> | WEAK STRING HEURISTIC | Replace the scalar and aggregate text parser with typed PreparedPayload dispatch. |
| [bodies.rs:8040](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L8040) | <code>.strip_prefix("string:")</code> | WEAK STRING HEURISTIC | Replace the scalar and aggregate text parser with typed PreparedPayload dispatch. |
| [bodies.rs:8074](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L8074) | <code>.strip_prefix("record:")</code> | WEAK STRING HEURISTIC | Replace the scalar and aggregate text parser with typed PreparedPayload dispatch. |
| [bodies.rs:8120](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L8120) | <code>.strip_prefix("array:[")</code> | WEAK STRING HEURISTIC | Replace the scalar and aggregate text parser with typed PreparedPayload dispatch. |
| [bodies.rs:8121](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L8121) | <code>.strip_suffix(']')</code> | WEAK STRING HEURISTIC | Replace the scalar and aggregate text parser with typed PreparedPayload dispatch. |
| [bodies.rs:8201](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L8201) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use the selected type or expression symbol and TypeId, with exact primitive declarations. |
| [bodies.rs:8308](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L8308) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Select reflection primitives by intrinsic ID and subject and visitor declarations by their bound SymbolId. |
| [bodies.rs:8340](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L8340) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Select reflection primitives by intrinsic ID and subject and visitor declarations by their bound SymbolId. |
| [bodies.rs:8376](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L8376) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Select reflection primitives by intrinsic ID and subject and visitor declarations by their bound SymbolId. |
| [bodies.rs:8873](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L8873) | <code>.ends_with("::fence")</code> | WEAK STRING HEURISTIC | Use IntrinsicDeclaration for installed Atomic, fence and the integer width constructors. |
| [bodies.rs:9213](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L9213) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use IntrinsicDeclaration::IntegerCarrier or IntegerBounds on the selected query. |
| [bodies.rs:9358](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L9358) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Carry the resolved domain symbol through slots and expression lowering. |
| [bodies.rs:9386](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L9386) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the issuer plan on the resolved access policy. |
| [bodies.rs:9393](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L9393) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the issuer plan on the resolved access policy. |
| [bodies.rs:9486](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L9486) | <code>.starts_with('&#124;')</code> | WEAK STRING HEURISTIC | Check the variant owner against the subject record owner and use the declaration ordinal. |
| [bodies.rs:9491](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L9491) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Check the variant owner against the subject record owner and use the declaration ordinal. |
| [bodies.rs:9495](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L9495) | <code>.split(['&lt;', '@'])</code> | WEAK STRING HEURISTIC | Check the variant owner against the subject record owner and use the declaration ordinal. |
| [bodies.rs:9761](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/bodies.rs#L9761) | <code>.starts_with('&#124;')</code> | WEAK STRING HEURISTIC | Use SourceLocator to retain the qualified call spelling in source reporting. Machine selection consumes IDs separately. |

### `source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/build_ops.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [build_ops.rs:181](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/build_ops.rs#L181) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Replace the name parser with the BuildCall route from Stage 02. |
| [build_ops.rs:193](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/build_ops.rs#L193) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Replace the name parser with the BuildCall route from Stage 02. |

### `source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [context.rs:753](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L753) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved service declaration SymbolId and ServiceId table. |
| [context.rs:811](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L811) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved service declaration SymbolId and ServiceId table. |
| [context.rs:2262](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L2262) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Remove the import-stripping fallback and resolve the exact call or boundary member. |
| [context.rs:2263](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L2263) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Remove the import-stripping fallback and resolve the exact call or boundary member. |
| [context.rs:2289](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L2289) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Remove the import-stripping fallback and resolve the exact call or boundary member. |
| [context.rs:2290](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L2290) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Remove the import-stripping fallback and resolve the exact call or boundary member. |
| [context.rs:2431](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L2431) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Match the resolver’s declared domain name by SymbolId. |
| [context.rs:2564](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L2564) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Require a unique ItemHandle for the complete declaration. |
| [context.rs:2566](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L2566) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Require a unique ItemHandle for the complete declaration. |
| [context.rs:2583](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L2583) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Require an exact, unambiguous domain ItemHandle. |
| [context.rs:2596](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L2596) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Require an exact, unambiguous domain ItemHandle. |
| [context.rs:2606](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L2606) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use exact domain lookup and the built-in policy catalog. |
| [context.rs:2611](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L2611) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use exact domain lookup and the built-in policy catalog. |
| [context.rs:2922](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L2922) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use the resolved call selection. Qualified calls can no longer fall through to an unrelated free method. |
| [context.rs:3048](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L3048) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Return the constraint’s resolved domain SymbolId, excluding numeric policies by their intrinsic IDs. |
| [context.rs:3298](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L3298) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved constraint ordinal, domain declaration and subject type. |
| [context.rs:5542](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/context.rs#L5542) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select the intrinsic policy on the constraint symbol. |

### `source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [contracts.rs:614](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L614) | <code>.strip_prefix("value_index::")</code> | WEAK STRING HEURISTIC | Store the value parameter ordinal on the erased field. Check the owning ItemHandle and parameter kind. |
| [contracts.rs:1542](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L1542) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the constraint to its domain and subject type before expanding predicates. |
| [contracts.rs:1839](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L1839) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the constraint to its domain and subject type before expanding predicates. |
| [contracts.rs:1863](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L1863) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the constraint to its domain and subject type before expanding predicates. |
| [contracts.rs:1904](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L1904) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the constraint to its domain and subject type before expanding predicates. |
| [contracts.rs:2054](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L2054) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Join the satisfied trait SymbolId recorded for this clause by Stage 02. |
| [contracts.rs:2067](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L2067) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Join the satisfied trait SymbolId recorded for this clause by Stage 02. |
| [contracts.rs:2223](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L2223) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the variant SymbolId and ordinal within the selected StructuralTypeId, or an exact local member on that record. |
| [contracts.rs:2335](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L2335) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved trait bound and conformance item. |
| [contracts.rs:2341](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L2341) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the resolved trait bound and conformance item. |
| [contracts.rs:2735](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L2735) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the argument’s resolved expression or type symbol and its ItemHandle for the constant. |
| [contracts.rs:2741](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L2741) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the argument’s resolved expression or type symbol and its ItemHandle for the constant. |
| [contracts.rs:2860](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L2860) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the machine plan, conformance ItemHandle and implemented trait SymbolId. |
| [contracts.rs:2867](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L2867) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the machine plan, conformance ItemHandle and implemented trait SymbolId. |
| [contracts.rs:3489](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L3489) | <code>.ends_with("f32")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [contracts.rs:3539](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L3539) | <code>.ends_with("f32")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [contracts.rs:3541](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L3541) | <code>.ends_with("f64")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [contracts.rs:3549](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L3549) | <code>.trim_end_matches("f32")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [contracts.rs:3550](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L3550) | <code>.trim_end_matches("f64")</code> | WEAK STRING HEURISTIC | Read FloatLiteral::landing and the contextual float type. Preserve the materialized format and round directly to its carrier. |
| [contracts.rs:4301](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L4301) | <code>.strip_prefix("value_index::")</code> | WEAK STRING HEURISTIC | Store the value parameter ordinal on the erased field. Check the owning ItemHandle and parameter kind. |
| [contracts.rs:4466](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L4466) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Check IntrinsicDeclaration::FixedWidthInteger on the resolved expression. |
| [contracts.rs:4719](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L4719) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Remove the leaf-name helper. Consult the resolved call target and its IntrinsicDeclaration. |
| [contracts.rs:4826](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L4826) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Obtain the intrinsic from the resolved symbol and authenticated core source, including the declared variant or attached owner. |
| [contracts.rs:4832](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L4832) | <code>.split_once("::")</code> | WEAK STRING HEURISTIC | Obtain the intrinsic from the resolved symbol and authenticated core source, including the declared variant or attached owner. |
| [contracts.rs:5626](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L5626) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | CallRouteKind distinguishes contract predicates and parameter projections. Resolve the parameter SymbolId and the projected TraitMethodId. |
| [contracts.rs:5765](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L5765) | <code>.ends_with("FloatMeaning")</code> | WEAK STRING HEURISTIC | Obtain the intrinsic from the resolved symbol and authenticated core source, including the declared variant or attached owner. |
| [contracts.rs:5829](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L5829) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Obtain the intrinsic from the resolved symbol and authenticated core source, including the declared variant or attached owner. |
| [contracts.rs:5956](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L5956) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use the selected type or expression symbol and TypeId, with exact primitive declarations. |
| [contracts.rs:6949](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L6949) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Retain the authored type spelling for diagnostics. Natural casts use the target’s intrinsic ID. |
| [contracts.rs:6978](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L6978) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Compare resolved domain SymbolIds on argument and formal, including projected fields. |
| [contracts.rs:7415](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L7415) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Check the resolved Identity declaration and static argument descriptor. Compare numeric and content types by intrinsic enum. |
| [contracts.rs:7419](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L7419) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Check the resolved Identity declaration and static argument descriptor. Compare numeric and content types by intrinsic enum. |
| [contracts.rs:7425](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts.rs#L7425) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Check the resolved Identity declaration and static argument descriptor. Compare numeric and content types by intrinsic enum. |

### `source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts/content.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [content.rs:184](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts/content.rs#L184) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the constructor and the return type to the same authenticated content data symbol. Compare the carrier and result TypeIds. |
| [content.rs:211](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts/content.rs#L211) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the constructor and the return type to the same authenticated content data symbol. Compare the carrier and result TypeIds. |
| [content.rs:264](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts/content.rs#L264) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Compare the projector's attached owner SymbolId with the selected domain symbol. |
| [content.rs:268](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/contracts/content.rs#L268) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Compare the projector's attached owner SymbolId with the selected domain symbol. |

### `source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [declarations.rs:805](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L805) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Match the implemented trait SymbolId and BoundaryMachineId. |
| [declarations.rs:1810](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L1810) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Resolve the constraint’s domain symbol and read its IntrinsicDeclaration policy. |
| [declarations.rs:2021](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L2021) | <code>.rsplit("::") .ends_with(&suffix)</code> | WEAK STRING HEURISTIC | Use the referenced machine SymbolId set. |
| [declarations.rs:2025](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L2025) | <code>.ends_with(&suffix)</code> | WEAK STRING HEURISTIC | Use the referenced machine SymbolId set. |
| [declarations.rs:2034](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L2034) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use TraitMethodId from the call expression. |
| [declarations.rs:2038](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L2038) | <code>.ends_with(&format!("::{qualified}")</code> | WEAK STRING HEURISTIC | Use TraitMethodId from the call expression. |
| [declarations.rs:2411](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L2411) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Join the resolved trait and method ordinal. Remove wildcard import matching. |
| [declarations.rs:2415](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L2415) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Join the resolved trait and method ordinal. Remove wildcard import matching. |
| [declarations.rs:2432](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L2432) | <code>.starts_with('&#124;') .ends_with('&#124;')</code> | WEAK STRING HEURISTIC | Remove wildcard import matching. |
| [declarations.rs:2622](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L2622) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use static argument descriptors, selected call targets and resolved expression symbols. |
| [declarations.rs:2764](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L2764) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Look up the implemented trait by SymbolId before selecting its requirement. |
| [declarations.rs:2806](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L2806) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use the implemented trait SymbolId for the crash contract. |
| [declarations.rs:2997](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L2997) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Use IntrinsicDeclaration for installed Atomic, fence and the integer width constructors. |
| [declarations.rs:3525](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L3525) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Index by TraitMethodId from typing. |
| [declarations.rs:3530](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L3530) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Index by TraitMethodId from typing. |
| [declarations.rs:3531](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L3531) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Index by TraitMethodId from typing. |

### `source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/indexed/evidence.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [evidence.rs:292](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/indexed/evidence.rs#L292) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use the resolved constructor ordinal within its declared sum. |

### `source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/native_services.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [native_services.rs:112](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/native_services.rs#L112) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Preserve the complete declared service reach path in the service schema. |
| [native_services.rs:219](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/native_services.rs#L219) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use owner and signature ordinal to locate BoundaryMachineId. |

### `source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [side_table_lowering.rs:490](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs#L490) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use RequirementName with a complete owner. |
| [side_table_lowering.rs:553](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs#L553) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use RequirementName with a complete owner. |
| [side_table_lowering.rs:1246](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs#L1246) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use BoundaryMachineId and the authenticated float catalog's operand and result carriers. Removed the fallback parser. |
| [side_table_lowering.rs:1251](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs#L1251) | <code>.strip_prefix('I')</code> | WEAK STRING HEURISTIC | Use BoundaryMachineId and the authenticated float catalog's operand and result carriers. Removed the fallback parser. |
| [side_table_lowering.rs:1254](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs#L1254) | <code>.strip_prefix('U')</code> | WEAK STRING HEURISTIC | Use BoundaryMachineId and the authenticated float catalog's operand and result carriers. Removed the fallback parser. |
| [side_table_lowering.rs:1259](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs#L1259) | <code>.strip_prefix("from_")</code> | WEAK STRING HEURISTIC | Use BoundaryMachineId and the authenticated float catalog's operand and result carriers. Removed the fallback parser. |
| [side_table_lowering.rs:1675](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs#L1675) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Compare the type reference symbol and the implemented trait SymbolId. |
| [side_table_lowering.rs:1696](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs#L1696) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Compare the type reference symbol and the implemented trait SymbolId. |
| [side_table_lowering.rs:2805](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs#L2805) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Use BoundaryMachineId and the authenticated float catalog's operand and result carriers. Removed the fallback parser. |
| [side_table_lowering.rs:2811](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs#L2811) | <code>.strip_prefix("from_")</code> | WEAK STRING HEURISTIC | Use BoundaryMachineId and the authenticated float catalog's operand and result carriers. Removed the fallback parser. |
| [side_table_lowering.rs:3026](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/side_table_lowering.rs#L3026) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Select the integer constructor by intrinsic ID and the width argument by parameter symbol. |

### `source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/structural_laws.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [structural_laws.rs:258](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/structural_laws.rs#L258) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Match the case symbol and its owner and ordinal. |
| [structural_laws.rs:313](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/structural_laws.rs#L313) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Validate the variant owner symbol against the proof carrier and use the declaration ordinal. |

### `source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/proofs/equality/equality.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [equality.rs:689](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/proofs/equality/equality.rs#L689) | <code>.rsplit(['.', ':', '\\'])</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Render the unproved field path after equality proof search has failed. |

### `source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/storage/places/loans/sources.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [sources.rs:349](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/storage/places/loans/sources.rs#L349) | <code>.ends_with("the descriptor has no established value at this point")</code> | WEAK STRING HEURISTIC | Select Unestablished or Unavailable using DescriptorReadError from symbolic origin analysis. Keep the text only in the diagnostic. |

### `source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/verdict/diagnostics.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [diagnostics.rs:98](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/verdict/diagnostics.rs#L98) | <code>.ends_with('.')</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Display or emission of an already selected identity. |

### `source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/verdict/examination.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [examination.rs:468](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/verdict/examination.rs#L468) | <code>.starts_with("does not follow from the premises in scope")</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | After the verdict, append a concrete counterexample to the displayed refusal. This does not affect approval, denial or obligation identity. |

### `source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/production/accepted.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [accepted.rs:44](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/production/accepted.rs#L44) | <code>.strip_prefix(&prefix)</code> | WEAK STRING HEURISTIC | Select the installed BuildProtocolOperation by BoundaryMachineId. |
| [accepted.rs:48](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/production/accepted.rs#L48) | <code>.rsplit_once(&qualified)</code> | WEAK STRING HEURISTIC | Select the installed BuildProtocolOperation by BoundaryMachineId. |
| [accepted.rs:145](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/production/accepted.rs#L145) | <code>.split('#')</code> | WEAK STRING HEURISTIC | Dispatch on the operation enum stored by lowering. |

### `source-to-psi/representations/prepared-source/side_table.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [side_table.rs:792](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/prepared-source/side_table.rs#L792) | <code>.strip_prefix("array:[") .strip_suffix(']')</code> | WEAK STRING HEURISTIC | Read an indexed array element from the typed payload. |
| [side_table.rs:807](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/prepared-source/side_table.rs#L807) | <code>.strip_prefix("record:")</code> | WEAK STRING HEURISTIC | Look up the exact field in the prepared record payload. |
| [side_table.rs:809](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/prepared-source/side_table.rs#L809) | <code>.strip_suffix('}')</code> | WEAK STRING HEURISTIC | Look up the exact field in the prepared record payload. |
| [side_table.rs:1671](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/prepared-source/side_table.rs#L1671) | <code>.strip_prefix("u:")</code> | WEAK STRING HEURISTIC | Remove the text decoder. Lower array and record children from typed constant payloads. |
| [side_table.rs:1674](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/prepared-source/side_table.rs#L1674) | <code>.strip_prefix("i:")</code> | WEAK STRING HEURISTIC | Remove the text decoder. Lower array and record children from typed constant payloads. |
| [side_table.rs:1677](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/prepared-source/side_table.rs#L1677) | <code>.strip_prefix("b:")</code> | WEAK STRING HEURISTIC | Remove the text decoder. Lower array and record children from typed constant payloads. |
| [side_table.rs:1684](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/prepared-source/side_table.rs#L1684) | <code>.strip_prefix("f:")</code> | WEAK STRING HEURISTIC | Remove the text decoder. Lower array and record children from typed constant payloads. |
| [side_table.rs:1689](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/prepared-source/side_table.rs#L1689) | <code>.strip_prefix("c:")</code> | WEAK STRING HEURISTIC | Remove the text decoder. Lower array and record children from typed constant payloads. |

### `source-to-psi/representations/published_target_program.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [published_target_program.rs:148](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/published_target_program.rs#L148) | <code>.ends_with("process/process_exit.omg")</code> | WEAK STRING HEURISTIC | Require the installed ProcessExit declaration with verified source bytes. |

### `source-to-psi/representations/symbol-resolved-trees/declarations/declaration_selection/product_operands.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [product_operands.rs:362](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/declarations/declaration_selection/product_operands.rs#L362) | <code>.strip_prefix('&#124;') .split_once('&#124;')</code> | WEAK STRING HEURISTIC | Read the explicit alias from SourceLocator. |
| [product_operands.rs:363](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/declarations/declaration_selection/product_operands.rs#L363) | <code>.starts_with("::")</code> | WEAK STRING HEURISTIC | Read the explicit alias from SourceLocator. |

### `source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [lookup.rs:235](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L235) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Parse the entire owner and require a unique trait handle before selecting its child. |
| [lookup.rs:410](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L410) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Index complete declared names and domain members separately by SymbolHandle. |
| [lookup.rs:416](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L416) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Index complete declared names and domain members separately by SymbolHandle. |
| [lookup.rs:525](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L525) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Index complete declared names and domain members separately by SymbolHandle. |
| [lookup.rs:610](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L610) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Index complete declared names and domain members separately by SymbolHandle. |
| [lookup.rs:664](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L664) | <code>.strip_prefix('&#124;') .split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Use the structured source locator and the importing source’s exact alias binding. |
| [lookup.rs:706](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L706) | <code>.strip_prefix('&#124;') .split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Use the structured source locator and the importing source’s exact alias binding. |
| [lookup.rs:749](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L749) | <code>.strip_prefix("::")</code> | WEAK STRING HEURISTIC | Walk physical SymbolHandle parents up to the file boundary. |
| [lookup.rs:753](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L753) | <code>.strip_prefix(table.name(current)</code> | WEAK STRING HEURISTIC | Walk physical SymbolHandle parents up to the file boundary. |
| [lookup.rs:758](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L758) | <code>.strip_prefix("::")</code> | WEAK STRING HEURISTIC | Walk physical SymbolHandle parents up to the file boundary. |
| [lookup.rs:761](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L761) | <code>.strip_prefix("::")</code> | WEAK STRING HEURISTIC | Walk physical SymbolHandle parents up to the file boundary. |
| [lookup.rs:783](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L783) | <code>.strip_prefix('&#124;')</code> | WEAK STRING HEURISTIC | Use the structured source locator and the importing source’s exact alias binding. |
| [lookup.rs:784](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/lookup.rs#L784) | <code>.split_once("&#124;::")</code> | WEAK STRING HEURISTIC | Use the structured source locator and the importing source’s exact alias binding. |

### `source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [modules.rs:210](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L210) | <code>.strip_prefix("language/core/")</code> | WEAK STRING HEURISTIC | Parse the installed package root as path components before selecting a source by package identity. |
| [modules.rs:351](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L351) | <code>.starts_with('&#124;')</code> | WEAK STRING HEURISTIC | Resolve file imports to SourceId and compare the declared and referenced carrier handles. Delete the arbitrary suffix comparison. |
| [modules.rs:365](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L365) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Resolve file imports to SourceId and compare the declared and referenced carrier handles. Delete the arbitrary suffix comparison. |
| [modules.rs:368](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L368) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Resolve file imports to SourceId and compare the declared and referenced carrier handles. Delete the arbitrary suffix comparison. |
| [modules.rs:395](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L395) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Resolve file imports to SourceId and compare the declared and referenced carrier handles. Delete the arbitrary suffix comparison. |
| [modules.rs:450](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L450) | <code>.split_once("::")</code> | WEAK STRING HEURISTIC | Resolve file imports to SourceId and compare the declared and referenced carrier handles. Delete the arbitrary suffix comparison. |
| [modules.rs:477](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L477) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Resolve file imports to SourceId and compare the declared and referenced carrier handles. Delete the arbitrary suffix comparison. |
| [modules.rs:480](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L480) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Resolve file imports to SourceId and compare the declared and referenced carrier handles. Delete the arbitrary suffix comparison. |
| [modules.rs:821](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L821) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:828](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L828) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:831](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L831) | <code>.strip_prefix(short)</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:832](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L832) | <code>.strip_prefix("::")</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:846](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L846) | <code>.strip_prefix(module_leaf)</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:847](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L847) | <code>.strip_prefix("::")</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:921](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L921) | <code>.rsplit("::")</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:923](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L923) | <code>.strip_prefix(short)</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:924](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L924) | <code>.strip_prefix("::")</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:928](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L928) | <code>.strip_prefix(logical)</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:929](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L929) | <code>.strip_prefix("::")</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:940](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L940) | <code>.strip_prefix(module_leaf)</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:941](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L941) | <code>.strip_prefix("::")</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:945](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L945) | <code>.strip_prefix(logical)</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:946](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L946) | <code>.strip_prefix("::")</code> | WEAK STRING HEURISTIC | Retain the import binding position and matching SymbolHandle from the module index. |
| [modules.rs:1062](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L1062) | <code>.strip_suffix(left)</code> | WEAK STRING HEURISTIC | Resolve file imports to SourceId and compare the declared and referenced carrier handles. Delete the arbitrary suffix comparison. |
| [modules.rs:1063](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L1063) | <code>.ends_with("::")</code> | WEAK STRING HEURISTIC | Resolve file imports to SourceId and compare the declared and referenced carrier handles. Delete the arbitrary suffix comparison. |
| [modules.rs:1066](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L1066) | <code>.strip_suffix(right)</code> | WEAK STRING HEURISTIC | Resolve file imports to SourceId and compare the declared and referenced carrier handles. Delete the arbitrary suffix comparison. |
| [modules.rs:1067](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/modules.rs#L1067) | <code>.ends_with("::")</code> | WEAK STRING HEURISTIC | Resolve file imports to SourceId and compare the declared and referenced carrier handles. Delete the arbitrary suffix comparison. |

### `source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/source_queries.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [source_queries.rs:302](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/source_queries.rs#L302) | <code>.split_once("::")</code> | WEAK STRING HEURISTIC | Select the declaration by qualified locator and admitted source. Remove the leaf-only prefilter. |
| [source_queries.rs:310](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/source_queries.rs#L310) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Select the declaration by qualified locator and admitted source. Remove the leaf-only prefilter. |
| [source_queries.rs:322](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/source_symbols/table/source_queries.rs#L322) | <code>.rsplit_once("::")</code> | WEAK STRING HEURISTIC | Select the declaration by qualified locator and admitted source. Remove the leaf-only prefilter. |

### `source-to-psi/representations/syntax-trees/expressions/values/display.rs`

| File:Line | Pattern | Classification | Action Taken / Rationale |
|---|---|---|---|
| [display.rs:386](https://github.com/CathedralOS/Omega/blob/3d3054365c7b5eb778c2725a7dda4b90fde52d80/source-rust/subsystems/compiler/source-to-psi/representations/syntax-trees/expressions/values/display.rs#L386) | <code>.starts_with(part)</code> | LEGIT DIAGNOSTIC/DISPLAY/CLI-FILTER | Display or emission of an already selected identity. |
