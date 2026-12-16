# From Psi to a native image

The [hosted build](../../../application/project_build/source_to_native/application_image.omg)
passes a checked artifact to the [artifact bridge](driver/canonical_native_pipeline/psiart_to_canonical_native.omg).
Follow the [canonical driver](driver/canonical_native_pipeline/canonical_native_pipeline.omg)
to see which stages run. [compile_saved_psi](driver/psi_to_native.omg)
is the driver entry for a saved program.

| Phase | First decision | Next owner |
| --- | --- | --- |
| [Admit](pipeline/00_admit) | Check the program and its providers | [Abstract operations](representations/abstract-operations) |
| [Select](pipeline/01_select/01_abstract-operations-to-selected-instructions) | Lower target operations and select instructions | [Rewrite selected instructions](pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites.omg) |
| [Allocate](pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine) | Assign homes, spills and frames | [Bound machine](representations/bound-framed-machine) |
| [Emit](pipeline/03_emit/04_bound-framed-machine-to-image) | [Encode and place functions](pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/resolve_layout.omg) | [Emit the image](pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/image_emission.omg) |

[Representations](representations) holds the records crossing stages.
[Targets](targets) describes the machine and calling convention.
[Verification](verification) holds checks on admitted and published data.

[Compiler map](../README.md) · [Rust driver](../../../../source-rust/subsystems/compiler/psi-to-code/driver/driver.rs)
