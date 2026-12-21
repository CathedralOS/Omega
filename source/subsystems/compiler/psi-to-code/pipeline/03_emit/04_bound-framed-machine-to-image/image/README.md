# Native image primitives

[Final image inventories](final_image/placed_region_inventories.omg) place and
replay executable and initialized data regions, including gaps and byte
evidence. [Exports and layout](final_image/exports_and_layout.omg) resolves
section addresses and validates shared library exports.

* [Section and symbol addresses](region_extent.omg)
* [Relocation encoding and patching](relocations.omg)
* [Import slots and thunks](imports_and_thunks.omg)
* [Dirty byte ranges](dirty_buffer.omg)
* [Object verification](verification/obj_verify.omg)
* [Unwind and line tables](verification/unwind_and_line_tables.omg)
