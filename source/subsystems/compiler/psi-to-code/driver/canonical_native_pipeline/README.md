# Hosted shared libraries

The verified-program entry in `psiart_to_canonical_native.omg` takes a
`components.Request` alongside the verified tables. The direct admitted-input
entry is `canonical_native_pipeline.compile_product`. Both routes consume the
request once and use the canonical streamed compiler and native proof gate.

## Native publication

The facade passes the selected `components.Request` through the driver to
`compile_program_into_mapped_slice_with_stage_validators`. The application
submits an executable with the borrowed Apple identifier. Both Mach-O link
paths read the identifier back from the emitted CodeDirectory before returning
a successful image prefix.

The saved and in-memory bridges check retained import rows, names, parameter
kinds and boundary IDs before adding the target process exit. For hosted
exits, the driver checks each completion against that slot with
`provider_admission.runtime_publication.verify_host_provisions`. This checks
the exit binding only. The caller still needs to supply reviewed authority,
closure and runtime publication evidence for full admission.

## Wave 5 export selection

`source/application/project_build/planning/child_selections.omg` must retain
`Locator::Export` in `capture_natives` before the application can submit a
shared request. Keep the checked program, selected target and export
collection together. For a shared library,
use the entry machine and proof roots selected by
`published_application.collect_shared_library_exports`, including private
callback targets and the data-only anchor. Pass the live resolution prefix
in request order. The same declaration may have a data ID and a machine ID
with equal numeric values. Stage 00 resolves them in separate namespaces.

Supply the following caller-owned columns in `components.Library`.

- Use strictly increasing machine IDs and data IDs. Include every encoded
  machine, including private targets. Symbol handles start at zero with the
  machine roster followed by the initialized data definitions.
- Supply the image identity and the exact export names. Each export indexes
  its byte range in the name pool. Admission writes its resolved symbol handle.
- Supply the initialized section with the target representation of each
  initializer, including Bits payloads. Definitions are in section order.
  Each owns a contiguous range of Absolute64 pointers. Pointer offsets are
  section-relative. Text fixups are ordered by instruction offset.
- Size the reusable symbol storage for both rosters. Supply ELF relocation
  slots or Mach-O trie, rebase, stream and signature storage for the chosen
  writer. Set the caller stack supply in bytes. The driver reserves the
  target loader headroom when checking each public function and callback.
- Publish only the successful image prefix. A refusal can leave partially
  written scratch and output bytes.

## Calling policy admission

For each declaration in owner order, call `admit_pipeline.select_policy` with
the live settled applications, instances, formals and operands. Close the
semantic and direct callback parameters with `close_parameters`. Borrowed
formal rows are in semantic order. Each storage span indexes its own recipe
slice, so parent links are relative to that slice.

Validate the closed rows and exact signature with `policy_execution.prepare`.
Only invoke the selected provider for a valid settled request. Pass its result
or the selected default and result custody to `policy_execution.plan`. Keep the validated placements, locations,
registers, callback materializations and slot prefixes with the declaration.
A refused or incomplete plan cannot enter a declared program. The caller
owns provider installation and the lifetime of the arenas.
