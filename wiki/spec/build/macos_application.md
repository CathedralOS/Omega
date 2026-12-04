# macOS application publication

This is the required contract; MACOS-APPLICATION-PUBLICATION in
[TASKS.md](../../../TASKS.md) tracks implementation. A flat executable can open
a window: bundling is delivery, not GUI execution authority.
[Component publication](component_publication.md) owns the separate
native/installed-product boundary.

## Intent and deliverable

macOS bundle assembly belongs to post-compilation publication, not Psi,
instruction lowering, a plugin registry, or a generic packaging framework.
`BuildProduct::Application`'s `name` field supplies the application name. GUI
intent (`builder.subsystem = Subsystem::Gui`) opts into bundling—there is no
separate bundle flag. Complete macOS GUI application output requires a bundle:

| Selected application | Deliverable |
| --- | --- |
| Windows GUI | Flat executable with GUI PE subsystem. |
| macOS GUI | One `.app` containing the executable. |
| Linux GUI | Flat ELF. |
| macOS console | Flat Mach-O. |

Never publish a redundant flat copy beside the bundle. Terminal-only and
retained-native outputs stop before packaging. An unused macOS entry imposes no
macOS publication on other selected targets; each target produces its own
result.

Portable console/GUI intent stays semantic data through Build evaluation, not
PE integers 3/2. Raw PE settings belong in PE-specific configuration, and
`Unspecified(2)` never means GUI. EFI keeps its own entry, storage, and
target-owned environment contract rather than becoming an environment switch or
a hosted console/GUI class.

## Names and metadata ownership

One validated application name supplies both the executable leaf and the `.app`
basename. Reject invalid path components rather than running ad-hoc sanitizers
or deriving names from source folders. This replaces the universal
`omega-program` filename.

An authored identifier supplies the GUI CodeDirectory signing identity and
`CFBundleIdentifier`. `builder.identifier` is an ordinary `@[u8]` field
validated separately from the filename as nonempty ASCII in `A-Z a-z 0-9 . -`
with no empty `.`-separated segment; it proves neither globally unique ownership
nor authenticity.

The build requires this identifier before emitting a signed macOS GUI image,
including retained-native output; absence is an early build/realization
configuration error, not a source-semantic rejection. Terminal output needs no
identifier, and a later consumer may supply one under its authority. Declaring
macOS never requires an identifier for console output or other targets.

The identifier enters native realization inputs, signed bytes, and artifact
identity. Changing it requires re-finalizing and re-signing the image, not
necessarily re-running parsing, proof, optimization, or instruction generation.
Renaming a GUI executable alone leaves the identifier unchanged. Display-only
metadata and destination are publication inputs. Console output uses an explicit
identifier when given, falling back to the validated executable leaf as its
ad-hoc label (neither globally unique nor rename-stable).

## Assembly

For `window-app`, the complete v1 tree is:

```text
window-app.app/
  Contents/
    Info.plist
    MacOS/window-app
```

The plist sets package type `APPL`, `CFBundleExecutable` to the executable
leaf, `CFBundleName` to the application name, and `CFBundleIdentifier` to the
retained realization identity. Encoding, key order, and escaping are fixed, with
no timestamps or ambient facts. Publication cannot replace the signed
identifier.

Realization and publication may run in separate invocations or on different
machines. Carry artifact-bound realization inputs and publication metadata in
the envelope or a strongly bound companion, binding the request to both and
rejecting conflicts. Never recover missing inputs from the original frontend or
live project. Display-only edits change the package without altering native
bytes.

Stage and validate the complete package before succeeding, then replay those
exact contents into the final destination. Partial assembly is never a
deliverable, and the implementation must define failure cleanup and replacement
behavior.

## Validation and reports

A package record commits exact executable and plist bytes plus directory shape,
rejecting missing, extra, substituted, or partial contents. Independently
compare the plist identifier, retained realization identity, and identifier
inside the published executable signature—matching producer assertions is
insufficient.

Expose the checked package root separately from
`checked_native_executable_path()`, which returns the inner
`Contents/MacOS/window-app`. Validate their structural relationship and
installed bytes rather than trusting either path independently. Consumers must
use accessors instead of hardcoded names or directory walks. Failed publication
exposes neither a package nor an executable path.

Ad-hoc executable signing does not sign the external plist, and package
consistency proves neither distribution signing nor authenticity. Keep
execution-required ad-hoc signing; credential-backed signing, notarization, and
installation are separate operations with separate authority. Future external
assemblers may produce untrusted contents that the publisher validates, while v1
uses an internal publisher with no extension framework.

## Bounded acceptance

V1 ships only the executable and plist, with no resources. Validate procedural
`window_app`, `window_demo`, and `windowed_calculator` on macOS after adding
identifiers and reported-path consumers; source inspection is not a runtime
pass. `image_viewer` is deferred because working-directory-relative BMP access
needs resource inclusion and bundle-relative lookup—copying resources alone
cannot fix it. Never change the process directory silently or claim Finder
coverage for that sample.

Cover deterministic assembly, identifier enforcement, Windows/console/Terminal
and retained-native stops, cross-invocation publication without frontend state,
identifier/plist/executable/path/shape tampering, partial output, unchanged flat
v1 digests, and both checked paths. Report unavailable macOS runtime coverage
explicitly.
