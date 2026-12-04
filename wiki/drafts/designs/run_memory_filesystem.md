# Proposed memory-backed directories for interpreted runs

Status: proposal. The [runtime mapping decision](../../spec/build/command_line.md#runtime-directory-mappings)
covers live disk directories. This proposal adds optional memory backing for
individual mappings in the same guest filesystem.

An editor often holds unsaved buffers in memory. An embedding host could expose
those buffers under their project filenames so an interpreted tool can read them
through the normal filesystem provider. Another caller may want an empty
writable scratch directory whose contents vanish on exit. Other guest
directories can still point to live disk — for example, a parser could read
unsaved files at `/input`, write scratch files in memory at `/tmp`, and emit
results to a writable disk mapping at `/out`.

A private copy of an existing directory is a separate need: initial contents
must stay fixed and writes must remain private. Disk, memory, or copy-on-write
can each provide that. Read-only live disk mappings still see changes made by
other authorized writers.

Before adopting memory-backed directories, decide how callers supply initial
contents, cap memory usage, and keep or discard writes on exit. Embeddings can
justify this feature without CLI syntax, so no flag or default is proposed here.
Build-stage handoff follows the
[successor package and directories](../../spec/build/declarations.md#successor-package-and-directories)
contract.
