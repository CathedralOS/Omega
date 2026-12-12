# Source publication costs

A long source analysis can stop before the first rule runs. Separate Build
planning, source judgment and publication from reading the resulting Psi
before changing an algorithm. The [whole-application traces](../../source-rust/subsystems/source/analysis/validation.md#whole-applications)
place both the compiler timeout and the Prism CLI refusal inside the source
driver. They cannot distinguish proof discovery from checking.

## Measurement protocol

Use a fresh output location for each run. Keep the compiler revision,
source selection, target, library inputs and worker budget fixed between
variants. Record process wall time, user and system CPU time and high-water
RSS separately. A stage can include nested measurements and concurrent
worker time, so never add inclusive rows. Compare fully emitted Psi byte
for byte. For refusals, compare the diagnostic, its location and exit
status, and check that no artifact was emitted.

## Reuse boundaries

The [storage contract](../spec/build/compiler_storage.md) limits implicit
reuse to one invocation. Check the complete [execution context](../spec/build/scoped_execution.md#execution-contexts-and-reuse)
before sharing a result. For repeat inspection of an explicitly published
artifact, use the existing Psi reader under its normal admission rules.
The file does not vouch for its producer or restore source correspondence.
