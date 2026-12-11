# Replacing the editor's preview Console

An editor writes its own messages to the terminal, while its preview pane can
use a provider built after the editor shipped. Swapping the preview provider
must leave the editor's own messages on the terminal.

## What each Build produces

| Build | Selection | Product |
| --- | --- | --- |
| Editor | `Build::select_provider::<Console, TerminalConsole>(builder)` | Editor with a fixed Console for its own messages. |
| Preview V1 | `Build::export_provider::<Console, TerminalConsole>(builder)` | Independently built terminal provider image. |
| Preview V2 | `Build::export_provider::<Console, QuietConsole>(builder)` | Quiet provider image for the same target and requirement. |

A supplier may ship a target-specific implementation. The host authorizes the
load and checks the supplied code, contracts, target, imports, and resources
against its receiver policy. The host can accept V2 without knowing its
implementation name at build time. [Build selection and exports](../../spec/build/provider_selection.md#independent-library-exports-and-owned-providers)

## What changes in one launch

The editor reads each image through its filesystem provider, handling short
reads, enforcing size limits, and closing the file. This example assumes the
release tool also provides the matching descriptions from both provider builds.
The loader checks each description against its image and receiver policy before
returning a provider; `?` propagates failure.

```omega
let mutable preview: Provider<Console> = load_provider::<Console>(v1_image, v1_description)?;
let before: @Console = Provider::get(@preview);
before.write_line("one");                         // V1 prints this

let next: Provider<Console> = load_provider::<Console>(v2_image, v2_description)?;
preview = next;                                   // exclusive write to this local
let after: @Console = Provider::get(@preview);
after.write_line("two");                          // V2 discards this
Console::write_line("editor is still running");   // still reaches the fixed terminal
```

The editor stores the loaded provider in its local `preview`. Each provider
keeps its loaded code and operation record alive. V1's last borrow ends after
the first write. If loading V2 fails, the assignment never runs and error
handling can keep using V1. In this stateless example, V1 has no active
registrations or sessions left when the assignment drops it.

Extending the lifetime of one callable makes the swap illegal:

```omega
let console_operations: @Console = Provider::get(@preview);
let write = console_operations.write_line;
preview = next;          // rejected: write still borrows the current provider
write("too late");
```

For a stateful provider, any session or callback that still needs old code must
keep its loan or hold its own handle to that installation. Handing off device
ownership, draining buffered output, and preserving state belong to the
service's own handoff contract. [Replacement and coexistence](../../spec/build/component_publication.md#replacement-and-coexistence)

The [owned provider contract](../../spec/build/component_publication.md#owned-runtime-providers)
governs these examples. The [implementation board](../../../TASKS.md#embedding-and-interpreted-components)
tracks loading, projection, and lifetime checks.
