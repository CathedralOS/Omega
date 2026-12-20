# From selected instructions to a stack frame

Start with the [native driver](../../../driver/canonical_native_pipeline/canonical_native_pipeline.omg).
After instruction selection, it passes the selected program and target ABI to
[allocate_selected_instructions](allocate_pipeline/allocate_pipeline.omg).
For a failed build, follow the returned allocation status and the refusal site
in the [bound program](../../../representations/bound-framed-machine/bound_framed_machine_program.omg).

| Decision | Where to look |
| --- | --- |
| Which values need registers at the same time? | [Allocation pipeline](allocate_pipeline/allocate_pipeline.omg) computes live ranges and calls `plan_registers`. |
| Which physical registers can hold them? | [Home assignment and pressure](allocation/README.md) |
| What goes on the stack and how does the function return? | [Frame layout](frame_planning/frame-layout/callee_save_storage.omg) and [frame protocol](frame_planning/frame-protocol/frame_protocol.omg) |
| What changes at the program entry? | [Entry planning](entry-planning/entry_planning_envelope.omg) |

For an example that starts with selected instructions, read the
[pipeline tests](allocate_pipeline/allocate_pipeline_test.omg). For a single
function, [allocate_and_bind_function_into](allocate_bound_frame.omg) shows
the separate checks for register homes, preservation and frame layout.
The [allocation tests](allocate_registers_test.omg) exercise register assignment,
platform frame layouts and refusal paths.

The driver passes an admitted program to [image emission](../../03_emit/04_bound-framed-machine-to-image/emit_pipeline).
