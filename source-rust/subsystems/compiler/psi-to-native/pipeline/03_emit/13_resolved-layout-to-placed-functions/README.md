# Machine emission

Placement writes prologues, instructions, and return epilogues for each function, patches branches, and merges functions into one text section. The driver passes the resolved layout to [placement](src/place_function_text.rs). Public contracts: [optimization validation](../../../../../../wiki/spec/build/optimizations.md), [machine-state evidence](../../../../../../wiki/spec/build/machine_state_evidence.md), and [stack provisioning](../../../../../../wiki/spec/resources/storage.md).

## Function realization

[Exit checking](src/function_realization.rs) joins the selected program, allocation, layout, and frame protocol. On an audit, it retains that layout and its checked exits alongside the placed body, reading optimization selections from the allocation that produced it.

Final-artifact validation checks bytes, frame geometry, and exit effects without keeping allocation or earlier layout graphs. `FixedFrameCorrespondence` also compares the output against retained original inputs when requested; missing originals fail that audit without disabling mandatory final-artifact checks. Retained replay can also hold stage 06's completed rewrite run as an opaque `SelectedOptimizationReplay`; `SelectedInstructionRewriteReplay` asks it to rebuild itself against the allocated program's record. Emission never reads it, and because rebuilding runs the producer itself, it checks repeatability and record integrity rather than independent rewrite soundness.

Layout and exit-contract builders compute each result once; their validators run only on explicit checks, retained-artifact reads, and tests rather than replaying output just built. ABI, frame, and exact-input matching remain part of construction, and the final artifact must still pass machine-state checks.

Exit validation checks current function contracts and physical choices, verifying encoding against the actual frame and layout against the chosen phase. Original-input audits also compare full publication and preservation records rather than trusting claimed hashes.

Encoding and layout are distinct stages. Each target encoder emits bytes, and independent validation decodes them with that target's decoder and checks exact instruction effects. Layout fixes labels, canonical order, spans, offsets, fixups, predicates, and taken/fallthrough successors (x86 relative branches measure from instruction end; AArch64 measures from instruction address). Branch relaxation starts from a complete baseline layout and keeps its exact joins and evidence. Instruction rules must never hand-assemble bytes or derive semantics from size estimates.

## Frame responsibilities

[Frame assembly](src/function_realization.rs) combines callee-save requirements, target preservation-storage groups, exact frame geometry, and the encoded frame protocol. Geometry and protocol plans live in `machine-code`; these modules compute and replay them.

[Frame layout](../09_post-allocation-machine-to-framed-machine/src/frame_layout/frame_layout.rs) takes the selected machine, requirements, storage, target, register environment, ABI, and policy. It places outgoing ABI storage before preservation storage and accounts for call alignment and return-address location. Current geometry covers Microsoft x64 shadow/stack-argument space and AArch64 link-register saving, not every program shape or publication profile. An ABI red-zone size is metadata, not permission to use it.

Preservation storage starts at its required alignment even with no local storage after a narrow outgoing argument; alignment padding never widens the outgoing payload or its written bytes.

On AArch64, over-aligned locals and indirect outgoing copies reserve payload plus `value_alignment - abi_alignment` bytes, rounding the absolute address inside that range before adding member offsets. The native entry bridge uses the same recipe for owned snapshots, copy homes, and result storage. Rounding only the frame offset would leave a 32-byte-aligned value only 16-byte-aligned for some callers, while keeping SP fixed avoids complicating incoming argument offsets, stack probing, and unwinding. x86-64 still rejects over-aligned homes until its address and store effects support them.

Abstract spill-requirement calculation reports size and alignment without placing actual spill loads and stores in the frame. Callee-save group selection also starts from abstract storage, where a target's full storage view may cover more units than were modified. Neither fixes SP/FP offsets, actual loads/stores, unwinding, probing, faults, or execution permissions.

[Frame planning](../09_post-allocation-machine-to-framed-machine/src/frame_protocol/frame_protocol.rs) picks the protocol, and [frame encoding](../11_bound-framed-machine-to-selected-form-encoding/src/body/frame_protocol.rs) encodes protocol bytes into one packed buffer with a span per function, excluding the selected return instruction.

[Fragment emission](src/fragment_emission/fragment_emission.rs) writes blocks, instructions, and fixups at framed offsets, inserting an epilogue immediately before each return. Once all block offsets are known, [branch patching](src/frame_application/frame_application.rs) widens out-of-range branches and writes final displacements. [Text placement](src/text_placement/text_placement.rs) resolves internal calls and records external relocations in section coordinates.

When audited, placement also projects unframed instruction rows so replay can compare them with the resolved input, verify minimal branch widths and frame insertions, and check placed section bytes and relocations. Normal placement discards pre-layout encoding before object construction.

[Private callback materialization](../../driver/image/callback_thunks/callback_thunks.rs) uses this stage to place the callable body before object and image construction binds the callback entry to it.

An x86 interrupt handler must restore the interrupted program's registers and flags. The [native entry adapter](../09_post-allocation-machine-to-framed-machine/entry-planning/src/bridges/native_entry_bridge/native_entry_bridge.rs) saves all fifteen general-purpose integer registers, clears the direction flag before calling the compiled body, restores those registers, and returns with `iretq`. The CPU's five-word interrupt frame restores flags, instruction pointer, and stack pointer; native stack arguments begin after that frame and never alias its words.

Before emitting this adapter, image emission checks the handler and all reached helpers against the entry state plan using per-function, per-instruction and frame effects so no helper can hide writes. The interrupt protocol rejects vector or control state it cannot restore, and a masked handler also rejects enabling interrupts, restoring unknown flags, or calling opaque callees without that guarantee.

This adapter expects an accepted, normalized arrival frame. Installation still owns the actual stack, arguments, saved state, and interrupt controller; emitting an interrupt entry neither installs a root nor acknowledges the interrupt.

Object construction, image validation, executable installation, and callable acceptance run later and must verify the source-to-byte map and one physical receipt per surviving boundary occurrence. Receipt counts alone never prove full coverage—omitting an occurrence requires validated removal of that exact occurrence. Neither frame geometry nor optimization supplies a missing firmware adapter or executable-region proof.

The [image reporting projection](../15_objects-to-image/image-emission/src/function_fragments/function_fragments.rs) reads replayed fragment and frame data. Instruction counts measure selected spans (including zero-byte spans), not ISA instruction counts, since one operation may emit several ISA instructions. Inserted prologue/epilogue bytes are counted separately, excluding the selected return and source-attributed fallthroughs. Image APIs without compiler source cannot produce this per-function report, and reports never replace validation.

When unattributed spill instructions split one operation's code, fragment publication records each maximal byte interval separately. Image and installation replay check every interval and the single interval containing each borrowed Unit call without stretching attribution across gaps, adding no logical cost. Specialized boundary profiles keep their own stricter span rules.
