# Instruction selection

Start with [select_range](../select_pipeline/select_pipeline.omg). Both the
[front half](../../../../driver/front_half_pipeline/front_half_pipeline.omg)
and the [Alpha driver](../../../../driver/alpha_native_pipeline/alpha_native_pipeline.omg) pass it a range of functions from the admitted abstract
program. Selected functions, blocks and instructions are packed from zero for
that batch. Only a successful batch publishes an admitted result.

This directory holds the selection helpers. The [package tests](instruction_selection_test.omg)
exercise their contracts directly. [Selector tests](../select_pipeline/select_pipeline_test.omg)
exercise the transformation from abstract operations to selected instructions.

| Work | Where to look |
| --- | --- |
| Block order, shared parameters, hoists and tail calls | [passes](passes) |
| Which scalar widths and backing sources can a coordinate reach? | [Storage origins](inputs/storage_and_arrival/storage_origin_input.omg) |
| Argument and result placement | [inputs](inputs), [call ABI](call_abi) |
| Integer operations, comparisons and shifts | [scalar graph](scalar_graph) |
| Value movement between blocks | [edge transfers](edge_transfers), [transport](transport) |
| Byte views, arrays and record storage | [bytes](bytes), [structural](structural) |
| Instruction construction | [construction](construction) |
