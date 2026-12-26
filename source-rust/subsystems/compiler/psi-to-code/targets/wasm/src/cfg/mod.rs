// We convert arbitrary basic-block CFGs into strictly nested WebAssembly structured control
// trees (`block`, `loop`, `if`, `br`, `br_if`, `br_table`). Reducible graphs go through our
// Stackifier: we compute a loop-aware reverse postorder (visiting exiting edges before same-SCC
// edges so loop bodies stay contiguous), identify natural loops and forward-branch spans, and
// settle crossing spans in a single O(N * alpha(N)) left-jump DSU sweep. Block parameters are
// transferred on edges via parallel copies pushed onto the Wasm operand stack and popped in
// reverse order, which handles arbitrary permutation cycles without extra scratch locals.
//
// When Tarjan SCC analysis finds a multi-entry SCC or natural-loop discovery hits a second entry
// into an inner loop, we fall back to an irreducible `$dispatch` state machine (`loop` over
// nested `block`s selected by `br_table`) rather than duplicating basic blocks.

// Scope boundary: we do not perform node splitting or tail duplication to force irreducible
// graphs into Stackifier. Code size stays linear in the input CFG, and callers that want
// reducible control flow must transform the IR before reaching this module.

pub mod stackifier;

pub use stackifier::{
    CfgBlock, CfgBlockId, CfgEdge, CfgLabelId, CfgTerminator, DispatchArm, DispatchEdge,
    DispatchTerminator, SliceRange, StructuredFunctionCfg, StructuredNode, StructuringStrategy,
    SwitchCase, emit_parallel_edge_copies, emit_structured_cfg, structure_cfg,
};
