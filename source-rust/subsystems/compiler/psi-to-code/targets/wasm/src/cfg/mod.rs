pub mod stackifier;

pub use stackifier::{
    CfgBlock, CfgBlockId, CfgEdge, CfgLabelId, CfgTerminator, DispatchArm, StructuredFunctionCfg,
    StructuredNode, StructuringStrategy, emit_parallel_edge_copies, emit_structured_cfg,
    structure_cfg,
};
