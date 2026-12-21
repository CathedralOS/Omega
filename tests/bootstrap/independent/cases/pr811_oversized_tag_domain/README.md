# pr811_oversized_tag_domain

Positive and fail-closed negative twins for pure (`requirement_count == 0`) tag domains attached to `OmegaDataLayoutStatus::Oversized` affine records (such as `domain SourceAnalyzeWorkspace::SourceAnalyzeMemory;` in `source/application/commands/analyze/analyze.omg:4041`): predicated domains, `public` domains on private `Oversized` records, and domains on opaque records all remain fail-closed.
