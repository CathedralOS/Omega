# pr815_projected_indexed_floor

Positive and fail-closed negative twins for proving `ProjectedRead` bounds (such as `owners[target].incoming - 1` guarded by `owners[target].incoming == 0` or `> 0`) through `OmegaGuardGoal::IndexedFloor` / `IndexedCeiling` before falling back to `unsigned_upper()`.
