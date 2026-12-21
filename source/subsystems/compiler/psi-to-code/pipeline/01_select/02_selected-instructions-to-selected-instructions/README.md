# Selected instruction rewrites

The front-half driver calls `rewrite_selected_instructions` in
[`rewrite_pipeline/rewrite_pipeline.omg`](rewrite_pipeline/rewrite_pipeline.omg).
It rewrites the selected program in place and packs the surviving instructions
for register allocation. The production dependencies belong to
[`rewrite_pipeline/build.omg`](rewrite_pipeline/build.omg).

- `selected_rewrites/` groups instruction transformations and local analyses.
- `aegraph/` contains range analysis, rewrite rules and extraction.
- `pressure_order/` models scheduling and reduction choices.
- `progress_measure.omg` computes the rank used to compare rewrite steps.

Run the pipeline suite from `rewrite_pipeline/build.omg`. The build at this
directory level exercises pass contracts and selected program examples across
packages. A pass tested here runs on a product only when the pipeline calls it.
