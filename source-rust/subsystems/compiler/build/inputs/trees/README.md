# Captured build sources and outputs

Start at [staged_output_tree/staged_output_tree.rs](staged_output_tree/staged_output_tree.rs) for the retained output tree, its sealed entries, and its canonical digest. [capture](capture.rs) builds the tree from authorized filesystem reads, [materialization](materialization.rs) writes and verifies it, [captured_source](captured_source/mod.rs) holds immutable source snapshots, and [tree_from_entries.rs](tree_from_entries.rs) validates explicit entry lists.

Compilation and package commands share these records. This package depends on neither application, runs no build code, and grants no filesystem permission. Captures use `FilesystemSponsor` and canonical metadata types; moving ownership here neither replaces that protocol nor turns captured bytes into accepted source.
