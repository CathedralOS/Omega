# Native object representation

This package owns the target-neutral object plan (`ObjectPlan`,
`RelocationPlan`, symbols, sections and unwind plans), symbol and section naming
rules (`names`, `target_matrix`), and `RelocationFreeObjectPlan` exchanged
between [stage 14](../../pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/objects/body_object/body_object.rs) and
[stage 15](../../pipeline/03_emit/04_bound-framed-machine-to-image/).

The image format writers (`image`, `image-elf`, `image-macho`, `image-pe`)
consume this representation directly without linking stage 14.
