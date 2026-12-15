# Placed body representation

This package owns the placed fixed-frame text section, body evidence, checked
relative branch records and optional retained frame application issued by
[stage 12](../../../pipeline/03_emit/12_selected-form-encoding-to-resolved-layout/src/resolve_layout.rs).
[Stage 14](../../../pipeline/03_emit/14_placed-functions-to-objects/src/publish_object.rs) consumes
these records to publish objects without linking stage 12.

Only stage 12 and this package may link `issuer/` (`placed-body-issuer`).
