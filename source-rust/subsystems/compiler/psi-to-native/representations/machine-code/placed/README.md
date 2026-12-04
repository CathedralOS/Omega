# Placed body representation

This package owns the placed fixed-frame text section, body evidence, checked
relative branch records and optional retained frame application issued by
[stage 13](../../../pipeline/13_resolved-layout-to-placed-functions/src/place_function_text.rs).
[Stage 14](../../../pipeline/14_placed-functions-to-objects/src/publish_object.rs) consumes
these records to publish objects without linking stage 13.

Only stage 13 and this package may link `issuer/` (`placed-body-issuer`).
