# Resolved layout representation

This package owns the resolved entry call-field records issued by
[stage 12](../../../pipeline/03_emit/12_selected-form-encoding-to-resolved-layout/src/resolve_layout.rs)
and consumed by
[stage 14](../../../pipeline/03_emit/14_placed-functions-to-objects/src/publish_object.rs)
without linking stage 12.

Only stage 12 and this package may link `issuer/` (`resolved-layout-issuer`).
