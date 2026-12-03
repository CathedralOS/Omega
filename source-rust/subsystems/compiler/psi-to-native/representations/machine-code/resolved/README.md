# Resolved layout representation

This package owns the resolved function layouts and entry call-field records
issued by [stage 12](../../../pipeline/12_selected-form-encoding-to-resolved-layout/src/resolve_layout.rs).
[Stage 13](../../../pipeline/13_resolved-layout-to-placed-functions/src/place_function_text.rs)
consumes `ResolvedFunctionLayout` to apply frames and place function text, and
[stage 14](../../../pipeline/14_placed-functions-to-objects/src/publish_object.rs) consumes
the resolved entry records without linking stage 12.

Only stage 12 and this package may link `issuer/` (`resolved-layout-issuer`).
