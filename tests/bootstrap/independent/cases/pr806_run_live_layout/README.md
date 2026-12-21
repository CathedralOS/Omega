# pr806_run_live_layout

Positive and fail-closed negative twins for domain-qualified `[linear]` record fields (including applied generic linear records such as `Run<P, T> in Run::Live<P, T>`): `[linear]` containers track the field extent without populating `field_types[slot]` so field projection cannot strip the domain, `public_template_type` validates carrier and type-argument visibility, and non-linear bases, mismatched carriers, wrong arities, `[copy]` containers, duplicate fields, projections, and private type arguments fail closed.
