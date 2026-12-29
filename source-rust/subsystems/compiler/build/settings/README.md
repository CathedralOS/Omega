# Build settings

After an authored Build returns normally, the [settings decoder](settings.rs) reads all eight settings directly from the interpreter’s borrowed `BuildPlan`. It validates the field identities, case selections and byte views before publishing the Product’s settings. The [activation](../evaluation/activation/activation.rs) initializes defaults before execution. A missing setting or a zero proof budget is an error.

To change how a Build runs or how a host call suspends and resumes it, start in [Build execution](../evaluation/README.md). To change how a returned configuration becomes a compiler request, start in [Product planning](../planning/product/product.rs).
