# Sibling boundary requirements

Two sibling modules each declare a boundary trait named `Sink` and a provider named `Provider`. Build selects each provider for its own module’s trait. The caller expects the left `emit` machine to return 11 and the right one to return 37.
