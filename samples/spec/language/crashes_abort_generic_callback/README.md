# Abort crash ceiling on a generic static callback (wiki/spec/language/effects.md)

Valid specializes a `crashes? Abort` generic `const Callback` wrapper to both an Abort-free callback (usable from an Abort-free caller) and an aborting callback (usable from a `crashes? Abort` caller); invalid specializes the wrapper to an aborting callback inside a caller that omits `crashes? Abort` and must be refused.
