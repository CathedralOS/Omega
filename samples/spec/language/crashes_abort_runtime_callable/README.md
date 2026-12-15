# Abort crash ceiling on a runtime callable (wiki/spec/language/effects.md)

Valid declares `crashes? Abort` on a runtime callable type and admits an aborting machine value; invalid omits `crashes? Abort` on the runtime callable type and must refuse forming the aborting callable.
