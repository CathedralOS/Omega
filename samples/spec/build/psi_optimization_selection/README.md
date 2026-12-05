# Selecting a Psi optimization

Both Builds bind the same empty program. One selects `ControlFlowCleanup`, so the compiler can check the product again and publish it even when the pass has nothing to rewrite. The other selects `StateSpecialization`. This compiler must report that it cannot run the requested pass. Silently publishing the unoptimized product would misrepresent the Build selection. [Optimization selection](../../../../wiki/spec/terminal-psi/product.md) · [Accepted Build](positive/build.omg) · [Refused Build](invalid_selection/build.omg)
