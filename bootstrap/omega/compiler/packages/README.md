# Package and Build inputs

[Compiler map](../README.md) · [Request entry](../../construct_omega.epsilon) · [Name resolution](../resolution/)

1. [source_set.epsilon](source_set.epsilon) describes the files and package edges. [units.epsilon](units.epsilon) handles source units.
2. [Build evaluation](build/build.epsilon) selects dependencies, providers and optimization settings.
3. [Reachability](reachability/demand.epsilon) determines which dependency files to load. [Declaration demand](reachability/declaration_demand.epsilon) tracks referenced definitions within them.

[Validation subjects](../../../../wiki/spec/build/validation_subjects.md) defines what must be checked.
