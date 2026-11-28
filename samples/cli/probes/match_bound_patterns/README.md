# Matching floating-point values

This sample compares record fields and a computed sum with two runtime parameters. The first equal value selects `7` or `9`, and the fallback selects `11`. The subjectless `transition` spells out each equality. A bare name in a subject pattern would introduce an arm-local binding.

The entry checks that the original comparisons set the success flag.

```sh
mbx xtask sample-gate --filter samples/cli/probes/match_bound_patterns
```
