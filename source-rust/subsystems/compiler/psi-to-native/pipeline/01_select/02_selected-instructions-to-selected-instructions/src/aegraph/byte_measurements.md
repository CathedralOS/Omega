# Measuring instruction selection in encoded bytes

A fast instruction can be larger than two slow ones. A minimum under the [latency reference](dag_oracle.rs) therefore cannot answer how often the selected graph has minimum encoded size.

Compare the production extraction plan and an independent demand search on the same saturated graph. Measure both with the target encoder under the same fixed register convention. Charge one instruction per demanded class, including a shared class only once. Keep root multiplicity in the input. Track emitted copies and the final decision to retain the original region separately.

The denominator includes every pure region visited. A missing graph, an unknown encoding or a search limit costs coverage. A million visits to one graph still represent one unique graph. A decision with a smaller cost than an established minimum invalidates the comparison.

These results concern choices exposed to the graph extractor. Earlier missed facts, absent legal alternatives, physical register allocation and program correctness need separate checks. A perfect extraction score would leave all four questions open.
