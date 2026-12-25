# Pressure ordering

Start with [discovery](reduction/discovery.omg) to find block-local associative
chains. Its caller supplies register tables, space for the longest block and
an output slice. [Reduction planning](reduction/reduction_model.omg) measures
live pressure, plans an order and checks the certificate before applying it.

[Feedback](scheduling/feedback.omg) exchanges inputs of a loop-carried XOR.
[Latency scheduling](scheduling/latency.omg) reorders independent operations
within a window. [DAG scheduling](dag.omg) performs register-pressure-bounded
list scheduling for scalar and packed integer DAGs.
[Rule interactions](reduction/interactions.omg) and
[predicate traces](reduction/predicates.omg) measure candidate effects.
