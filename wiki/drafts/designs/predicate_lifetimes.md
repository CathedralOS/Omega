# Shortening completed predicate lifetimes and satisfying copy preferences

The [interaction study](optimization_interactions.md) left two questions open. In the scanner, individually completed checks stayed live through later calls. In the allocation study, six application assignments missed cheaper register choices. We can investigate both without changing how ordinary compilation selects optimizations.

The first experiment forms an ordered prefix of completed scalar checks. All producers, effects and any remaining short-circuit suffix retain their original order. The second moves a group of copy partners to one legal register before finding a new home for a displaced neighbor. Both experiments retain the input when they cannot justify a change within the work limit.
