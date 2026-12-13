# Spill recovery after the first obstruction

The [predicate lifetime experiment](predicate_lifetimes.md) produced two Windows x64 schedules of the same masked pattern search. Both need at least two whole live ranges to change, yet cut 2 emits 32 bytes of static spill traffic and cut 9 emits 352. Counting the excess values alone cannot price recovery.

This investigation follows the chosen virtual registers through each rewrite, checks the final transfers against emitted instructions and varies only candidate selection in an allocation research build. The default allocator and its admission rules stay in force.
