# What the allocation oracle proves

A failed home assignment can send a function through expensive recovery even when the same program admits a register for every value. The [reference search](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/home_assignment/compute/research/solver.rs) asks whether a legal assignment exists before changing any live range. When it finishes, it also gives a minimum for two specific costs. This separates mistakes in choosing a register from pressure that would require a change to the frozen problem.

## A failure at width two

Take three pairwise interfering values, listed in order of first use. Give each register one distinct volatile unit. Assume no copy preferences or implicit effects.

| Value | Allowed views | First choice in a greedy run | Feasible alternative |
| --- | --- | --- | --- |
| A | 0, 1 | 0 | 1 |
| B | 0, 2 | 2 | 0 |
| C | 0, 2 | none left | 2 |

Choosing 0 for A leaves each neighbor an option. Both now need 2. Even on a triangle with exactly as many physical registers as simultaneously live values, checking each neighbor in isolation misses the conflict. The solver tests this case. A successful alternative proves that a whole-range assignment exists. Counting avoided memory operations requires comparing the actual rewritten functions because recovery can split or recompute a value without touching the stack.

## Contract and cost

Freeze instruction order, liveness, legality, same-home components and all previously committed rewrites. One variable represents one component. Its list is the intersection of member candidates at all spans and early-definition points. The input owns class membership, fixed operands, reservations, calls, ties and transfer equalities. The search checks the supplied lists independently of the production placement algorithm. A mistake shared by the list producer and the observer can escape this comparison.

For each chosen view, call its storage units R, written units W and marked preserved units S, with S a subset of W.

* Interference forbids intersection of the two R ∪ W sets. Comparing view IDs alone misses aliases.
* An early definition forbids its W from intersecting the use's R. The direction matters.
* Minimize the pair **(number of distinct marked units, number of broken copy affinities)** in lexicographic order. Union S across chosen views, charging an aliased unit once. Count each input copy row whose endpoints choose different view IDs, including repeated rows. A self-copy costs zero.

These static costs depend on how the observer marks views. The solver does not discover the active ABI, inspect implicit writes, distinguish an incoming read from a modification, or assign costs to instruction-specific preferences such as consecutive tuples. A broken affinity need not survive as an encoded move. Grouped saves, multiple exits, frame layout, encoded bytes, actual stack traffic and execution time require separate evidence. A lower first coordinate can trade off against a higher second coordinate. Only compare the second as excess at equal first coordinates.

### Why pruning is sound

When production has no valid assignment, use the original feasibility search. Enumerate in ascending list size. Check each relation when both endpoints first have homes. Initially charge the union of each domain's mandatory units and every copy whose lists are disjoint. Every completion must pay those costs. As the search descends, add newly marked units and count each remaining copy on the assignment of its second endpoint. The accumulated pair never decreases along a branch and equals the objective at a leaf. An incumbent no larger than the current pair rules out strict improvement throughout that subtree. This search starts without an incumbent.

For a valid production assignment, [structural certification](allocation_structure.md#what-the-certificates-prove) now checks a legal upper bound against independently computed lower bounds, then branches only where improvement remains possible.

The report separates production validity from reference outcome. Invalid inputs have malformed candidate or endpoint data. An empty list or a self-interference proves infeasibility immediately. The original feasibility search supports up to 128 domains and allows 8,192 candidate trials per problem, including rejected views. Larger searches report `unsupported`. An interrupted search reports `budget` with blank optimum fields even when it has seen a feasible assignment. Exhausting all unpruned assignments without a solution gives `infeasible`. Only `optimal` with a valid production score contributes to an optimality comparison. Calculate coverage over all captured problems and report missing production assignments separately.

## Does width two survive?

Measure the simple undirected **interference graph** on same-home domains. Its width is treewidth, using zero for an empty graph. This graph excludes early-definition and affinity edges. A second graph for full optimization would need those interactions and a representation of each save-once cost as well. A width bound for either graph has a different denominator from visits to an instruction-selection algorithm.

[Hack and Goos](https://doi.org/10.1016/j.ipl.2006.01.008) show why chordality helps with uniform-register coloring under their SSA liveness model. Merging the two endpoints of a five-vertex path yields a chordless four-cycle. Identifying nonadjacent values can therefore remove chordality. Even when a graph stays chordal, a clique of size four certifies width at least three. The triangle above illustrates the separate difficulty of candidate lists.

The observer uses [maximum cardinality search](https://doi.org/10.1137/0213035). For each vertex, check that its already selected neighbors form a clique. It suffices to test adjacency to the most recently selected member, because its own earlier neighbors already passed the clique test. Success gives a perfect elimination order in reverse. The largest earlier-neighbor count then equals treewidth by the witnessed clique lower bound and the matching elimination upper bound.

If a check fails, the lower bound keeps all previously certified cliques and at least two for a cycle. The upper bound counts the maximum number of selected vertices still adjacent to an unselected vertex. A path decomposition uses this frontier immediately before each selection plus the next vertex. Every edge occurs when its later endpoint joins and each vertex remains until its last neighbor joins. Width is bag size minus one. A lower bound above two refutes width two. An upper bound above two alone leaves the question open.

[Bucket elimination](https://ics.uci.edu/~dechter/publications/r48b.pdf) gives a possible exact method when the **full cost graph** has small bags. Eliminate a variable by summing incident factors for each assignment in its bag and minimizing over that variable. A table costs work proportional to the product of domain sizes times the number of combined factors. Model each preserved unit with a Boolean activation variable and constrain every view writing that unit to activate it. Charging the Boolean once prevents double counting across otherwise disconnected regions. The original coverage measured direct enumeration. The new certificate solver uses a forest relaxation and clique matching before bounded enumeration.

## Where local choices change pressure

For a binary expression tree with register-only leaves and a result that may reuse a consumed operand, give each leaf one register. A parent of unequal labels needs the larger label if the larger subtree runs first. Equal labels require one extra register to hold the first result while evaluating the second. This [Sethi–Ullman](https://doi.org/10.1145/321607.321620) recurrence assumes reorderable independent subtrees. Shared values, fixed registers and values live through a call break that model.

Consider an abstract two-register machine. A non-recomputable value with no backing must enter and leave in register 0. A destructive operation takes and returns a different value in register 1. The one-instruction form clobbers register 0 while register 1 is occupied. The two-instruction form leaves register 0 alone. With unit costs and no other storage options, the short form needs a store and a reload, costing three against two. This constructed example illustrates a possible reversal. Establishing one on a real target requires the same function, two legal upstream choices, and downstream traces for both.

## Splits, reloads and recomputation

For a separate restricted spill problem, assume straight-line execution, valid memory copies, separate operand scratch and K interchangeable registers available to retain values between uses. Send K integral flow units along a timeline. Adjacent steps have capacity K and cost zero. A shortcut across each half-open use gap has capacity one and cost equal to the negative of the reload cost saved. Each integral path chooses nonoverlapping gaps for one register. Conversely, each valid retention schedule gives K paths by inserting idle steps. Thus minimum cost flow maximizes saved reload cost under these assumptions, as in [weighted interval scheduling for caching](https://cs.uwaterloo.ca/research/tr/2012/CS-2012-15.pdf#page=7).

Splitting lets two pieces of a lifetime use different homes. At a join every incoming path must supply the right value. A first store may enable several reloads, coupling gaps. A [rematerialization](https://doi.org/10.1145/143103.143143) may replace a reload only if operands and machine effects permit recomputation at that point. These choices change the domains themselves. The frozen-domain oracle establishes no minimum for spill selection, split points or reload placement.
