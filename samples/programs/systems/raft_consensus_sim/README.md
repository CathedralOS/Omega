# Five-node Raft simulator

Run the sample with `./target/release/xtask sample-gate --filter samples/programs/systems/raft_consensus_sim --no-cache`.

The driver chooses election timeouts and network changes in a fixed order.
Each round delivers requests in node order, drops traffic across the partition,
and collects responses before advancing the sender. A heartbeat carries the
new commit index to followers.

Nodes 1 and 2 keep the old leader during a split. Their write cannot reach
a majority. Nodes 3 through 5 elect a new leader and commit a conflicting
entry. After the heal, the old leader encounters a higher term and steps down.
Node 1 then loses a term 3 election because its last log term is stale.
Node 3 wins term 4 and repairs both divergent logs before the final write.

The simulator models three log slots per node, synchronous RPCs with immediate
prefix retries, and in-memory state. It omits crashes, persistence, snapshots
and membership changes.

- `main.omg` schedules the events and checks votes, commit timing and the
  final commands against the expected trace.
- `raft.omg` implements RequestVote, AppendEntries and quorum decisions.
  Index zero represents the empty prefix. Each positive replication reply
  acknowledges the entire leader log, so the leader can count replies for
  its last index directly.
- `safety.omg` checks term and commit monotonicity, vote stability, election
  safety, log matching and agreement on committed entries after every round.
