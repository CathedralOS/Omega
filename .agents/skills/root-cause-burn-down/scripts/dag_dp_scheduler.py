#!/usr/bin/env python3
"""Bottom-Up DAG DP Swarm Scheduler for root-cause-burn-down.

Reads a JSON backlog spec (from a file path or stdin), coalesces small sibling
leaves bottom-up to amortize fixed startup/build/CI overhead O, computes unlock
weight U(v) and critical-path depth D(v) in reverse topological order, and
prints the ranked ready frontier subject to host, shared-pin, and write-set caps.

Example input JSON:
{
  "max_total_workers": 4,
  "b_min_weight": 25,
  "host_caps": {"desktop": 2, "m4": 2, "intel": 2, "linux": 2},
  "pin_caps": {"none": 99, "bootstrap-pins": 2, "stage05": 2},
  "nodes": [
    {
      "id": "hub-1", "desc": "Raise arena cap", "weight": 7, "cost": 1.5,
      "overhead": 1.0, "host": "linux", "pin_group": "bootstrap-pins",
      "write_set": ["bootstrap/delta"], "deps": [], "active": true, "done": false
    }
  ]
}
"""

from collections import defaultdict, deque
from dataclasses import dataclass, field
import json
import sys


@dataclass
class Node:
    id: str
    desc: str
    weight: int
    cost: float
    overhead: float
    host: str
    pin_group: str
    write_set: set[str]
    deps: list[str] = field(default_factory=list)
    coalesce_key: str = ""
    active: bool = False
    done: bool = False


def _merge(new_id: str, items: list[Node], deps: list[str]) -> Node:
    if len(items) == 1:
        return items[0]
    return Node(
        id=new_id,
        desc=" + ".join(item.desc for item in items),
        weight=sum(item.weight for item in items),
        cost=sum(item.cost for item in items),
        overhead=items[0].overhead,
        host=items[0].host,
        pin_group=items[0].pin_group,
        write_set=set().union(*(item.write_set for item in items)),
        deps=deps,
        coalesce_key=items[0].coalesce_key,
    )


def coalesce_leaves(nodes: dict[str, Node], b_min_weight: int) -> dict[str, Node]:
    children: dict[str, list[str]] = defaultdict(list)
    for node_id, node in nodes.items():
        for dep in node.deps:
            children[dep].append(node_id)

    buckets: dict[tuple, list[Node]] = defaultdict(list)
    kept: dict[str, Node] = {}
    for node_id, node in nodes.items():
        is_leaf = len(children[node_id]) == 0
        if (
            is_leaf
            and not node.active
            and not node.done
            and node.coalesce_key
            and node.weight < b_min_weight
        ):
            key = (node.coalesce_key, node.pin_group, node.host, tuple(sorted(node.deps)))
            buckets[key].append(node)
        else:
            kept[node_id] = node

    for (ckey, _pin, _host, deps_tuple), group in buckets.items():
        group.sort(key=lambda item: -item.weight)
        batch: list[Node] = []
        batch_weight = 0
        batch_index = 1
        for item in group:
            batch.append(item)
            batch_weight += item.weight
            if batch_weight >= b_min_weight:
                merged_id = f"batch:{ckey}:{batch_index}"
                kept[merged_id] = _merge(merged_id, batch, list(deps_tuple))
                batch, batch_weight, batch_index = [], 0, batch_index + 1
        if batch:
            merged_id = batch[0].id if len(batch) == 1 else f"batch:{ckey}:{batch_index}"
            kept[merged_id] = _merge(merged_id, batch, list(deps_tuple))
    return kept


def run_bottom_up_dp(nodes: dict[str, Node]):
    fwd: dict[str, list[str]] = defaultdict(list)
    indeg = {node_id: 0 for node_id in nodes}
    for node_id, node in nodes.items():
        for dep in node.deps:
            if dep in nodes:
                fwd[dep].append(node_id)
                indeg[node_id] += 1

    queue = deque([node_id for node_id, degree in indeg.items() if degree == 0])
    topo: list[str] = []
    while queue:
        current = queue.popleft()
        topo.append(current)
        for nxt in fwd[current]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                queue.append(nxt)

    reach: dict[str, set[str]] = {}
    depth: dict[str, float] = {}
    for current in reversed(topo):
        if nodes[current].done:
            reach[current] = set()
            depth[current] = 0.0
            continue
        reachable = {current}
        max_child_depth = 0.0
        for nxt in fwd[current]:
            reachable |= reach[nxt]
            max_child_depth = max(max_child_depth, depth[nxt])
        reach[current] = reachable
        depth[current] = nodes[current].cost + max_child_depth

    unlock = {node_id: sum(nodes[x].weight for x in reach[node_id]) for node_id in topo}
    score = {
        node_id: (unlock[node_id] * depth[node_id]) / (nodes[node_id].overhead + nodes[node_id].cost)
        if not nodes[node_id].done
        else 0.0
        for node_id in topo
    }
    return topo, unlock, depth, score


def schedule_frontier(
    nodes: dict[str, Node],
    score: dict[str, float],
    host_caps: dict[str, int],
    pin_caps: dict[str, int],
    max_total_workers: int,
):
    active_hosts: dict[str, int] = defaultdict(int)
    active_pins: dict[str, int] = defaultdict(int)
    active_writes: set[str] = set()
    active_count = 0

    for node in nodes.values():
        if node.active and not node.done:
            active_hosts[node.host] += 1
            active_pins[node.pin_group] += 1
            active_writes |= node.write_set
            active_count += 1

    ready = [
        node
        for node in nodes.values()
        if not node.done and not node.active and all(nodes[d].done for d in node.deps if d in nodes)
    ]
    ready.sort(key=lambda node: -score[node.id])

    picked: list[Node] = []
    skipped: list[tuple[str, str]] = []
    for node in ready:
        if active_count >= max_total_workers:
            skipped.append((node.id, f"global cap ({max_total_workers})"))
            continue
        if active_hosts[node.host] >= host_caps.get(node.host, 2):
            skipped.append((node.id, f"host cap ({node.host})"))
            continue
        if active_pins[node.pin_group] >= pin_caps.get(node.pin_group, 99):
            skipped.append((node.id, f"pin cap ({node.pin_group})"))
            continue
        overlap = active_writes & node.write_set
        if overlap:
            skipped.append((node.id, f"write overlap ({sorted(overlap)})"))
            continue
        picked.append(node)
        active_hosts[node.host] += 1
        active_pins[node.pin_group] += 1
        active_writes |= node.write_set
        active_count += 1

    return picked, skipped


def main() -> int:
    raw_text = open(sys.argv[1], encoding="utf-8").read() if len(sys.argv) > 1 else sys.stdin.read()
    spec = json.loads(raw_text)
    raw_nodes = {
        entry["id"]: Node(
            id=entry["id"],
            desc=entry.get("desc", entry["id"]),
            weight=int(entry["weight"]),
            cost=float(entry["cost"]),
            overhead=float(entry.get("overhead", 1.0)),
            host=entry["host"],
            pin_group=entry.get("pin_group", "none"),
            write_set=set(entry.get("write_set", [entry["id"]])),
            deps=list(entry.get("deps", [])),
            coalesce_key=entry.get("coalesce_key", ""),
            active=bool(entry.get("active", False)),
            done=bool(entry.get("done", False)),
        )
        for entry in spec["nodes"]
    }
    nodes = coalesce_leaves(raw_nodes, int(spec.get("b_min_weight", 25)))
    topo, unlock, depth, score = run_bottom_up_dp(nodes)
    picked, skipped = schedule_frontier(
        nodes,
        score,
        spec.get("host_caps", {"desktop": 2, "m4": 2, "intel": 2, "linux": 2}),
        spec.get("pin_caps", {"none": 99, "bootstrap-pins": 2, "stage05": 2}),
        int(spec.get("max_total_workers", 4)),
    )

    print(f"{'Node':<28} {'State':<8} {'W':>4} {'U(v)':>5} {'D(v)':>5} {'Score':>7} {'Host':<8} {'Pin':<15}")
    print("-" * 92)
    for node_id in sorted(topo, key=lambda x: -score[x]):
        node = nodes[node_id]
        state = "DONE" if node.done else ("ACTIVE" if node.active else ("READY" if all(nodes[d].done for d in node.deps if d in nodes) else "BLOCKED"))
        print(f"{node_id:<28} {state:<8} {node.weight:>4} {unlock[node_id]:>5} {depth[node_id]:>5.1f} {score[node_id]:>7.1f} {node.host:<8} {node.pin_group:<15}")

    print("\nRECOMMENDED NEXT SPAWN(S):")
    for node in picked:
        print(f"  + {node.id} [{node.host}, pin={node.pin_group}, W={node.weight}, Score={score[node.id]:.1f}]: {node.desc}")
    if skipped:
        print("HELD BACK:")
        for node_id, reason in skipped:
            print(f"  - {node_id}: {reason}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
