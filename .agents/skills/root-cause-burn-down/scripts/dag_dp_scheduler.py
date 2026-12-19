#!/usr/bin/env python3
"""Bottom-Up DAG DP Swarm Scheduler with Vector Machine Specs & Live Load.

Reads a JSON backlog spec (file path or stdin), coalesces small sibling leaves
bottom-up to amortize fixed startup/build/CI overhead O, computes unlock weight
U(v) and critical-path depth D(v) in reverse topological order, and assigns
ready frontier nodes dynamically to the best eligible host minimizing effective
completion time under vector capacity (cores, RAM, disk, arch) and live load:

    T_eff(v, h) = ((O(v) + c(v)) / speed(h)) * (1 + alpha * load_ratio(h))

Usage:
    python3 dag_dp_scheduler.py [--probe] [spec.json]
"""

from __future__ import annotations

from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import argparse
import json
import subprocess
import sys


JOB_PROFILES: dict[str, tuple[float, float, float]] = {
    # profile: (req_cores, req_ram_gb, req_disk_gb)
    "omg-light": (1.0, 1.0, 1.0),
    "rust-release": (4.0, 4.0, 8.0),
    "boot-gamma": (2.0, 6.0, 6.0),
}

DEFAULT_HOSTS: dict[str, dict] = {
    "desktop": {
        "cores": 12.0, "ram_gb": 32.0, "disk_gb": 100.0, "speed": 1.6,
        "arch": "windows_x86_64", "live_load": 0.0, "ssh_host": None,
    },
    "m4": {
        "cores": 10.0, "ram_gb": 16.0, "disk_gb": 85.0, "speed": 2.0,
        "arch": "macos_arm64", "live_load": 0.0, "ssh_host": "omega-macbookair",
    },
    "intel": {
        "cores": 8.0, "ram_gb": 16.0, "disk_gb": 55.0, "speed": 1.0,
        "arch": "macos_x86_64", "live_load": 0.0, "ssh_host": "omega-mac-intel",
    },
    "linux": {
        "cores": 6.0, "ram_gb": 11.0, "disk_gb": 44.0, "speed": 1.2,
        "arch": "linux_x86_64", "live_load": 0.0, "ssh_host": "omega-linux",
    },
}


@dataclass
class HostSpec:
    name: str
    cores: float
    ram_gb: float
    disk_gb: float
    speed: float
    arch: str
    live_load: float = 0.0
    ssh_host: str | None = None
    used_cores: float = 0.0
    used_ram_gb: float = 0.0
    used_disk_gb: float = 0.0

    @property
    def free_cores(self) -> float:
        return max(0.0, self.cores - self.used_cores)

    @property
    def free_ram_gb(self) -> float:
        return max(0.0, self.ram_gb - self.used_ram_gb)

    @property
    def free_disk_gb(self) -> float:
        return max(0.0, self.disk_gb - self.used_disk_gb)

    @property
    def load_ratio(self) -> float:
        effective_used = max(self.used_cores, self.live_load)
        return effective_used / max(self.cores, 1.0)


@dataclass
class Node:
    id: str
    desc: str
    weight: int
    cost: float
    overhead: float
    pin_group: str
    write_set: set[str]
    req_cores: float = 2.0
    req_ram_gb: float = 4.0
    req_disk_gb: float = 4.0
    allowed_hosts: list[str] = field(default_factory=list)
    allowed_arches: list[str] = field(default_factory=list)
    assigned_host: str | None = None
    deps: list[str] = field(default_factory=list)
    coalesce_key: str = ""
    active: bool = False
    done: bool = False


def probe_remote_host(host: HostSpec) -> None:
    """Fast non-blocking SSH probe for live 1-min loadavg and free disk GiB."""
    if not host.ssh_host:
        return
    probe_cmd = (
        "python3 -c 'import os, shutil; "
        "l=os.getloadavg()[0]; "
        "d=shutil.disk_usage(os.path.expanduser(\"~\")).free/(1024**3); "
        "print(f\"{l:.2f} {d:.1f}\")'"
    )
    try:
        out = subprocess.check_output(
            ["ssh", "-n", "-o", "ConnectTimeout=3", "-o", "BatchMode=yes", host.ssh_host, probe_cmd],
            stderr=subprocess.DEVNULL,
            timeout=6,
            text=True,
        ).strip()
        load_str, disk_str = out.split()
        host.live_load = float(load_str)
        host.disk_gb = float(disk_str)
    except Exception:
        pass


def probe_all_hosts(hosts: dict[str, HostSpec]) -> None:
    with ThreadPoolExecutor(max_workers=len(hosts) or 1) as pool:
        list(pool.map(probe_remote_host, hosts.values()))


def _merge(new_id: str, items: list[Node], deps: list[str]) -> Node:
    if len(items) == 1:
        return items[0]
    return Node(
        id=new_id,
        desc=" + ".join(item.desc for item in items),
        weight=sum(item.weight for item in items),
        cost=sum(item.cost for item in items),
        overhead=items[0].overhead,
        pin_group=items[0].pin_group,
        write_set=set().union(*(item.write_set for item in items)),
        req_cores=max(item.req_cores for item in items),
        req_ram_gb=max(item.req_ram_gb for item in items),
        req_disk_gb=max(item.req_disk_gb for item in items),
        allowed_hosts=items[0].allowed_hosts,
        allowed_arches=items[0].allowed_arches,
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
            key = (
                node.coalesce_key,
                node.pin_group,
                tuple(sorted(node.allowed_hosts)),
                tuple(sorted(node.allowed_arches)),
                tuple(sorted(node.deps)),
            )
            buckets[key].append(node)
        else:
            kept[node_id] = node

    for (ckey, _pin, _hosts, _arches, deps_tuple), group in buckets.items():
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


def pick_best_host(node: Node, hosts: dict[str, HostSpec], load_alpha: float) -> tuple[HostSpec | None, float]:
    best: HostSpec | None = None
    best_teff = float("inf")
    for host in hosts.values():
        if node.allowed_hosts and host.name not in node.allowed_hosts:
            continue
        if node.allowed_arches and host.arch not in node.allowed_arches:
            continue
        if host.free_cores < node.req_cores or host.free_ram_gb < node.req_ram_gb or host.free_disk_gb < node.req_disk_gb:
            continue
        t_eff = ((node.overhead + node.cost) / max(host.speed, 0.1)) * (1.0 + load_alpha * host.load_ratio)
        if t_eff < best_teff:
            best_teff = t_eff
            best = host
    return best, best_teff


def evaluate_circuit_breakers(lane_telemetry: dict[str, dict]) -> dict[str, list[str]]:
    """Flag lanes where >= 2 smell signals trip (fragmentation, bloat, churn)."""
    tripped: dict[str, list[str]] = {}
    for lane, stats in lane_telemetry.items():
        reasons: list[str] = []
        items = int(stats.get("failing_items", 0))
        sites = int(stats.get("distinct_sites", 0))
        if items > 50 and sites * 10 > items * 7:
            reasons.append(f"fragmentation={sites}/{items} ({sites / items:.2f})")
        loc_per_fix = float(stats.get("loc_per_fix", 0.0))
        if loc_per_fix > 30.0:
            reasons.append(f"bloat={loc_per_fix:.0f} LOC/fix")
        churn = int(stats.get("module_churn", 0))
        if churn >= 4:
            reasons.append(f"churn={churn} consecutive PRs")
        if len(reasons) >= 2:
            tripped[lane] = reasons
    return tripped


def schedule_frontier(
    nodes: dict[str, Node],
    score: dict[str, float],
    hosts: dict[str, HostSpec],
    pin_caps: dict[str, int],
    max_total_workers: int,
    load_alpha: float,
    tripped_lanes: dict[str, list[str]] | None = None,
):
    tripped_lanes = tripped_lanes or {}
    active_pins: dict[str, int] = defaultdict(int)
    active_writes: set[str] = set()
    active_count = 0

    for node in nodes.values():
        if node.active and not node.done:
            active_pins[node.pin_group] += 1
            active_writes |= node.write_set
            active_count += 1
            host_name = node.assigned_host or (node.allowed_hosts[0] if len(node.allowed_hosts) == 1 else None)
            if host_name and host_name in hosts:
                hosts[host_name].used_cores += node.req_cores
                hosts[host_name].used_ram_gb += node.req_ram_gb
                hosts[host_name].used_disk_gb += node.req_disk_gb

    ready = [
        node
        for node in nodes.values()
        if not node.done and not node.active and all(nodes[d].done for d in node.deps if d in nodes)
    ]
    ready.sort(key=lambda node: -score[node.id])

    picked: list[tuple[Node, HostSpec, float]] = []
    skipped: list[tuple[str, str]] = []
    for node in ready:
        if active_count >= max_total_workers:
            skipped.append((node.id, f"global cap ({max_total_workers})"))
            continue
        if node.pin_group in tripped_lanes:
            skipped.append((node.id, f"CIRCUIT BREAKER ({node.pin_group}): {', '.join(tripped_lanes[node.pin_group])}"))
            continue
        if active_pins[node.pin_group] >= pin_caps.get(node.pin_group, 99):
            skipped.append((node.id, f"pin cap ({node.pin_group})"))
            continue
        overlap = active_writes & node.write_set
        if overlap:
            skipped.append((node.id, f"write overlap ({sorted(overlap)})"))
            continue
        host, t_eff = pick_best_host(node, hosts, load_alpha)
        if host is None:
            skipped.append((node.id, f"no host fits ({node.req_cores:.0f}c/{node.req_ram_gb:.0f}G/{node.req_disk_gb:.0f}G)"))
            continue
        node.assigned_host = host.name
        host.used_cores += node.req_cores
        host.used_ram_gb += node.req_ram_gb
        host.used_disk_gb += node.req_disk_gb
        active_pins[node.pin_group] += 1
        active_writes |= node.write_set
        active_count += 1
        picked.append((node, host, t_eff))

    return picked, skipped


def parse_node(entry: dict) -> Node:
    prof = JOB_PROFILES.get(entry.get("profile", ""), (2.0, 4.0, 4.0))
    allowed_hosts = list(entry.get("allowed_hosts", []))
    if not allowed_hosts and entry.get("host"):
        allowed_hosts = [entry["host"]]
    return Node(
        id=entry["id"],
        desc=entry.get("desc", entry["id"]),
        weight=int(entry["weight"]),
        cost=float(entry["cost"]),
        overhead=float(entry.get("overhead", 1.0)),
        pin_group=entry.get("pin_group", "none"),
        write_set=set(entry.get("write_set", [entry["id"]])),
        req_cores=float(entry.get("req_cores", prof[0])),
        req_ram_gb=float(entry.get("req_ram_gb", prof[1])),
        req_disk_gb=float(entry.get("req_disk_gb", prof[2])),
        allowed_hosts=allowed_hosts,
        allowed_arches=list(entry.get("allowed_arches", [])),
        assigned_host=entry.get("assigned_host") or (entry.get("host") if entry.get("active") else None),
        deps=list(entry.get("deps", [])),
        coalesce_key=entry.get("coalesce_key", ""),
        active=bool(entry.get("active", False)),
        done=bool(entry.get("done", False)),
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Bottom-Up DAG DP Swarm Scheduler")
    parser.add_argument("spec", nargs="?", help="JSON backlog file (default: stdin)")
    parser.add_argument("--probe", action="store_true", help="Probe live load/disk on remote SSH hosts")
    args = parser.parse_args()

    raw_text = open(args.spec, encoding="utf-8-sig").read() if args.spec else sys.stdin.read().lstrip("\ufeff")
    spec = json.loads(raw_text)

    host_defs = spec.get("hosts", DEFAULT_HOSTS)
    hosts = {
        name: HostSpec(
            name=name,
            cores=float(cfg["cores"]),
            ram_gb=float(cfg["ram_gb"]),
            disk_gb=float(cfg["disk_gb"]),
            speed=float(cfg.get("speed", 1.0)),
            arch=cfg.get("arch", "any"),
            live_load=float(cfg.get("live_load", 0.0)),
            ssh_host=cfg.get("ssh_host"),
        )
        for name, cfg in host_defs.items()
    }
    if args.probe:
        probe_all_hosts(hosts)

    raw_nodes = {entry["id"]: parse_node(entry) for entry in spec["nodes"]}
    nodes = coalesce_leaves(raw_nodes, int(spec.get("b_min_weight", 25)))
    topo, unlock, depth, score = run_bottom_up_dp(nodes)
    tripped_lanes = evaluate_circuit_breakers(spec.get("lane_telemetry", {}))
    picked, skipped = schedule_frontier(
        nodes,
        score,
        hosts,
        spec.get("pin_caps", {"none": 99, "bootstrap-pins": 2, "stage05": 2}),
        int(spec.get("max_total_workers", 4)),
        float(spec.get("load_alpha", 0.75)),
        tripped_lanes,
    )

    print("HOST FLEET CAPACITY (post-dispatch):")
    print(f"{'Host':<10} {'Arch':<15} {'Speed':>5} {'Load':>5} {'FreeCore':>8} {'FreeRAM':>8} {'FreeDisk':>9}")
    print("-" * 66)
    for host in hosts.values():
        print(
            f"{host.name:<10} {host.arch:<15} {host.speed:>5.1f} {host.live_load:>5.1f} "
            f"{host.free_cores:>7.1f}c {host.free_ram_gb:>7.1f}G {host.free_disk_gb:>8.1f}G"
        )

    print(f"\n{'Node':<28} {'State':<8} {'W':>4} {'U(v)':>5} {'D(v)':>5} {'Score':>7} {'Req':<10} {'Pin':<15}")
    print("-" * 92)
    for node_id in sorted(topo, key=lambda x: -score[x]):
        node = nodes[node_id]
        state = (
            "DONE" if node.done else
            ("ACTIVE" if node.active else
             ("READY" if all(nodes[d].done for d in node.deps if d in nodes) else "BLOCKED"))
        )
        req_str = f"{node.req_cores:.0f}c/{node.req_ram_gb:.0f}G"
        print(
            f"{node_id:<28} {state:<8} {node.weight:>4} {unlock[node_id]:>5} "
            f"{depth[node_id]:>5.1f} {score[node_id]:>7.1f} {req_str:<10} {node.pin_group:<15}"
        )

    print("\nRECOMMENDED NEXT SPAWN(S):")
    for node, host, t_eff in picked:
        print(
            f"  + {node.id} -> {host.name} (T_eff={t_eff:.2f}, pin={node.pin_group}, "
            f"W={node.weight}, Score={score[node.id]:.1f}): {node.desc}"
        )
    if tripped_lanes:
        print("\nCIRCUIT BREAKER ALERTS (RUN 1-WORKER HIDDEN-HUB AUDIT FIRST):")
        for lane, reasons in tripped_lanes.items():
            print(f"  ! lane={lane}: {', '.join(reasons)}")
    if skipped:
        print("HELD BACK:")
        for node_id, reason in skipped:
            print(f"  - {node_id}: {reason}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
