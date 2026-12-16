#!/usr/bin/env python3
"""Whole-repo static dead-code and cleanup scanner for Omega's Rust workspace.

Reads only git-tracked `.rs` files under `source-rust/` (never scanning
`target/` or `.agents/worktree/`), builds one in-memory identifier index, and
reports candidate dead public APIs, unconstructed enum variants, degenerate
single-variant enums, always-None Option fields, and production lint allows
grouped by compiler subsystem.
"""

import argparse
import re
import subprocess
from collections import defaultdict


SKIP_FN_NAMES = {
    "new", "default", "from", "into", "try_from", "try_into", "fmt", "eq",
    "ne", "cmp", "partial_cmp", "hash", "clone", "drop", "deref", "deref_mut",
    "as_ref", "as_mut", "borrow", "borrow_mut", "index", "index_mut", "next",
    "size_hint", "into_iter", "from_iter", "extend", "main", "serialize",
    "deserialize", "source", "description", "cause", "visit", "encode", "decode",
}


def get_files():
    out = subprocess.check_output(["git", "ls-files", "source-rust/"], text=True)
    return [f for f in out.splitlines() if f.endswith(".rs")]


def classify_subsystem(path):
    if path.startswith("source-rust/subsystems/compiler/source-to-psi/"):
        return "source-to-psi"
    if path.startswith("source-rust/subsystems/compiler/psi/"):
        return "psi"
    if path.startswith("source-rust/subsystems/interpreter/"):
        return "interpreter"
    if path.startswith("source-rust/subsystems/compiler/psi-to-code/") or path.startswith(
        "source-rust/subsystems/compiler/psi-to-native/"
    ):
        return "psi-to-code"
    if path.startswith("source-rust/subsystems/compiler/foundation/"):
        return "compiler-foundation"
    if path.startswith("source-rust/subsystems/compiler/build/"):
        return "build"
    if path.startswith("source-rust/subsystems/package-manager/"):
        return "packages"
    if path.startswith("source-rust/application/"):
        return "cli"
    if path.startswith("source-rust/foundation/"):
        return "foundation"
    return "other"


def is_test_path(path):
    parts = path.split("/")
    return (
        "tests" in parts
        or path.endswith("_tests.rs")
        or path.endswith("_test.rs")
        or "/test_" in path
        or "benches" in parts
    )


def strip_line_comments(text):
    return re.sub(r"//.*", "", text)


def main():
    parser = argparse.ArgumentParser(description="Whole-repo dead-code scanner")
    parser.add_argument(
        "--subsystem",
        help="Show all findings for one subsystem (e.g. source-to-psi, psi, psi-to-code, build, packages, interpreter, compiler-foundation, cli)",
    )
    parser.add_argument(
        "--all",
        action="store_true",
        help="Print every finding without truncating per category",
    )
    args = parser.parse_args()

    files = get_files()
    print(f"Scanning {len(files)} tracked Rust files under source-rust/...")

    tok_total = defaultdict(int)
    pair_total = defaultdict(int)
    tok_files = defaultdict(set)
    file_texts = {}

    for path in files:
        try:
            text = open(path, "r", encoding="utf-8", errors="ignore").read()
        except OSError:
            continue
        file_texts[path] = text
        for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_]{2,}\b", text):
            tok_total[tok] += 1
            tok_files[tok].add(path)
        for pair in re.findall(r"\b[A-Z][A-Za-z0-9_]+::[A-Z][A-Za-z0-9_]+\b", text):
            pair_total[pair] += 1

    dead_pub_fns = defaultdict(list)
    dead_pub_consts = defaultdict(list)
    dead_pub_types = defaultdict(list)
    unconstructed_variants = defaultdict(list)
    single_variant_enums = defaultdict(list)
    always_none_fields = defaultdict(list)
    prod_allows = defaultdict(list)

    for path, text in file_texts.items():
        if is_test_path(path) or "side_table" in path or "/derive/" in path or "build.rs" in path:
            continue
        sub = classify_subsystem(path)
        if args.subsystem and sub != args.subsystem:
            continue

        cfg_test = re.search(r"#\[cfg\(test\)\]", text)
        prod = text[: cfg_test.start()] if cfg_test else text
        clean = strip_line_comments(prod)

        lines = clean.splitlines()
        brace_depth = 0
        trait_impl_depth = None

        for lineno, line in enumerate(lines, 1):
            stripped = line.strip()
            if "#[allow(dead_code)]" in stripped or "#[allow(unused_" in stripped:
                prod_allows[sub].append((path, lineno, stripped))

            if trait_impl_depth is None and re.search(r"\bimpl\b[^\{]*\bfor\b[^\{]*\{", stripped):
                trait_impl_depth = brace_depth

            if trait_impl_depth is None:
                m_fn = re.match(
                    r"pub(?:\(crate\))?\s+(?:const\s+)?(?:async\s+)?(?:unsafe\s+)?fn\s+([a-z][a-z0-9_]{3,})\b",
                    stripped,
                )
                if m_fn:
                    name = m_fn.group(1)
                    if name not in SKIP_FN_NAMES and tok_total[name] == 1:
                        dead_pub_fns[sub].append((path, lineno, name))

                m_const = re.match(
                    r"pub(?:\(crate\))?\s+(?:const|static)\s+([A-Z][A-Z0-9_]{3,})\s*:",
                    stripped,
                )
                if m_const:
                    name = m_const.group(1)
                    if tok_total[name] == 1:
                        dead_pub_consts[sub].append((path, lineno, name))

                m_type = re.match(
                    r"pub(?:\(crate\))?\s+(?:struct|enum|type)\s+([A-Z][A-Za-z0-9_]{3,})\b",
                    stripped,
                )
                if m_type:
                    name = m_type.group(1)
                    if tok_total[name] == 1:
                        dead_pub_types[sub].append((path, lineno, name))

            brace_depth += line.count("{") - line.count("}")
            if trait_impl_depth is not None and brace_depth <= trait_impl_depth:
                trait_impl_depth = None

        for m in re.finditer(r"pub\s+enum\s+([A-Z][A-Za-z0-9_]+)\s*\{", clean):
            ename = m.group(1)
            idx = m.end()
            depth = 1
            while idx < len(clean) and depth > 0:
                if clean[idx] == "{":
                    depth += 1
                elif clean[idx] == "}":
                    depth -= 1
                idx += 1
            body = clean[m.end() : idx - 1]
            d = 0
            cur = []
            vlist = []
            for ch in body:
                if ch in "({[":
                    d += 1
                elif ch in ")}]":
                    d -= 1
                if ch == "," and d == 0:
                    vlist.append("".join(cur))
                    cur = []
                else:
                    cur.append(ch)
            if cur:
                vlist.append("".join(cur))
            variants = []
            for v in vlist:
                v = re.sub(r"/\*.*?\*/", "", v, flags=re.S)
                v = re.sub(r"#\[[^\]]*\]", "", v).strip()
                vm = re.match(r"([A-Z][A-Za-z0-9_]*)", v)
                if vm:
                    variants.append(vm.group(1))
            if len(variants) == 1:
                single_variant_enums[sub].append((path, ename, variants[0]))
            elif len(variants) > 1:
                for vname in variants:
                    if pair_total[f"{ename}::{vname}"] == 0 and f"Self::{vname}" not in text:
                        if tok_total[vname] <= 2:
                            unconstructed_variants[sub].append((path, f"{ename}::{vname}"))

        for m in re.finditer(r"\bpub\s+([a-z][a-z0-9_]{5,})\s*:\s*Option<", clean):
            fname = m.group(1)
            if tok_total[fname] <= 15:
                has_non_none = False
                for rf in tok_files[fname]:
                    rtxt = file_texts[rf]
                    for im in re.finditer(rf"\b{fname}\s*:\s*([^\n,\}}]+)", rtxt):
                        val = im.group(1).strip()
                        if val != "None" and not val.startswith("Option<"):
                            has_non_none = True
                            break
                    if has_non_none:
                        break
                    if re.search(rf"\.{fname}\s*=|\.({fname})\.(replace|insert|get_or_insert)", rtxt):
                        has_non_none = True
                        break
                    if re.search(rf"[,{{\s]{fname}\s*[,\}}]", rtxt):
                        if not re.search(rf"let\s+.*\{{\s*[^}}]*\b{fname}\b", rtxt):
                            has_non_none = True
                            break
                if not has_non_none:
                    always_none_fields[sub].append((path, fname, tok_total[fname]))

    limit = None if (args.all or args.subsystem) else 20
    all_subs = sorted(
        set(
            list(dead_pub_fns)
            + list(dead_pub_consts)
            + list(dead_pub_types)
            + list(unconstructed_variants)
            + list(single_variant_enums)
            + list(always_none_fields)
            + list(prod_allows)
        )
    )
    print("\n================ CODEBASE SWEEP REPORT ================\n")
    for sub in all_subs:
        print(f"=== {sub} ===")
        print(f"  Dead pub fns (1 occ):        {len(dead_pub_fns[sub])}")
        print(f"  Dead pub consts/statics:     {len(dead_pub_consts[sub])}")
        print(f"  Dead pub types:              {len(dead_pub_types[sub])}")
        print(f"  Unconstructed enum variants: {len(unconstructed_variants[sub])}")
        print(f"  Single-variant pub enums:    {len(single_variant_enums[sub])}")
        print(f"  Always-None Option fields:   {len(always_none_fields[sub])}")
        print(f"  Production allow(dead/unus): {len(prod_allows[sub])}")
        for label, items in [
            ("DEAD_FN", dead_pub_fns[sub]),
            ("DEAD_CONST", dead_pub_consts[sub]),
            ("DEAD_TYPE", dead_pub_types[sub]),
            ("UNCONSTRUCTED_VARIANT", unconstructed_variants[sub]),
            ("ALWAYS_NONE_FIELD", always_none_fields[sub]),
            ("PROD_ALLOW", prod_allows[sub]),
        ]:
            shown = items if limit is None else items[:limit]
            for item in shown:
                print(f"    [{label}] {item}")
            if limit is not None and len(items) > limit:
                print(f"    [{label}] ... +{len(items) - limit} more (run with --subsystem {sub})")
        print()


if __name__ == "__main__":
    main()
