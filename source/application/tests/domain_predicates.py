"""Check domain propositions with the Rust and Omega-written public CLIs."""
import argparse
import subprocess
import tempfile
from pathlib import Path


SMALL = "domain u16::Small requires self <= 10; "
INSPECT = "machine inspect(v: u16) requires v in Small {} "


def programs():
    for value, accepted in ((7, True), (10, True), (11, False)):
        yield f"literal {value}", SMALL + INSPECT + f"machine main() {{ inspect({value}u16); }}", accepted
    for guard, accepted in (("requires v <= 10", True), ("", False)):
        yield "forward " + guard, SMALL + INSPECT + f"machine forward(v: u16) {guard} {{ inspect(v); }} machine main() {{}}", accepted
    for value, accepted in ((7, True), (11, False)):
        yield f"result {value}", SMALL + f"machine f() -> u16 ensures result in Small {{ {value}u16 }} machine main() {{}}", accepted
    yield "carried evidence", SMALL + "machine f(v: u16 in Small) ensures v in Small {} machine main() {}", True
    yield "disjoined obligation", SMALL + "machine f(v: u16) requires v in Small || v == 11 {} machine main() { f(11u16); }", True
    for condition, value, accepted in (
        ("v in Small || other == 1", 7, True),
        ("v in Small || other == 1", 11, False),
        ("!(v in Small && other == 1)", 11, True),
        ("!(v in Small && other == 1)", 7, False),
    ):
        yield f"{condition}, unknown other, {value}", SMALL + (
            f"machine f(v: u16, other: u16) requires {condition} {{}} "
            f"machine forward(other: u16) {{ f({value}u16, other); }} machine main() {{}}"
        ), accepted
    for value, accepted in ((1, True), (3, False)):
        yield f"signed interval {value}", (
            "domain i16::Small requires self >= -2 && self <= 2; "
            f"machine f(v: i16) requires v in Small {{}} machine main() {{ f({value}i16); }}"
        ), accepted
    yield "connective precedence", (
        "domain u16::A requires self == 1 || self == 2 && self == 3; "
        "machine f(v: u16) requires v in A {} machine main() { f(1u16); }"
    ), True
    for predicate in (
        "(self <= 10 || self >= 15) && self <= 20",
        "!((self > 10) || self < 4)",
        "((self + 0) <= 10)",
    ):
        for value, accepted in ((7, True), (11, False)):
            yield f"{predicate}, {value}", (
                f"domain u16::Small requires {predicate}; " + INSPECT
                + f"machine main() {{ inspect({value}u16); }}"
            ), accepted
    for before, after, accepted in ((1, 0, True), (0, 1, False)):
        yield f"record argument before health changes from {before} to {after}", (
            "data Player [copy] { health: i32; } "
            "domain Player::Alive requires self.health > 0; "
            f"machine change(player: @mutable Player) -> u8 {{ player.health = {after}; 0 }} "
            "machine inspect(player: Player, marker: u8) requires player in Player::Alive {} "
            f"machine main() {{ mutable player: Player = Player {{ health: {before} }}; "
            "inspect(player, change(@mutable player)); }"
        ), accepted
    for value, accepted in ((4, True), (14, False)):
        yield f"nested domain {value}", SMALL + (
            "domain u16::Little requires self in Small; machine f(v: u16) requires v in Little {} "
            f"machine main() {{ f({value}u16); }}"
        ), accepted
    for value, accepted in ((7, True), (15, False)):
        yield f"declaration scope {value}", (
            "const MAX: u16 = 10; domain u16::Small requires self <= MAX; " + INSPECT
            + f"machine main() {{ let MAX: u16 = 20; inspect({value}u16); }}"
        ), accepted


def check(compilers, directory, entry, name, accepted,
          diagnostics=("cannot prove", "precondition not proved", "postcondition not proved")):
    for compiler in compilers:
        result = subprocess.run(
            [compiler, "--check", "--target", "windows_x86_64", entry],
            cwd=directory, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120,
        )
        output = result.stdout + result.stderr
        if result.returncode != int(not accepted) or (
            not accepted and not any(message in output for message in diagnostics)
        ):
            raise AssertionError(f"{name}, {compiler}: exit {result.returncode}\n{output}")


def guarded_contracts(compilers, directory):
    precond = ("cannot prove requires contract for call inspect", "callee requires precondition not proved")
    formation = ("contract arithmetic is not proved total", "division or remainder by zero not ruled out")
    for condition, value, accepted in (
        ("v != 0 && 10u16 / v > 0", 2, True),
        ("v != 0 && 10u16 / v > 0", 0, False),
        ("v != 0 && 10u16 / v > 0", 11, False),
        ("10u16 / v > 0 && v != 0", 2, True),
        ("10u16 / v > 0 && v != 0", 0, False),
        ("10u16 / v > 0 && v != 0", 11, False),
        ("10u16 / v > 0, v != 0", 2, True),
        ("10u16 / v > 0, v != 0", 0, False),
        ("10u16 / v > 0, v != 0", 11, False),
        ("10u16 % v == 0 && v != 0", 2, True),
        ("10u16 % v == 0 && v != 0", 0, False),
        ("10u16 % v == 0 && v != 0", 3, False),
        ("10u16 / v > 0 && !(v == 0)", 2, True),
        ("10u16 / v > 0 && !(v == 0)", 0, False),
        ("(10u16 / v > 0 && (v < 10 && v != 0))", 2, True),
        ("(v != 0 && (10u16 / v > 0 && v < 10))", 2, True),
        ("v == 0 && v == 1 || v == 2", 2, True),
        ("!(v == 0 && v == 1)", 0, True),
    ):
        (directory / "main.omg").write_text(
            f"machine inspect(v: u16) requires {condition} {{}} "
            f"machine main() {{ inspect({value}u16); }}"
        )
        check(compilers, directory, "main.omg", f"{condition} at {value}", accepted, precond)

    for a, b, accepted in ((1, 2, True), (1, 0, False)):
        (directory / "main.omg").write_text(
            "machine inspect(a: u16, b: u16) "
            "requires 10u16 / b > 0 && b == a + 1u16 && a < 10u16 {} "
            f"machine main() {{ inspect({a}u16, {b}u16); }}"
        )
        check(compilers, directory, "main.omg", f"chained arithmetic guard ({a}, {b})", accepted, precond)

    for value, accepted in ((2, True), (0, False)):
        (directory / "main.omg").write_text(
            "domain u16::DivTen requires 10u16 / self > 0 && self != 0; "
            "machine inspect(v: u16) requires v in DivTen {} "
            f"machine main() {{ inspect({value}u16); }}"
        )
        check(compilers, directory, "main.omg", f"reversed domain guard at {value}", accepted, precond)

    for condition in (
        "10u16 / v > 0",
        "v == 0 && 10u16 / v > 0",
        "10u16 / v > 0 && 10u16 / v != 0",
        "10u16 / v > 0 && (v != 0 || v == 0)",
        "(10u16 / v > 0) || (v != 0)",
    ):
        (directory / "main.omg").write_text(
            f"machine inspect(v: u16) requires {condition} {{}} machine main() {{ inspect(0u16); }}"
        )
        check(compilers, directory, "main.omg", condition, False, formation)

    (directory / "main.omg").write_text(
        "machine inspect(a: u16, b: u16) requires a / b > 0 && b / a > 0 {} "
        "machine main() { inspect(2u16, 2u16); }"
    )
    check(compilers, directory, "main.omg", "circular two-variable division", False, formation)

    (directory / "main.omg").write_text(
        "domain u16::Bad requires 10u16 / self > 0; "
        "machine inspect(v: u16) requires v in Bad {} machine main() { inspect(2u16); }"
    )
    check(compilers, directory, "main.omg", "domain predicate missing guard", False, formation)

    # Verify both written orders execute identically under Psi on valid input.
    (directory / "build.omg").write_text(
        "use main.omg as app;\n"
        'machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Application { name: "guards" }; '
        "Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main); }\n"
    )
    for label, condition in (
        ("forward guard run", "v != 0 && 10u16 / v > 0"),
        ("reversed guard run", "10u16 / v > 0 && v != 0"),
    ):
        (directory / "main.omg").write_text(
            f"machine inspect(v: u16) -> u16 requires {condition} {{ 10u16 / v }} "
            "machine main() crashes? Trap { "
            "transition inspect(2u16) == 5u16 { true -> ok(), _ -> bad() } "
            "machine ok() {} machine bad() crashes Trap { crash Trap; } }\n"
        )
        for compiler in compilers:
            result = subprocess.run(
                [compiler, "run", "--target", "windows_x86_64", "build.omg"],
                cwd=directory, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120,
            )
            if result.returncode:
                raise AssertionError(f"{label}, {compiler}: exit {result.returncode}\n{result.stdout}{result.stderr}")


def executable_membership(compilers, samples, directory):
    check(compilers, samples / "local", "main.omg", "branch carries its predicate", True)
    mismatch = ("domain declared on another carrier", "domain classifies", "err=51, stage=lower")
    check(compilers, samples / "invalid_local", "main.omg", "branch on the wrong carrier", False, mismatch)

    # Both outcomes of the same machine must execute on their actual operand.
    (directory / "build.omg").write_bytes((samples / "local" / "build.omg").read_bytes())
    (directory / "limits.omg").write_text("domain u16::Small requires self <= 20;\n")
    source = """use limits.omg;
domain u16::Small requires self <= 10;
data Mode [copy] { case On; case Off; }

machine local(v: u16) -> bool { v in Small }
machine arithmetic(v: u16) -> bool { v % 16u16 in u16::Small }
machine imported(v: u16) -> bool { v in |limits|::u16::Small }
machine on(v: Mode) -> bool { v in Mode::On }
machine borrowed(v: @Mode) -> bool { v in Mode::On }

machine main() crashes? Trap {
    let a: Mode = Mode::On;
    let b: Mode = Mode::Off;
    transition local(10u16) && !local(11u16)
        && arithmetic(26u16) && !arithmetic(27u16)
        && imported(20u16) && !imported(21u16)
        && on(a) && !on(b) && borrowed(@a) && !borrowed(@b) {
        true -> ok(), _ -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"""
    (directory / "main.omg").write_text(source)
    for compiler in compilers:
        result = subprocess.run(
            [compiler, "run", "--target", "linux_x86_64", "build.omg"],
            cwd=directory, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120,
        )
        if result.returncode:
            raise AssertionError(f"executable membership, {compiler}: {result.returncode}\n{result.stdout}{result.stderr}")

    # Isolate the executable carrier check from any machine contract diagnostics.
    (directory / "main.omg").write_text(
        SMALL + "machine fits(v: u8) -> bool { v in u16::Small } machine main() {}\n"
    )
    check(compilers, directory, "main.omg", "wrong carrier in executable expression", False, mismatch)

    # An unrelated sum's tag can have the same ordinal. Only its own values have that tag.
    for subject, diagnostic in (("u16", "value that is not a sum"), ("Left", "another type than its subject")):
        (directory / "main.omg").write_text(
            "data Left [copy] { case On; case Off; } data Right [copy] { case On; case Off; } "
            f"machine on(v: {subject}) -> bool {{ v in Right::On }} machine main() {{}}\n"
        )
        check(compilers, directory, "main.omg", f"{subject} in an unrelated sum", False,
              (diagnostic, "err=6, stage=lower"))


def predicate_calls(compilers, directory):
    for value, accepted in ((7, True), (11, False)):
        (directory / "main.omg").write_text(
            "machine inspect(x: u16) requires embed(x) <= embed(10u16) {} "
            f"machine main() {{ inspect({value}u16); }}\n"
        )
        check(compilers, directory, "main.omg", f"embedded operand {value}", accepted)

    definition = "machine small(value: u16) -> bool { value <= 10 }\n"
    for value, accepted in ((7, True), (11, False)):
        for condition, domain in (("small(x)", ""), ("x in Small", "domain u16::Small requires small(self);\n")):
            (directory / "main.omg").write_text(
                definition + domain + f"machine inspect(x: u16) requires {condition} {{}} "
                f"machine main() {{ inspect({value}u16); }}\n"
            )
            check(compilers, directory, "main.omg", f"{condition} on {value}", accepted)

    (directory / "limits.omg").write_text(
        "const LIMIT: u16 = 10; "
        "public machine fits(lo: u16, hi: u16) -> bool { lo <= hi && hi <= LIMIT }\n"
    )
    for low, high, accepted in ((2, 10, True), (10, 2, False), (2, 11, False)):
        (directory / "main.omg").write_text(
            "use limits.omg; const LIMIT: u16 = 20; "
            "machine inspect(a: u16, b: u16) requires |limits|::fits(a, b) {} "
            f"machine main() {{ inspect({low}u16, {high}u16); }}\n"
        )
        check(compilers, directory, "main.omg", f"scoped predicate ({low}, {high})", accepted)

    (directory / "main.omg").write_text(
        "use limits.omg; machine inspect(x: u16) requires |limits|::missing(x) {} machine main() {}\n"
    )
    check(compilers, directory, "main.omg", "unknown qualified predicate", False,
          ("no visible declaration", "err=6, stage=lower"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rust", type=Path)
    parser.add_argument("omega", type=Path)
    args = parser.parse_args()
    compilers = [args.rust.resolve(strict=True), args.omega.resolve(strict=True)]
    repository = Path(__file__).resolve().parents[3]
    fixtures = repository / "tests" / "fixtures" / "domains"
    for tier, accepted in (("pass", True), ("fail", False)):
        directory = fixtures / tier / "record_copy_field_bounds"
        check(compilers, directory, "main.omg", f"{tier} record field overwrite", accepted)
    language = repository / "samples/spec/language"
    with tempfile.TemporaryDirectory() as tmp:
        guarded_contracts(compilers, Path(tmp))
        executable_membership(compilers, language / "domain_carrier_identity", Path(tmp))
        predicate_calls(compilers, Path(tmp))
    aliases = language / "alias_fact_transfer"
    for name, accepted in (("local", True), ("invalid_local", False)):
        check(compilers, aliases / name, "main.omg", name, accepted)

    # Copying a record can discharge a field precondition on the way to a
    # recursive call. The cycle must still strictly decrease its named measure.
    ranks = language / "nested_machine_lexicographic_rank"
    check(compilers, ranks / "local", "main.omg", "record rank decreases", True)
    check(compilers, ranks / "invalid_local", "main.omg", "record rank preserved", False,
          ("cannot prove the `terminates by` measure decreases", "termination measure does not strictly decrease"))

    scalar_ranks = language / "nested_machine_signed_rank"
    check(compilers, scalar_ranks / "local", "main.omg", "signed complement decreases", True)
    check(compilers, scalar_ranks / "invalid_local", "main.omg", "signed complement preserves a cycle", False,
          ("cannot prove the `terminates by` measure decreases", "termination measure does not strictly decrease"))

    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for name, read, overwrite, accepted in (
            ("just-written index", "written", "", True),
            ("different index", "observed", "", False),
            ("later overwrite", "written", "s.values[written] = 9;", False),
        ):
            (tmp / "main.omg").write_text(
                "data Slots { fence: u64; values: [u64; 2]; }"
                "machine update(s: @mutable Slots, written: u64, observed: u64) -> u64 "
                "requires written < 2, observed < 2 ensures result == 7 {"
                f"s.values[written] = 7; {overwrite} s.values[{read}]"
                "} machine main() { mutable s: Slots = Slots { fence: 99, values: [3, 4] };"
                "_ = update(@mutable s, 0, 0); }"
            )
            check(compilers, tmp, "main.omg", name, accepted)

    termination = fixtures.parent / "termination"
    for tier, accepted in (("pass", True), ("fail", False)):
        directory = termination / tier / "record_rank_field_write"
        check(compilers, directory, "main.omg", f"{tier} ranked field write", accepted,
              ("cannot prove the `terminates by` measure decreases", "termination measure does not strictly decrease"))

    source = (termination / "pass" / "record_rank_field_write" / "main.omg").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for name, change, argument in (
            ("earlier component overwritten", "next_progress.outer = 200;", "next_progress.inner - 1"),
            ("both ranked fields preserved", "next_progress.other = 200;", "next_progress.inner"),
            ("read before restoring the original field",
             "next_progress.inner = 200; let previous: u64 = next_progress.inner - 1; "
             "next_progress.inner = progress.inner;", "previous"),
        ):
            changed = source.replace("next_progress.other = 200;", change)
            changed = changed.replace("inner: next_progress.inner - 1", f"inner: {argument}")
            (directory / "main.omg").write_text(changed)
            check(compilers, directory, "main.omg", name, False,
                  ("cannot prove the `terminates by` measure decreases", "termination measure does not strictly decrease"))

    # The self-host currently refuses standing data invariants through @write at
    # the field read. A declared machine contract can observe its own parameters.
    standing = language / "data_where_standing" / "write_only" / "controls"
    for name in ("invalid_store", "relational_debt"):
        invariant = "cannot prove that this write preserves invariant"
        check([compilers[0]], standing / name, "main.omg", name, False, (invariant,))
        check([compilers[1]], standing / name, "main.omg", name, False,
              (invariant, "read through write-only borrow"))

    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for name, source, accepted in programs():
            (directory / "main.omg").write_text(source + "\n")
            check(compilers, directory, "main.omg", name, accepted)

        (directory / "lib").mkdir()
        (directory / "lib" / "limits.omg").write_text(
            "const MAX: u16 = 10;\ndomain u16::Small requires self <= MAX;\npublic " + INSPECT + "\n"
        )
        (directory / "build.omg").write_text(
            "use main.omg as app;\n"
            'machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Application { name: "domain" }; '
            "Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main); }\n"
        )
        for value, accepted in ((7, True), (15, False)):
            (directory / "main.omg").write_text(
                "use lib/limits.omg;\nconst MAX: u16 = 20;\n"
                f"machine main() {{ |limits|::inspect({value}u16); }}\n"
            )
            check(compilers, directory, "build.omg", f"imported declaration scope {value}", accepted)

        for module, limit in (("strict", 10), ("loose", 20)):
            (directory / module).mkdir()
            (directory / module / f"{module}.omg").write_text(
                f"domain u16::Small requires self <= {limit};\npublic " + INSPECT + "\n"
            )
        for module, other, accepted in (("loose", "strict", True), ("strict", "loose", False)):
            (directory / "main.omg").write_text(
                "use strict/strict.omg;\nuse loose/loose.omg;\n"
                f"machine main() {{ |{other}|::inspect(3u16); |{module}|::inspect(15u16); }}\n"
            )
            check(compilers, directory, "build.omg", f"{module}::Small", accepted)


if __name__ == "__main__":
    main()
