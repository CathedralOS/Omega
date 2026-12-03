"""Evaluate cross-file constant initializers with unit-local expression rows."""
from compiler_cases import run_cases


def constants(first):
    # 33 expression nodes per initializer. Each file fits the 16384-node
    # arena. Together the files exercise the normal per-file compilation path.
    expression = "+".join(["1"] * 17)
    return "".join(f"const C{i}:u32={expression};" for i in range(first, first + 250))


caller = ("use part1.omg;data Result=|part1|::Byte;"
          "const Answer:u32=|part1|::Base+Extra;const Extra:u32=20;const Seed:u32=20;"
          "machine main()->Result{match Answer==42 {true->42,_->7}}")
provider = "use main.omg;data Byte=u8;const Base:u32=|main|::Seed+2;const Extra:u32=5;"

def mixed_units():
    first = ("use part8.omg; data Result=|part8|::Byte; "
             "machine main()->Result { |part8|::answer() } public const Seed:u32=41;")
    last = ("use main.omg; public data Byte=u8; "
            "data Status [copy]{case Ready;case Done;} "
            "const Status::SEED:u32=|main|::Seed; "
            "public machine answer()->Byte {match Status::SEED==41 {true->42,_->1}}")
    middle = tuple(f"machine helper{i}()->u8{{{i}}}" for i in range(1, 8))
    return (first + constants(0), *middle, last + constants(250))


if __name__ == "__main__":
    run_cases(__doc__, [("cross-file", (caller + constants(0), provider + constants(250)), 42),
                        ("later-file", mixed_units(), 42)],
              [("cross-file-cycle", (caller, provider.replace("|main|::Seed", "|main|::Answer")), 1)])
