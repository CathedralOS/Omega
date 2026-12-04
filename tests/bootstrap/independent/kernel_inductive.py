"""Build the native-inductive checker and verify a Nat block and an empty block on Alpha."""
from compiler_cases import kernel_packet, run_cases


def inductive_request():
    modules = ["inductive.omg", "typing.omg", "whnf.omg", "subst.omg", "term.omg", "levels.omg"]
    return kernel_packet("inductive", modules)


if __name__ == "__main__":
    run_cases(__doc__, [("kernel-inductive", inductive_request(), 42)], [])
