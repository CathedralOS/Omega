"""Build the maintained typechecker and check a term and an unbound variable on Alpha."""
from compiler_cases import kernel_packet, run_cases


def typing_request():
    return kernel_packet("typing", ["typing.omg", "whnf.omg", "subst.omg", "term.omg", "levels.omg"])


if __name__ == "__main__":
    run_cases(__doc__, [("kernel-typing", typing_request(), 42)], [])
