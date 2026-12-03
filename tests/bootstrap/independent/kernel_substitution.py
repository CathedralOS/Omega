"""Build the maintained substitution, term and level modules and exercise capture avoidance."""
from compiler_cases import kernel_packet, run_cases


def substitution_request():
    return kernel_packet("substitution", ["subst.omg", "term.omg", "levels.omg"])


if __name__ == "__main__":
    run_cases(__doc__, (("kernel-substitution", substitution_request(), 42),), ())
