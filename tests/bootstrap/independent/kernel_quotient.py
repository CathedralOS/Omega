"""Build the maintained quotient module and inspect its twenty declarations on Alpha."""
from compiler_cases import kernel_packet, run_cases


def quotient_request():
    return kernel_packet("quotient", ["quotient.omg", "term.omg", "levels.omg"])


if __name__ == "__main__":
    run_cases(__doc__, (("kernel-quotient", quotient_request(), 42),), ())
