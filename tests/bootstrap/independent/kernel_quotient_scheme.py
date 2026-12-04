"""Build the kernel's quotient scheme and inspect the twenty declarations it produces."""
from compiler_cases import kernel_packet, run_cases


def quotient_request():
    return kernel_packet("quotient_scheme", ["quotient.omg", "term.omg", "levels.omg"])


if __name__ == "__main__":
    run_cases(__doc__, [("kernel-quotient-scheme", quotient_request(), 42)], [])
