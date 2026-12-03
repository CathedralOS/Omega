"""Build the complete production term and universe-level modules and run them on Alpha."""
from compiler_cases import kernel_packet, run_cases


def kernel_request():
    return kernel_packet("complete", ["term.omg", "levels.omg"])


if __name__ == "__main__":
    run_cases(__doc__, (("kernel-terms", kernel_request(), 42),), ())
