"""Compile the full weak-head normalizer and exercise its reduction and budget rules."""
from compiler_cases import kernel_packet, run_cases


def normalization_request():
    return kernel_packet("normalization", ["whnf.omg", "subst.omg", "term.omg", "levels.omg"])


if __name__ == "__main__":
    run_cases(__doc__, [("kernel-normalization", normalization_request(), 42)], [])
