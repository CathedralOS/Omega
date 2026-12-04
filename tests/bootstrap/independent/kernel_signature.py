"""Build the signature checker and verify prefix checking and transitive assumptions."""
from compiler_cases import kernel_packet, run_cases


def signature_request():
    modules = ["signature.omg", "inductive.omg", "typing.omg", "whnf.omg",
               "subst.omg", "term.omg", "levels.omg"]
    return kernel_packet("signature", modules)


if __name__ == "__main__":
    run_cases(__doc__, [("kernel-signature", signature_request(), 42)], [])
