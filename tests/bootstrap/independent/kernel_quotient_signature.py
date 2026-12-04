"""Build the quotient declarations and check them with the production signature checker."""
from compiler_cases import kernel_packet, run_cases


def quotient_signature_request():
    modules = ["quotient.omg", "signature.omg", "inductive.omg", "typing.omg",
               "whnf.omg", "subst.omg", "term.omg", "levels.omg"]
    return kernel_packet("quotient_signature", modules)


if __name__ == "__main__":
    run_cases(__doc__, [("quotient-signature", quotient_signature_request(), 42)], [])
