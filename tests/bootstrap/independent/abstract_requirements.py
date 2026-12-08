"""Check the sandbox stream declarations without installing either host operation."""
from compiler_cases import ROOT, run_cases
from construct import encode


def streams_packet(*, invoke=False, subject=False, replace=None):
    core = ROOT / "source/library/core"
    streams = (core / "sandbox/streams.omg").read_bytes()
    if replace:
        before, after = replace
        assert streams.count(before) == 1
        streams = streams.replace(before, after)
    body = b'|streams|::SandboxOutput::write("x"); 42' if invoke else b'42'
    auth = (core / "authority/process_authority.omg").read_bytes()
    if subject:
        app = b"machine main()->u8 {42}"
        return encode([("core", 1)], [], [(0, app), (0, streams), (0, auth)], 0, b"main",
                      paths=["main.omg", "sandbox/streams.omg", "authority/process_authority.omg"])[0]
    app = b'use {omega}/language/core/sandbox/streams.omg; machine main()->u8 {' + body + b'}'
    units = [(0, app), (1, streams), (1, auth)]
    return encode([("app", 0), ("core", 1)], [], units, 0, b"main",
                  paths=["main.omg", "sandbox/streams.omg", "authority/process_authority.omg"])[0]


if __name__ == "__main__":
    successes = [
        ("bundled-streams", streams_packet(), 42),
        ("subject-streams", streams_packet(subject=True), 42),
    ]
    refusals = [
        ("uninstalled-output", streams_packet(invoke=True), 2),
        ("missing-reach", streams_packet(replace=(b" reaches |authority|::StandardOutput;", b";")), 1),
        ("unknown-authority", streams_packet(replace=(b"::StandardOutput;", b"::Absent;")), 1),
        ("unbound-result", streams_packet(subject=True, replace=(b"result >=", b"absent >=")), 2),
        ("bad-i32-literal", streams_packet(replace=(b"<= 255", b"<= 2147483648i32")), 1),
    ]
    run_cases(__doc__, successes, refusals)
