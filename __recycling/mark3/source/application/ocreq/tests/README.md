# Request staging tests

Build the request application for the machine running the tests. From the repository root on Linux x86-64, run:

```sh
omega build --target linux_x86_64 --build-dir /tmp/ocreq source/application/ocreq/build.omg
python3 source/application/ocreq/tests/request_staging.py /tmp/ocreq/omega-program
```

The driver uses `omega` on PATH. Pass `--omega /path/to/omega` to choose another compiler. The request fixtures target `macos_arm64` because the test inspects the returned Psi artifact as data.

The Omega project in `subjects/` writes one OCREQ subject for each named case. The driver verifies its bytes against the independent reference digest before it frames the request, computes or deliberately corrupts the subject commitment, and runs the request application. The shared bootstrap lineage vectors also test malformed offsets and the exact 65,536-byte staging limit. Additional multi-file subjects (`build.omg` + entry source) check root Build routing and `builder.proof.index_expansion_terms` exhaustion (`Incomplete`, halt tag 2, code 38) for both standalone mathematical laws and record-index / domain-index compatibility proofs.
