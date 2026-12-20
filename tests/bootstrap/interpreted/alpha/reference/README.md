# Alpha reference tests

| Retained file | Role | Deletion condition |
| --- | --- | --- |
| `build.omg`, `main.omg`, `lib/` | Small independent Alpha interpreter written in Omega (`omega build tests/bootstrap/interpreted/alpha/reference/build.omg`, executed by `diamond-py.sh` and `alpha_execution.rs`). | Delete with the differential gate when checked native correspondence subsumes it. |
| `alpha_ref.py` | Legacy Python Alpha interpreter retained temporarily for `services/process_domain.py` and `delta/delta_literal_compiler.py`. | Delete once those callers move to the Omega reference VM. |
| `diamond-py.sh` | Compares the selected audited seed with the independent interpreter. | Delete with the reference interpreter. |
