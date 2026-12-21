# Alpha reference tests

| Retained file | Role | Deletion condition |
| --- | --- | --- |
| `build.omg`, `main.omg`, `lib/` | Small independent Alpha interpreter written in Omega (`omega build tests/bootstrap/interpreted/alpha/reference/build.omg`, executed by `diamond-py.sh` and `alpha_execution.rs`). | Delete with the differential gate when checked native correspondence subsumes it. |
| `diamond-py.sh` | Compares the selected audited seed with the independent interpreter. | Delete with the reference interpreter. |
