This control passes an unconstrained index to a three-element array. From this
directory, run `omega --check --target linux_x86_64 build.omg`. The check must
reject `values[index]` in `rejected.omg` with the diagnostic recorded in
[expected_error.txt](expected_error.txt).
