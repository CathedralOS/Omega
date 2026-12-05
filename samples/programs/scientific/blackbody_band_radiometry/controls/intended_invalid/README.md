# Intended invalid quadrature

From this directory, run `omega --check --target linux_x86_64 build.omg`.
The control isolates the panel-count requirement from the sample’s quadrature
machine. It supplies 321 panels where the contract permits 1 through 320.
The checker must refuse that call and identify the requirement in `expected.txt`.
