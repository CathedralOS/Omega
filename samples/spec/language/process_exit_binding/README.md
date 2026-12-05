# process_exit_binding

On Linux x86-64 the program prints `before` followed by a newline, then calls `ProcessExit::exit_process(pick(35))` and exits with status 35. The sample gate checks both observations under native execution and Psi.

The Build grants the bundled `system` dependency both `StandardOutput` and `ProcessExit`. The entry and its helper declare the same two services in their `reaches` clauses.
