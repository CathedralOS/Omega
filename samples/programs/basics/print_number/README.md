# Print number

The program sums `[10, 20, 30, 40, 50]`, converts the result into three decimal digits, and writes them to the console. The [expected output](expected_stdout.txt) pins the computed line separately from the success banner, which also mentions 150. The program exits 0 after Enter or EOF.

From the repository root, run the native executable and the Psi interpreter against the same expected output:

```sh
./target/release/xtask sample-gate --exact --filter samples/programs/basics/print_number
```
