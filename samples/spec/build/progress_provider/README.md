# Progress-qualified scheduler handles

`Scheduler::grant` returns a `SchedulerHandle in WeakFair`. The `WeakFair` domain satisfies `ProgressProfile`, and its access policy names `Scheduler::grant` as the issuer. The sample also checks a caller of `Scheduler::notify`. The caller declares `reaches Scheduler` and passes the provider table explicitly. [Progress profiles](../../../../wiki/spec/language/termination.md)

Run the source check from this directory with `omega --check scheduler.omg`.

In `build.omg`, each hosted target binds `Scheduler::notify` to the `notify` field of its `provider` parameter. This tells native code where to find the function address. Calling that address requires a table from an admitted supplier. Here `entry_start` creates local storage, so the sample gate expects native compilation to refuse the call with the diagnostic in `expected_native_error.txt`. [Foreign table dispatch](../../../../wiki/spec/build/foreign_bindings.md)
