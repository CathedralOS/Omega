# Task activation declarations

The worker keeps its token across the suspending call to `Sleeper::park`. The separate `settle` machine consumes a `Task<T> in Task::Live<T>` with `suspends? blocks? TaskLifecycle::finish` and returns its outcome. The checker rejects the same call in `invalid_unqualified_task`, where the parameter omits the live-task domain.

The application entry sets a field in local storage and returns normally. Neither helper runs at startup. Run both checks from the repository root with `./target/release/xtask sample-gate --filter samples/spec/language/task_activation_surface`.
