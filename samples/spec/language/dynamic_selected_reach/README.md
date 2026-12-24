# Service reach through a selected machine

[`observe`](local/main.omg) promises `reaches none`. It stores `QuietSource::get` in a local of type `SourceGet` and calls it. The type permits calls that reach `Journal`, but the selected machine returns its argument without using a service. The positive program calls it with 100 and exits successfully if it gets 100 back.

The [invalid twin](invalid_local/main.omg) changes the selection to `JournaledSource::get`, which calls `Journal::note`. The checker must report that this call contributes `Journal` to `observe`, exceeding its declared reach. Both projects select the same provider for `Journal` in Build.

Run both projects with `./target/release/xtask sample-gate --filter samples/spec/language/dynamic_selected_reach`. See [known dynamic selections](../../../../wiki/spec/language/effects.md#known-dynamic-selections).
