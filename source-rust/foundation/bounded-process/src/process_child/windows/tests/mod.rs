// Unit tests for Windows Job Object lifecycle, debug observation, and resource
// limit enforcement, using `worker.rs` as a self-re-exec child process.

mod lifecycle;
mod resource_limits;
mod support;
mod worker;
