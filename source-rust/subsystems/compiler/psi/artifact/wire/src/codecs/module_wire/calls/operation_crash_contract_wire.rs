// Wire record codec for per-operation published crash routes and continuation routes.

use super::super::super::super::wire_fields::{CrashRoutes, Id, wire_record};
use terminal_psi::TerminalOperationCrashContract;

wire_record! {
    Contract: TerminalOperationCrashContract {
        machine: Id,
        operation: Id,
        published_routes: CrashRoutes,
        crash_continuations: CrashRoutes,
    }
}
