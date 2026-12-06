/*
We select static interrupt installation, helper calls, guard checks, stack/table
layouts, and static interrupt invocations in the selected instruction stream.
*/

#[path = "interrupt_installation/interrupt_installation.rs"]
pub(crate) mod interrupt_installation;

pub(crate) mod interrupt_installation_calls;

#[path = "interrupt_installation_guards/interrupt_installation_guards.rs"]
pub(crate) mod interrupt_installation_guards;

pub(crate) mod static_interrupts;
