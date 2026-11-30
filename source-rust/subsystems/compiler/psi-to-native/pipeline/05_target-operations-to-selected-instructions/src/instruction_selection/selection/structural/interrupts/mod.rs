/*
We select static interrupt installation, helper calls, guard checks, stack/table
layouts, and static interrupt invocations in the selected instruction stream.
*/

pub(crate) mod interrupt_installation;

pub(crate) mod interrupt_installation_calls;

pub(crate) mod interrupt_installation_guards;

pub(crate) mod static_interrupts;
