// Static interrupt selection lowers x86-64 interrupt-table installation and the
// token-authenticated operations that handlers invoke at runtime. `interrupt_installation`
// writes private callback entry addresses into the caller's IDT, runs the OS-supplied
// validation helper via `interrupt_installation_calls`, enforces architectural CPU, GDT,
// IDT, IST-stack, and simultaneous-arrival invariants via `interrupt_installation_guards`,
// commits the control root block and descriptor tables, and transfers control into the
// non-returning work body. `static_interrupts` lowers runtime `Context`, `ArrivalFrame`,
// `BeginCompletion`, and `FinishCompletion` operations against that published control root.
//
// Scope boundary: this module targets x86-64 static interrupt tables only and enforces
// architectural invariants (64-bit present interrupt gates, ring-0 long-mode code segments,
// disjoint aligned IST stacks); gate DPL policy (ring 0 vs. ring 3) belongs to the OS's
// `StaticInterruptTableValidation` helper rather than the compiler guards.

#[path = "interrupt_installation/interrupt_installation.rs"]
pub(crate) mod interrupt_installation;

pub(crate) mod interrupt_installation_calls;

#[path = "interrupt_installation_guards/interrupt_installation_guards.rs"]
pub(crate) mod interrupt_installation_guards;

pub(crate) mod static_interrupts;
