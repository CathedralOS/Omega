// We split the quotient-scheme unit tests into three submodules: derived
// quotient combinators (`quotient_derived`), core scheme rules and assumption
// closure (`quotient_schemes`), and receiver policy filtering over squashed
// relations and proof evidence (`quotient_receiver_policies`).

mod quotient_derived;
mod quotient_receiver_policies;
mod quotient_schemes;
