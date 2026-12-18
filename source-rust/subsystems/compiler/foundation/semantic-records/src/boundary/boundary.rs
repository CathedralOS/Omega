// We group the target-boundary record vocabularies shared across source
// contracts, Psi, and native lowering: nominal callback identities, raw-byte
// foreign import/export locators, and program entry slot contracts.

pub(crate) mod callback_identities;

pub(crate) mod foreign_locator;

pub(crate) mod program_entry;
