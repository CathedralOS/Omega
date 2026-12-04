# Specific unsafe atom vs parent Unsafe (wiki/spec/resources/native_borrows.md)

Valid upgrades a shared slice borrow with Build::enable_unsafe::<BorrowMutabilityUpgrade>; invalid attempts Build::enable_unsafe::<Unsafe>.
