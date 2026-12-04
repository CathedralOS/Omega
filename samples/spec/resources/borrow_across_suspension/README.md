# Borrows held across suspension (wiki/spec/resources/suspension.md)

Valid holds a live borrow across a suspends? call without conflicting mutation; invalid mutates borrowed storage while the loan crosses suspension.
