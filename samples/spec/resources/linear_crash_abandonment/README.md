# Linear value across crash abandonment (wiki/spec/language/effects.md, ownership.md)

Valid abandons a linear value on a crash Trap path while disposing it on the normal path; invalid leaks the linear value on the normal path.
