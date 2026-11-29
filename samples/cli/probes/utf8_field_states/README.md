# UTF-8 field across states

The first state writes `abc`. The next state replaces its first byte with `B`, and the last state reads it back. The field requires both ASCII and UTF-8, so an ASCII byte replacement preserves the entire sequence. The program traps if the read returns a different byte.
