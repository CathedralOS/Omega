# UTF-8 literal views

`classify` takes a UTF-8 byte view and compares its contents with `"quit"`. It returns 70 for a match and 71 otherwise, both in the Wrapping domain. The entry passes the qualified literal, checks for 70 and traps if the comparison took the other branch.
