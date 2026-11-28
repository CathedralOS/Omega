# UTF-8 on state entry

The sample stores `A` in a byte buffer and lends a one-byte slice to `observe`. A successful UTF-8 check lets `checked` record its length. The entry checks that the recorded length is one and traps on a mismatch.
