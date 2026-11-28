# Plain and UTF-8 byte arrays

The sample stores `"GATE"` in a plain four-byte array and `"gate"` in a UTF-8 array of the same size. It reads the first and last bytes of the plain array, then passes the text bytes to a slice comparison. The entry returns normally only if the reads produce `G` and `E` and the comparison matches `"gate"`. A mismatch traps.
