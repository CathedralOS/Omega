# Fixed array with a text domain

The sample fills a three-byte field with `abc`, replaces the first byte with `B` and checks the length and all three bytes in a later state. The field carries the ASCII and UTF-8 domains across the write. The entry traps if the final bytes differ from `Bbc`.
