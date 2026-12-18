# LZ77 and canonical Huffman blocks

This sample compresses borrowed binary blocks of up to 64 bytes. It uses a
small custom format for data with frequent zero and full-scale bytes.

The encoder greedily chooses the longest match in the previous 16 bytes,
preferring the nearest on ties. Matches span 3 through 18 bytes. Copying
forward one byte at a time lets the decoder expand overlapping runs.

The first byte gives the uncompressed size. The next byte stores four
two-bit Huffman lengths in symbol order. Each symbol starts with one
pseudocount so even an empty block has a complete code tree. Canonical
codes are assigned in increasing length, then symbol order.

| Symbol | Meaning | Following bits |
| --- | --- | --- |
| 0 | Zero byte | None |
| 1 | 255 byte | None |
| 2 | Other literal | Eight raw bits |
| 3 | Match | Four bits each for distance minus one and length minus three |

All fields are most significant bit first. The final byte is padded with
zero bits. The worst case is 16 header bits plus 64 eleven-bit literals,
so a 90-byte buffer suffices.
