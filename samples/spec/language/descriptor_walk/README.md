# Descriptor walk

Walk three firmware-style records stored in a field of caller-owned storage.
The runtime `descriptor_size` determines each step; the shared `Desc` view
reads the original byte buffer, and kinds 4 and 5 contribute 20 + 30 pages.
Native and Psi must both exit 50.

The map layout places the 48-byte buffer at offset zero on an eight-byte
boundary. The stride and the offsets passed between nested machines must
stay divisible by eight so that each record can be read at its declared
alignment. The upper bound of 32 leaves 16 bytes for the final record.
The loop transfers control with constant stack usage.

Development runs use the normal target-specific `omega packages update` package workflow
before accepting the local standard library's program-entry binding.
