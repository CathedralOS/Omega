# Framed RPC router

Run `./target/release/xtask sample-gate --filter samples/programs/systems/framed_rpc_router --no-cache` from the repository root. The sample feeds a deterministic byte stream to a connection in memory. It needs no socket or clock.

## Wire format

All integers use network byte order.

| Bytes | Field |
| --- | --- |
| 0 | Magic 0xa5 |
| 1 | Kind (1 open, 2 request, 3 response, 4 drain) |
| 2 | Service (0 control, 1 sum of octets, 2 CRC-32) |
| 3 | Payload length from 0 to 14 |
| 4–5 | Request ID |
| Next 0–14 | Payload, exactly four bytes for responses |
| Next 4 | IEEE CRC-32 of header and payload |
| Last 8 | SipHash-2-4 of header, payload and CRC |

The sample uses a public test key for reproducibility. It demonstrates frame verification and assumes a trusted fixture producer. A deployed protocol would need secret key management and replay protection.

## Reading the workload

- `traffic.omg` builds the stream using the big-endian codec in `codec.omg`. The response fixtures contain independently known answers for a binary sum and the CRC of `123456789`.
- `stream.omg` mirrors each input byte at offsets 32 apart. This costs two stores per byte and lets the receiver borrow contiguous header and payload views even across a wrap. Dispatch finishes before storage reuse. Invalid magic or an oversized length stops the receiver. A failed CRC or MAC drops that frame.
- `router.omg` tracks four direct-mapped slots by request ID modulo four. A collision refuses the new request. A response must match the full ID, service and expected result. Draining preserves pending work and closes the connection when the final reply arrives.
- `main.omg` splits 264 bytes across uneven reads, including an empty read. It checks partial delivery, six wraps, six refusals, out-of-order completion and a separate damaged stream. Separate checks cover a full 32-byte wrapped frame, wrong IDs and services, invalid magic, oversized lengths and CRC and MAC test vectors.

Starting from zero, each successful response multiplies the checksum by 65537 modulo 2^64, then XORs in the request ID in the high half and the result in the low half. ID 514 completes with 0xcbf43926, followed by ID 257 with 261. The resulting line is `0202ccf6051a3823`.
