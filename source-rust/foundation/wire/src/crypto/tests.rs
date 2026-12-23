// Known-answer, streaming-split, and SHA-MBLES collision-detection tests for
// `wire::crypto` (`sha256`, `blake3`, `sha1_checked`).

use super::blake3;
use super::sha1_checked::Sha1;
use super::sha256::Sha256;

fn to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut encoded_hex = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        encoded_hex.push(HEX[(byte >> 4) as usize] as char);
        encoded_hex.push(HEX[(byte & 0x0f) as usize] as char);
    }
    encoded_hex
}

fn from_hex(hex: &str) -> Vec<u8> {
    hex.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| {
            let high_digit = (pair[0] as char).to_digit(16).expect("hex digit") as u8;
            let low_digit = (pair[1] as char).to_digit(16).expect("hex digit") as u8;
            (high_digit << 4) | low_digit
        })
        .collect()
}

fn blake3_pattern(byte_count: usize) -> Vec<u8> {
    (0..byte_count)
        .map(|byte_index| (byte_index % 251) as u8)
        .collect()
}

#[test]
fn sha256_matches_nist_fips_180_4_vectors() {
    assert_eq!(
        to_hex(&Sha256::digest(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        to_hex(&Sha256::digest(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        to_hex(&Sha256::digest(
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
        )),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    assert_eq!(
        to_hex(&Sha256::digest(
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
        )),
        "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
    );

    // 1,000,000 'a' bytes streamed in uneven chunks.
    let mut hasher = Sha256::new();
    let chunk = [b'a'; 137];
    let mut remaining_byte_count = 1_000_000usize;
    while remaining_byte_count > 0 {
        let chunk_byte_count = remaining_byte_count.min(chunk.len());
        hasher.update(&chunk[..chunk_byte_count]);
        remaining_byte_count -= chunk_byte_count;
    }
    assert_eq!(
        to_hex(&hasher.finalize()),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );
}

#[test]
fn sha256_streaming_chunk_boundaries_match_one_shot() {
    let input: Vec<u8> = (0..192)
        .map(|byte_index| (byte_index * 37 + 11) as u8)
        .collect();
    for input_byte_count in 0..=input.len() {
        let input_prefix = &input[..input_byte_count];
        let one_shot_digest = Sha256::digest(input_prefix);
        for chunk_byte_count in [1usize, 7, 13, 55, 56, 63, 64] {
            let mut hasher = Sha256::new();
            for chunk in input_prefix.chunks(chunk_byte_count) {
                hasher.update(chunk);
            }
            assert_eq!(
                hasher.finalize(),
                one_shot_digest,
                "SHA-256 mismatch at input_byte_count={input_byte_count}, chunk={chunk_byte_count}"
            );
        }
    }
}

#[test]
fn blake3_matches_official_test_vectors_and_streaming_splits() {
    // Official BLAKE3 test vectors (input[i] = i % 251).
    let vectors: &[(usize, &str)] = &[
        (
            0,
            "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        ),
        (
            1,
            "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213",
        ),
        (
            63,
            "e9bc37a594daad83be9470df7f7b3798297c3d834ce80ba85d6e207627b7db7b",
        ),
        (
            64,
            "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98",
        ),
        (
            65,
            "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee",
        ),
        (
            1023,
            "10108970eeda3eb932baac1428c7a2163b0e924c9a9e25b35bba72b28f70bd11",
        ),
        (
            1024,
            "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7",
        ),
        (
            1025,
            "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444",
        ),
        (
            2048,
            "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a",
        ),
        (
            2049,
            "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030",
        ),
        (
            4096,
            "015094013f57a5277b59d8475c0501042c0b642e531b0a1c8f58d2163229e969",
        ),
        (
            8192,
            "aae792484c8efe4f19e2ca7d371d8c467ffb10748d8a5a1ae579948f718a2a63",
        ),
        (
            16384,
            "f875d6646de28985646f34ee13be9a576fd515f76b5b0a26bb324735041ddde4",
        ),
        (
            102400,
            "bc3e3d41a1146b069abffad3c0d44860cf664390afce4d9661f7902e7943e085",
        ),
    ];

    for &(input_byte_count, expected_digest) in vectors {
        assert_eq!(
            blake3::hash(&blake3_pattern(input_byte_count)).to_hex(),
            expected_digest,
            "official BLAKE3 vector mismatch at input_byte_count={input_byte_count}"
        );
    }

    // Official "abc" vector:
    assert_eq!(
        blake3::hash(b"abc").to_hex(),
        "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
    );

    // Official 2048-byte, 3072-byte, 8192-byte, 16384-byte, 102400-byte SIMD vs byte-by-byte streaming:
    for &input_byte_count in &[
        0usize, 1, 63, 64, 65, 1023, 1024, 1025, 2048, 3072, 4096, 5120, 7168, 8192, 8193, 9216,
        16384, 17408, 25600, 102400,
    ] {
        let input = blake3_pattern(input_byte_count);
        let expected_hash = blake3::hash(&input);

        // Stream in 1-byte / 37-byte / 1000-byte increments (bypasses full-chunk SIMD when <1024).
        let mut short_chunk_hasher = blake3::Hasher::new();
        for input_chunk in input.chunks(37) {
            short_chunk_hasher.update(input_chunk);
        }
        assert_eq!(
            expected_hash,
            short_chunk_hasher.finalize(),
            "one-shot vs 37-byte streaming mismatch at input_byte_count={input_byte_count}"
        );

        let mut wide_chunk_hasher = blake3::Hasher::new();
        for input_chunk in input.chunks(3333) {
            wide_chunk_hasher.update(input_chunk);
        }
        assert_eq!(
            expected_hash,
            wide_chunk_hasher.finalize(),
            "one-shot vs 3333-byte streaming mismatch at input_byte_count={input_byte_count}"
        );
    }

    // Verify chunk-range CV precomputation matches serial `Hasher::update` bit-for-bit
    // across domain prefixes and boundary lengths.
    let prefix = b"psi-terminal-semantic-fingerprint\0\x01\x02\x03\x04\x05\x06\x07\x08";
    let chunk_len = blake3::CHUNK_LEN_BYTES;
    let first_tail = chunk_len - prefix.len();
    for &payload_len in &[
        first_tail + chunk_len + 1,
        first_tail + chunk_len * 2,
        first_tail + chunk_len * 2 + 1,
        first_tail + chunk_len * 17 + 53,
        first_tail + chunk_len * 260,
        first_tail + chunk_len * 260 + 1,
    ] {
        let payload = blake3_pattern(payload_len);
        let mut serial = blake3::Hasher::new();
        serial.update(prefix);
        serial.update(&payload);
        let expected = serial.finalize();

        let aligned = &payload[first_tail..];
        let full_chunks = (aligned.len() - 1) / chunk_len;
        let mut cvs = vec![[0u32; 8]; full_chunks];
        blake3::hash_full_chunks_range(&aligned[..full_chunks * chunk_len], 1, &mut cvs);
        let mut chunked = blake3::Hasher::new();
        chunked.update(prefix);
        chunked.update(&payload[..first_tail]);
        chunked.add_full_chunk_chaining_values(&cvs);
        chunked.update(&aligned[full_chunks * chunk_len..]);
        assert_eq!(
            expected,
            chunked.finalize(),
            "chunk-range CV hash mismatch at payload_len={payload_len}"
        );
    }
}

#[test]
fn blake3_simd_matches_scalar_across_lengths_alignments_and_counter_wrap() {
    let lengths: &[usize] = &[
        0, 1, 63, 64, 65, 1023, 1024, 1025, 2048, 4095, 4096, 4097, 8191, 8192, 8193, 16384, 32768,
        65536, 131072, 1_048_576,
    ];
    let buffer = blake3_pattern(1_048_576 + 32);

    for &byte_count in lengths {
        let input = &buffer[..byte_count];
        let simd_hash = blake3::hash(input);
        let scalar_hash = blake3::hash_scalar_reference(input);
        assert_eq!(
            simd_hash, scalar_hash,
            "SIMD vs scalar mismatch at byte_count={byte_count}"
        );
    }

    // Unaligned slice offsets covering 8-chunk AVX2 and 4-chunk SSE4.1/NEON tails.
    for offset in [1usize, 3, 7, 15, 31] {
        for byte_count in [4096usize, 8192, 12288, 13312, 17408] {
            let input = &buffer[offset..offset + byte_count];
            assert_eq!(
                blake3::hash(input),
                blake3::hash_scalar_reference(input),
                "unaligned SIMD vs scalar mismatch at offset={offset}, byte_count={byte_count}"
            );
        }
    }

    // Streaming arbitrary chunk splits against scalar reference.
    let stream_input = &buffer[..25_000];
    let expected = blake3::hash_scalar_reference(stream_input);
    for split in [
        1usize, 17, 63, 64, 65, 1023, 1024, 1025, 4095, 4096, 4097, 8191, 8192, 8193,
    ] {
        let mut hasher = blake3::Hasher::new();
        for piece in stream_input.chunks(split) {
            hasher.update(piece);
        }
        assert_eq!(
            hasher.finalize(),
            expected,
            "streaming split={split} mismatch against scalar reference"
        );
    }

    // High base_counter crossing u32::MAX within a single 8-chunk SIMD batch.
    let chunk_count = 15usize;
    let chunks_bytes = &buffer[..chunk_count * blake3::CHUNK_LEN_BYTES];
    let mut simd_cvs = vec![[0u32; 8]; chunk_count];
    let mut scalar_cvs = vec![[0u32; 8]; chunk_count];
    let wrap_counter = u64::from(u32::MAX) - 3;
    blake3::hash_full_chunks_range(chunks_bytes, wrap_counter, &mut simd_cvs);
    blake3::hash_full_chunks_scalar_reference(chunks_bytes, wrap_counter, &mut scalar_cvs);
    assert_eq!(
        simd_cvs, scalar_cvs,
        "chunk counter u32::MAX wrap mismatch between SIMD and scalar"
    );
}

#[test]
#[ignore = "throughput microbenchmark; run with --release -- --ignored --nocapture"]
fn blake3_throughput_benchmark() {
    use std::hint::black_box;
    use std::time::Instant;

    for (label, size, iterations) in [
        ("1MiB", 1 << 20, 64usize),
        ("16MiB", 16 << 20, 16usize),
        ("200MiB", 200 << 20, 3usize),
    ] {
        let data = blake3_pattern(size);
        let warmup = blake3::hash(black_box(&data));
        let start = Instant::now();
        let mut last = warmup;
        for _ in 0..iterations {
            last = blake3::hash(black_box(&data));
        }
        let elapsed = start.elapsed().as_secs_f64();
        let gib_per_sec = (size as f64 * iterations as f64) / elapsed / (1024.0 * 1024.0 * 1024.0);
        let scalar_iters = if size >= (16 << 20) { 1usize } else { 4usize };
        let scalar_start = Instant::now();
        let mut scalar_last = last;
        for _ in 0..scalar_iters {
            scalar_last = blake3::hash_scalar_reference(black_box(&data));
        }
        let scalar_elapsed = scalar_start.elapsed().as_secs_f64();
        let scalar_gib_per_sec =
            (size as f64 * scalar_iters as f64) / scalar_elapsed / (1024.0 * 1024.0 * 1024.0);
        assert_eq!(last, scalar_last);
        eprintln!(
            "BLAKE3_BENCH {label}: simd={gib_per_sec:.2} GiB/s | scalar={scalar_gib_per_sec:.2} GiB/s | speedup={:.2}x | digest={}",
            gib_per_sec / scalar_gib_per_sec,
            last.to_hex()
        );
    }
}

#[test]
fn sha1_checked_matches_fips_vectors_and_detects_shambles_collision() {
    let mut hasher = Sha1::new();
    hasher.update(b"");
    let collision_result = hasher.try_finalize();
    assert!(!collision_result.has_collision());
    assert_eq!(
        to_hex(collision_result.hash()),
        "da39a3ee5e6b4b0d3255bfef95601890afd80709"
    );

    let mut hasher = Sha1::new();
    hasher.update(b"abc");
    let collision_result = hasher.try_finalize();
    assert!(!collision_result.has_collision());
    assert_eq!(
        to_hex(collision_result.hash()),
        "a9993e364706816aba3e25717850c26c9cd0d89d"
    );

    let mut hasher = Sha1::new();
    hasher.update(b"hello world");
    let collision_result = hasher.try_finalize();
    assert!(!collision_result.has_collision());
    assert_eq!(
        to_hex(collision_result.hash()),
        "2aae6c35c94fcfb415dbe95f408b9ce91ee846ed"
    );

    // SHA-MBLES collision vector (same vector used by `package-manager` tests).
    let shambles = from_hex(
        "99040d047fe81780012000ff4b65792069732070617274206f66206120636f6c6c6973696f6e212049742773206120747261702179c61af0afcc054515d9274e7307624b1dc7fb23988bb8de8b575dba7b9eab31c1674b6d974378a827732ff5851c76a2e60772b5a47ce1eac40bb993c12d8c70e24a4f8d5fcdedc1b32c9cf19e31af2429759d42e4dfdb31719f587623ee552939b6dcdc459fca53553b70f87ede30a247ea3af6c759a2f20b320d760db64ff479084fd3ccb3cdd48362d96a9c430617caff6c36c637e53fde28417f626fec54ed7943a46e5f5730f2bb38fb1df6e0090010d00e24ad78bf92641993608e8d158a789f34c46fe1e6027f35a4cbfb827076c50eca0e8b7cca69bb2c2b790259f9bf9570dd8d4437a3115faff7c3cac09ad25266055c27104755178eaeff825a2caa2acfb5de64ce7641dc59a541a9fc9c756756e2e23dc713c8c24c9790aa6b0e38a7f55f14452a1ca2850ddd9562fd9a18ad42496aa97008f74672f68ef461eb88b09933d626b4f918749cc027fddd6c425fc4216835d0134d15285bab2cb784a4f7cbb4fb514d4bf0f6237cf00a9e9f132b9a066e6fd17f6c42987478586ff651af96747fb426b9872b9a88e4063f59bb334cc00650f83a80c42751b71974d300fc2819a2e8f1e32c1b51cb18e6bfc4db9baef675d4aaf5b1574a047f8f6dd2ec153a93412293974d928f88ced9363cfef97ce2e742bf34c96b8ef3875676fea5cca8e5f7dea0bab2413d4de00ee71ee01f162bdb6d1eafd925e6aebaae6a354ef17cf205a404fbdb12fc454d41fdd95cf2459664a2ad032d1da60a73264075d7f1e0d6c1403ae7a0d861df3fe5707188dd5e07d1589b9f8b6630553f8fc352b3e0c27da80bddba4c64020d",
    );
    let mut hasher = Sha1::new();
    hasher.update(&shambles);
    let collision_result = hasher.try_finalize();
    assert!(
        collision_result.has_collision(),
        "SHA-MBLES collision must be detected"
    );
}
