// Integration tests verifying zero heap allocations on the <=1024-bit inline fast path
// (via a counting global allocator) plus an ignored throughput comparison harness.

use bignum::{BigInt, BigRational, ExactFloat, IeeeRounding, IntegerBitwiseOperation};
use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

// Serializes allocation-counting regions because `ALLOC_COUNT`/`ALLOC_BYTES` are process-global.
static TEST_SERIALIZE: Mutex<()> = Mutex::new(());

struct CountingAllocator;

static ALLOC_COUNT: AtomicUsize = AtomicUsize::new(0);
static ALLOC_BYTES: AtomicUsize = AtomicUsize::new(0);

#[global_allocator]
static GLOBAL_ALLOCATOR: CountingAllocator = CountingAllocator;

unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
        ALLOC_BYTES.fetch_add(layout.size(), Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
        ALLOC_BYTES.fetch_add(new_size, Ordering::Relaxed);
        unsafe { System.realloc(pointer, layout, new_size) }
    }
}

fn measure_allocs<R>(operation: impl FnOnce() -> R) -> (R, usize, usize) {
    let _guard = TEST_SERIALIZE
        .lock()
        .unwrap_or_else(|poisoned_lock| poisoned_lock.into_inner());
    let start_count = ALLOC_COUNT.load(Ordering::SeqCst);
    let start_bytes = ALLOC_BYTES.load(Ordering::SeqCst);
    let result = operation();
    let end_count = ALLOC_COUNT.load(Ordering::SeqCst);
    let end_bytes = ALLOC_BYTES.load(Ordering::SeqCst);
    (result, end_count - start_count, end_bytes - start_bytes)
}

#[test]
fn inline_fast_path_performs_zero_heap_allocations() {
    use std::fmt::Write as _;

    // Pre-allocate a small formatting buffer outside the measured region so
    // `Display` tests only measure `BigInt` itself.
    let mut format_buffer = String::with_capacity(512);
    let padded_decimal = format!("-{}42", "0".repeat(310));
    let maximum_inline_hex = "f".repeat(256);

    let ((), allocs, bytes) = measure_allocs(|| {
        // 1. Small & 128-bit ring ops, shifts, bitwise, gcd.
        let negative_operand =
            BigInt::from_i128(-170_141_183_460_469_231_731_687_303_715_884_105_727);
        let positive_operand =
            BigInt::from_u128(340_282_366_920_938_463_463_374_607_431_768_211_455);
        let sum = negative_operand.add(&positive_operand);
        let difference = positive_operand.sub(&negative_operand);
        let ring_product = sum.mul(&difference);
        let (ring_quotient, ring_remainder) = ring_product.div_rem(&difference).unwrap();
        assert_eq!(ring_quotient, sum);
        assert!(ring_remainder.is_zero());
        assert_eq!(negative_operand.gcd(&positive_operand), BigInt::from_u64(1));
        let shifted = difference.shl_bits(200).shr_bits(200);
        assert_eq!(shifted, difference);
        let bitwise_result =
            negative_operand.bitwise(&positive_operand, IntegerBitwiseOperation::Xor);
        assert!(!bitwise_result.is_zero());

        // 2. Full 16-limb (1024-bit) parsing, Display, Knuth division, and bitwise.
        let maximum_inline = BigInt::from_str_radix(&maximum_inline_hex, 16).unwrap();
        assert_eq!(maximum_inline.bit_length(), 1024);
        let half = maximum_inline.shr_bits(1);
        let restored = half.add(&half).add(&BigInt::from_u64(1));
        assert_eq!(restored, maximum_inline);

        let eight_limb_a = BigInt::from_u64(1).shl_bits(511).add(&BigInt::from_u64(17));
        let eight_limb_b = BigInt::from_u64(1).shl_bits(510).add(&BigInt::from_u64(29));
        let product_16 = eight_limb_a.mul(&eight_limb_b);
        let (knuth_quotient, knuth_remainder) = product_16.div_rem(&eight_limb_b).unwrap();
        assert_eq!(knuth_quotient, eight_limb_a);
        assert!(knuth_remainder.is_zero());

        format_buffer.clear();
        write!(&mut format_buffer, "{maximum_inline}").unwrap();
        let reparsed = BigInt::from_decimal_str(&format_buffer).unwrap();
        assert_eq!(reparsed, maximum_inline);

        assert_eq!(
            BigInt::from_decimal_str(&padded_decimal),
            Some(BigInt::from_i64(-42))
        );

        // Eight by nine limbs need a seventeenth limb only on a final carry.
        let one = BigInt::from_u64(1);
        let left = one.shl_bits(511).add(&one);
        let right = one.shl_bits(512).add(&one);
        let expected = one.shl_bits(1023).add(&left).add(&one.shl_bits(512));
        assert_eq!(left.mul(&right), expected);
        let left = BigRational::from_integer(left);
        let right = BigRational::from_integer(right);
        let expected = BigRational::from_integer(expected);
        assert_eq!(left.mul(&right), expected);
        assert_eq!(
            ExactFloat::Finite(left).mul(&ExactFloat::Finite(right)),
            ExactFloat::Finite(expected)
        );

        // 3. BigRational & ExactFloat arithmetic and IEEE rounding.
        let one_tenth = BigRational::from_decimal_str("0.1").unwrap();
        let two_tenths = BigRational::from_decimal_str("0.2").unwrap();
        let rational_sum = one_tenth.add(&two_tenths);
        assert_eq!(rational_sum.to_f64().to_bits(), 0.3f64.to_bits());
        assert_eq!(rational_sum.to_f32().to_bits(), 0.3f32.to_bits());
        let rational_product = one_tenth.mul(&two_tenths);
        let rational_quotient = rational_product.div(&one_tenth).unwrap();
        assert_eq!(
            rational_quotient.cmp_value(&two_tenths),
            std::cmp::Ordering::Equal
        );

        let first_exact_float = ExactFloat::from_f64(1.5);
        let second_exact_float = ExactFloat::from_f64(0.25);
        assert_eq!(first_exact_float.add(&second_exact_float).to_f64(), 1.75);
        assert_eq!(first_exact_float.mul(&second_exact_float).to_f64(), 0.375);
        assert_eq!(first_exact_float.div(&second_exact_float).to_f64(), 6.0);
    });

    assert_eq!(
        allocs, 0,
        "expected 0 heap allocations on inline <=1024-bit fast path, observed {allocs} ({bytes} bytes)"
    );

    // Transparent heap spill beyond 1024 bits (no hard caps).
    let one = BigInt::from_u64(1);
    let carried = one.shl_bits(511).mul(&one.shl_bits(513));
    assert_eq!(carried, one.shl_bits(1024));

    let huge_a = BigInt::from_u64(1)
        .shl_bits(2048)
        .add(&BigInt::from_u64(97));
    let huge_b = BigInt::from_u64(1)
        .shl_bits(1536)
        .add(&BigInt::from_u64(41));
    let product = huge_a.mul(&huge_b);
    let (quotient, remainder) = product.div_rem(&huge_a).unwrap();
    assert_eq!(quotient, huge_b);
    assert!(remainder.is_zero());

    let huge_rational = BigRational::from_integer(product)
        .div(&BigRational::from_integer(huge_b))
        .unwrap();
    assert_eq!(huge_rational.to_integer_exact(), Some(huge_a));
}

#[test]
#[ignore]
fn bench_inline_vs_heap_throughput_and_allocations() {
    const INT_ITERATIONS: u64 = 100_000;
    const MULTI_ITERATIONS: u64 = 20_000;
    const RATIONAL_ITERATIONS: u64 = 20_000;

    // 1. Small/1-2 limb BigInt ring arithmetic (common compiler bounds & const-eval).
    let start = Instant::now();
    let (checksum_small, allocations_small, bytes_small) = measure_allocs(|| {
        let mut accumulator = BigInt::from_i64(1);
        for step in 1..=INT_ITERATIONS {
            let left = BigInt::from_u64(step.wrapping_mul(6364136223846793005).wrapping_add(1));
            let right = BigInt::from_i64(-((step as i64) * 17 + 3));
            let sum = left.add(&right);
            let product = sum.mul(&BigInt::from_u64((step % 97) + 3));
            let (quotient, remainder) =
                product.div_rem(&BigInt::from_u64((step % 31) + 2)).unwrap();
            let mixed = quotient
                .bitwise(&remainder, IntegerBitwiseOperation::Xor)
                .shr_bits(1);
            accumulator = accumulator.add(&mixed);
        }
        black_box(accumulator)
    });
    let elapsed_small = start.elapsed();

    // 2. Multi-limb (4-to-8 limb, <= 512 bit) Knuth division, multiplication, gcd, shifts.
    let wide_left = BigInt::from_u128(0x1234_5678_9abc_def0_fedc_ba98_7654_3211)
        .shl_bits(192)
        .add(&BigInt::from_u128(
            0xdead_beef_cafe_babe_0123_4567_89ab_cdef,
        ));
    let wide_right = BigInt::from_u128(0x0fed_cba9_8765_4321_1111_2222_3333_4445)
        .shl_bits(64)
        .add(&BigInt::from_u64(0x5555_6666_7777_8889));
    let start = Instant::now();
    let (multi_limb_checksum, multi_limb_allocations, multi_limb_bytes) = measure_allocs(|| {
        let mut checksum = 0u64;
        for step in 1..=MULTI_ITERATIONS {
            let shifted = wide_left.add(&BigInt::from_u64(step));
            let product = shifted.mul(&wide_right);
            let (quotient, remainder) = product.div_rem(&wide_right).unwrap();
            let greatest_common = quotient.gcd(&wide_right);
            checksum ^= remainder.magnitude_words().first().copied().unwrap_or(0);
            checksum ^= greatest_common
                .magnitude_words()
                .first()
                .copied()
                .unwrap_or(0);
        }
        black_box(checksum)
    });
    let multi_limb_duration = start.elapsed();

    let left = BigInt::from_u64(1).shl_bits(511);
    let right = BigInt::from_u64(1).shl_bits(512).add(&BigInt::from_u64(1));
    let ((), allocations, bytes) = measure_allocs(|| {
        for step in 1..=MULTI_ITERATIONS {
            let factor = left.add(&BigInt::from_u64(step));
            black_box(factor.mul(&right));
        }
    });
    println!("1024-bit products ({MULTI_ITERATIONS} iters): allocs={allocations} | bytes={bytes}");

    // 3. BigRational & ExactFloat arithmetic + IEEE binary64/binary32 rounding.
    let one_tenth = BigRational::from_decimal_str("0.1").unwrap();
    let three_sevenths = BigRational::from_integer(BigInt::from_i64(3))
        .div(&BigRational::from_integer(BigInt::from_i64(7)))
        .unwrap();
    let start = Instant::now();
    let (checksum_rational, allocations_rational, bytes_rational) = measure_allocs(|| {
        let mut bits_xor = 0u64;
        for step in 1..=RATIONAL_ITERATIONS {
            let value = BigRational::from_decimal_str("12345.6789").unwrap();
            let step_rational = BigRational::from_integer(BigInt::from_u64(step));
            let combined = value
                .add(&one_tenth)
                .mul(&three_sevenths)
                .sub(&step_rational)
                .div(&BigRational::from_integer(BigInt::from_u64(
                    (step % 13) + 1,
                )))
                .unwrap();
            bits_xor ^= combined
                .to_f64_with_rounding(IeeeRounding::NearestTiesToEven)
                .to_bits();
            bits_xor ^= u64::from(
                combined
                    .to_f32_with_rounding(IeeeRounding::TowardZero)
                    .to_bits(),
            );
            let exact = ExactFloat::from_f64(f64::from_bits(bits_xor | 0x3ff0_0000_0000_0000));
            bits_xor ^= exact.add(&ExactFloat::from_f64(0.25)).to_f64().to_bits();
        }
        black_box(bits_xor)
    });
    let elapsed_rational = start.elapsed();

    println!(
        "small_int ({INT_ITERATIONS} iters): {:.2} ms | allocs={} | bytes={} | words={}",
        elapsed_small.as_secs_f64() * 1000.0,
        allocations_small,
        bytes_small,
        checksum_small.magnitude_words().len(),
    );
    println!(
        "multi_limb ({MULTI_ITERATIONS} iters): {:.2} ms | allocs={} | bytes={} | checksum={multi_limb_checksum}",
        multi_limb_duration.as_secs_f64() * 1000.0,
        multi_limb_allocations,
        multi_limb_bytes,
    );
    println!(
        "rational_float ({RATIONAL_ITERATIONS} iters): {:.2} ms | allocs={} | bytes={} | checksum={checksum_rational}",
        elapsed_rational.as_secs_f64() * 1000.0,
        allocations_rational,
        bytes_rational,
    );
}
