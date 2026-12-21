// Host OS clock reader for `native-provider-runtime`, returning raw nanoseconds
// without introducing a modeled epoch.

#[cfg(any(unix, test))]
const NANOSECONDS_PER_SECOND: u64 = 1_000_000_000;
#[cfg(any(not(unix), test))]
const WINDOWS_CLOCK_REALTIME: u32 = 0;
#[cfg(any(not(unix), test))]
const WINDOWS_CLOCK_MONOTONIC: u32 = 1;

#[cfg(any(unix, test))]
pub(crate) fn timespec_to_nanoseconds<S, N>(seconds: S, nanoseconds: N) -> std::io::Result<u64>
where
    u64: TryFrom<S> + TryFrom<N>,
{
    let seconds = u64::try_from(seconds)
        .map_err(|_| std::io::Error::other("host clock precedes its nonnegative epoch"))?;
    let nanoseconds = u64::try_from(nanoseconds)
        .map_err(|_| std::io::Error::other("host clock returned negative nanoseconds"))?;
    if nanoseconds >= NANOSECONDS_PER_SECOND {
        return Err(std::io::Error::other(
            "host clock returned an invalid timespec",
        ));
    }
    seconds
        .checked_mul(NANOSECONDS_PER_SECOND)
        .and_then(|value| value.checked_add(nanoseconds))
        .ok_or_else(|| std::io::Error::other("host clock exceeds u64 nanoseconds"))
}

#[cfg(unix)]
fn read_unix_clock_nanoseconds(clock_id: libc::clockid_t) -> std::io::Result<u64> {
    let mut reading = std::mem::MaybeUninit::<libc::timespec>::uninit();
    if unsafe { libc::clock_gettime(clock_id, reading.as_mut_ptr()) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    let reading = unsafe { reading.assume_init() };
    timespec_to_nanoseconds(reading.tv_sec, reading.tv_nsec)
}

pub fn read_host_monotonic_nanoseconds() -> std::io::Result<u64> {
    #[cfg(unix)]
    {
        read_unix_clock_nanoseconds(libc::CLOCK_MONOTONIC)
    }
    #[cfg(not(unix))]
    {
        read_host_clock_nanoseconds(WINDOWS_CLOCK_MONOTONIC)
    }
}

pub fn read_host_clock_nanoseconds(selector: u32) -> std::io::Result<u64> {
    #[cfg(unix)]
    {
        read_unix_clock_nanoseconds(selector as libc::clockid_t)
    }
    #[cfg(not(unix))]
    {
        // Windows has no POSIX clock IDs; a single process-wide `Instant` anchor
        // keeps monotonic readings strictly ordered across calls.
        static ANCHOR: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
        let elapsed = match selector {
            WINDOWS_CLOCK_REALTIME => std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_err(|_| std::io::Error::other("host clock precedes the Unix epoch"))?,
            WINDOWS_CLOCK_MONOTONIC => ANCHOR.get_or_init(std::time::Instant::now).elapsed(),
            _ => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::Unsupported,
                    "this host observes only realtime and monotonic clocks",
                ));
            }
        };
        u64::try_from(elapsed.as_nanos())
            .map_err(|_| std::io::Error::other("host clock exceeds u64 nanoseconds"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn timespec_conversion_validates_bounds_and_overflow() {
        assert_eq!(timespec_to_nanoseconds(0, 0).unwrap(), 0);
        assert_eq!(
            timespec_to_nanoseconds(12, 345_678_901).unwrap(),
            12_345_678_901
        );
        assert!(timespec_to_nanoseconds(-1, 0).is_err());
        assert!(timespec_to_nanoseconds(1, -1).is_err());
        assert!(timespec_to_nanoseconds(1, 1_000_000_000).is_err());
        assert!(timespec_to_nanoseconds(i64::MAX, 0).is_err());
        assert_eq!(WINDOWS_CLOCK_REALTIME, 0);
        assert_eq!(WINDOWS_CLOCK_MONOTONIC, 1);
    }

    #[test]
    fn host_monotonic_clock_succeeds_and_never_moves_backwards() {
        let first = read_host_monotonic_nanoseconds().unwrap();
        let second = read_host_monotonic_nanoseconds().unwrap();
        assert!(second >= first);
    }
}
