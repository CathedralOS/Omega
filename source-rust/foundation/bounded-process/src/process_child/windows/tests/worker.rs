// Self-re-exec test worker (`job_limit_worker`) driving process fanout, memory
// commit, CPU spin, exit-code, and fault workloads inside Windows Job Objects.

use std::hint::black_box;
use std::time::{Duration, Instant};

use super::support::{WORKER_MODE, WORKER_VALUE, worker_command};

fn parse_worker_values(value: &str, expected: usize) -> Vec<usize> {
    let values = value
        .split(',')
        .map(|field| field.parse::<usize>().expect("parse worker value"))
        .collect::<Vec<_>>();
    assert_eq!(values.len(), expected, "unexpected worker value shape");
    values
}

fn touch_memory(bytes: usize, hold_millis: usize) {
    let mut memory = Vec::new();
    memory
        .try_reserve_exact(bytes)
        .expect("worker memory reservation should remain below its expected limit");
    memory.resize(bytes, 0x5a_u8);
    black_box(&memory);
    std::thread::sleep(Duration::from_millis(
        u64::try_from(hold_millis).expect("hold duration fits u64"),
    ));
}

fn wait_for_all(children: &mut [std::process::Child]) -> bool {
    let mut every_child_succeeded = true;
    for child in children {
        every_child_succeeded &= child.wait().is_ok_and(|status| status.success());
    }
    every_child_succeeded
}

#[test]
fn job_limit_worker() {
    // No-op when invoked directly by the test runner without a worker mode.
    let Ok(mode) = std::env::var(WORKER_MODE) else {
        return;
    };
    let value = std::env::var(WORKER_VALUE).expect("limited worker value");
    match mode.as_str() {
        "hold" => {
            let millis = value.parse::<u64>().expect("parse hold duration");
            std::thread::sleep(Duration::from_millis(millis));
        }
        "fanout" => {
            let values = parse_worker_values(&value, 2);
            let expected_success = values[1] != 0;
            let mut children = Vec::new();
            let mut every_spawn_succeeded = true;
            for _ in 0..values[0] {
                match worker_command("hold", "750").spawn() {
                    Ok(child) => children.push(child),
                    Err(_) => every_spawn_succeeded = false,
                }
            }
            let every_child_succeeded = wait_for_all(&mut children);
            assert_eq!(
                every_spawn_succeeded && every_child_succeeded,
                expected_success,
                "active-process worker observed an unexpected fanout result"
            );
        }
        "touch" => {
            let values = parse_worker_values(&value, 2);
            touch_memory(values[0], values[1]);
        }
        "aggregate-memory" => {
            let values = parse_worker_values(&value, 3);
            let expected_success = values[2] != 0;
            let mut children = (0..values[0])
                .filter_map(|_| {
                    worker_command("touch", &format!("{},750", values[1]))
                        .spawn()
                        .ok()
                })
                .collect::<Vec<_>>();
            let every_child_spawned = children.len() == values[0];
            let child_statuses_succeeded = wait_for_all(&mut children);
            let every_child_succeeded = every_child_spawned && child_statuses_succeeded;
            assert_eq!(
                every_child_succeeded, expected_success,
                "aggregate-memory worker observed an unexpected child result"
            );
        }
        "spin" => {
            let deadline = Instant::now()
                + Duration::from_millis(value.parse::<u64>().expect("parse spin duration"));
            let mut value = 0_u64;
            while Instant::now() < deadline {
                value = black_box(value.wrapping_mul(6364136223846793005).wrapping_add(1));
            }
            black_box(value);
        }
        "spin-until-terminated" => {
            let mut value = 0_u64;
            loop {
                value = black_box(value.wrapping_mul(6364136223846793005).wrapping_add(1));
            }
        }
        "exit-u32" => {
            let code = u32::from_str_radix(value.trim_start_matches("0x"), 16)
                .expect("parse hex u32 exit code");
            std::process::exit(code as i32);
        }
        "caught-panic-then-exit-u32" => {
            let code = u32::from_str_radix(value.trim_start_matches("0x"), 16)
                .expect("parse hex u32 exit code");
            let caught = std::panic::catch_unwind(|| panic!("handled first-chance exception"));
            assert!(caught.is_err());
            std::process::exit(code as i32);
        }
        "raise-access-violation" => {
            #[link(name = "kernel32")]
            unsafe extern "system" {
                fn RaiseException(code: u32, flags: u32, count: u32, args: *const usize);
            }
            unsafe { RaiseException(0xC000_0005, 1, 0, std::ptr::null()) };
        }
        "null-deref" => {
            // SAFETY: deliberate unhandled hardware access violation in the isolated test worker.
            unsafe {
                let null = black_box(std::ptr::null_mut::<u8>());
                std::ptr::write_volatile(null, 1);
            }
        }
        "abort" => {
            std::process::abort();
        }
        _ => panic!("unknown Windows Job test worker mode `{mode}`"),
    }
}
