# Embedded CAN speed controller

Run `xtask sample-gate --filter samples/programs/systems/embedded_can_ecu --no-cache`
with the release xtask. The same 14 ticks run under Psi and natively. Both
must match every line of `expected_stdout.txt`.

The bench simulates one CAN receive mailbox for standard ID 0x181, DLC 4.
The controller works on a single little-endian payload word and fixed local
records. The CAN peripheral handles arbitration, framing and CRC outside
this model. The simulation uses logical deadlines and makes no host timing
guarantees.

| Payload bits | Meaning |
| --- | --- |
| 0–11 | Wheel speed in cm/s |
| 12–23 | Radar speed in cm/s |
| 24–27 | Tick counter modulo 16 |
| 28 | Sensor fault |
| 29–31 | Zero on transmit |

Each tick applies the previous drive impulse to the plant. A scalar Kalman
filter predicts speed with the same impulse and a nominal loss of 4 cm/s.
It adds 100 to the variance, then incorporates wheel and radar observations
in sequence with independent noise variances of 400 and 900. All variances
use hundredths of (cm/s)². Integer division truncates toward zero. The
controller requests the remaining gap to 120 cm/s, limited to 0–20 cm/s
per tick.

The trace prints the expected counter, actual speed, estimated speed,
variance, next drive impulse and watchdog mode. At counter 001 an extra
load slows the plant while the mailbox is stale. The first miss holds the
previous command. The second cuts drive. A sensor fault at 004 interrupts
recovery, so drive stays off until 006. The isolated miss at 008 exercises
the shorter path from hold back to drive.
