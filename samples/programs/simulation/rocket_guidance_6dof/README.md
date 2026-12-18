# Two-stage sounding rocket

Run `xtask sample-gate --filter samples/programs/simulation/rocket_guidance_6dof --no-cache`
with the release tools. The application reads no input. It simulates 80 seconds
in 320 quarter-second steps, including descent past the apex.

- `main.omg` starts upright with 0.03 rad/s axial spin. A sampled PID tracks
  two small transverse tilt targets using twice the corresponding quaternion
  components and measured body rates. The command is limited to 0.04 per
  lateral direction cosine. Control stops at upper-stage burnout.
- `physics.omg` uses SI units and a body-to-east/north/up quaternion. The
  booster burns 192 kg in 12 s and drops 300 kg. The upper stage burns
  60 kg in 10 s, leaving 448 kg coasting. Gravity is constant, the air is
  still, density follows a power law and axial spin decays linearly with
  rate. There is no separation impulse or aerodynamic lift.
- `integrator.omg` advances translation, quaternion and body rates together
  with classical RK4. Mass varies within the step. Stage boundaries coincide
  with step boundaries and attitude is normalized after each full step.
- `telemetry.omg` reads the current and previous frames through an eight-slot
  ring view. It saves the first altitude peak before a decrease and the
  highest dynamic pressure sampled. Event times are milliseconds. Values
  truncate to whole metres or pascals.

Starting at zero, each tick multiplies the signed wrapping 32-bit checksum
by 31 and adds altitude in decimetres, pressure in pascals, east and north
in centimetres and the axial quaternion component scaled by one million.
Each contribution truncates toward zero. The reference trajectory peaks
at about 8917.31 m, with maximum dynamic pressure about 42094.65 Pa.
