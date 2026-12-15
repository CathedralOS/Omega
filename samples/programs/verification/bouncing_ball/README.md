# A bouncing ball with a mechanical energy bound

Drop a ball from five meters. At 1.08 s it rebounds at 6.967 m/s.
After 28 positive rebounds it settles at 6.05 s. The run continues
through 6.50 s to check that it stays at rest.

```sh
sample=samples/programs/verification/bouncing_ball
timeout 30 omega --check --verify "$sample/physics.omg" </dev/null
timeout 60 omega run --target linux_x86_64 "$sample/build.omg" </dev/null
timeout 60 omega build "$sample/build.omg" </dev/null
# On Windows
timeout 15 "$sample/build/omega-program.exe" </dev/null
```

[main.omg](main.omg) prints every half second and every positive rebound.
Velocity is positive upward. Only the displayed height rounds down to
whole millimeters. The final column is twice the energy per unit mass
in (mm/s)². Divide by 2,000,000 for joules per kilogram.

## What the compiler checks

[physics.omg](physics.omg) stores speed and a total energy value
`energy = speed² + 2 × gravity × height`. Each step promises
`result.energy <= energy`, `result.speed <= 10000` and
`result.speed * result.speed <= result.energy`. The last inequality
keeps derived height nonnegative. Gravity can increase speed while
the ball falls without increasing mechanical energy.

Explicit guards reject inconsistent inputs and energy gains. The driver
exits with status 1 on an invalid result. The contracts bound every
returned state. They do not prove every possible input succeeds.
To try a negative test, change `energy: outgoing` to `energy: budget + 1`
in a copy of the impact machine. Verification refuses that exit.

## One tick

1. Apply linear drag for 10 ms using the [exponential grid](../exponential_grid/README.md)
   at index 1. Divide the speed times a billion by the grid value, rounding
   toward zero. Replace only the kinetic part of the energy.
2. Apply gravity of 10 m/s² for 10 ms. Subtract 100 mm/s from signed
   velocity and hold the remaining energy constant during free flight.
3. If free flight reaches the floor, walk the speed back to the largest
   integer whose square fits the energy. Multiply by 4/5 and truncate for
   the rebound. At the floor the entire remaining energy is kinetic.

The model applies drag and gravity in sequence and ends a tick at contact.
It discards unused time after impact. Small rebounds can occupy a whole
tick even when their flight takes less than 10 ms. The energy bound applies
to this discrete model. It gives no bound on continuous impact timing.

[build.omg](build.omg) checks an apex, exact contact, a crossing just
before the tick ends, and rest. To reproduce the [reference output](expected_stdout.txt)
independently, track scaled height H = 20000 × height in mm. With signed
damped velocity V, update H by 200V − 10000 and velocity by −100.
If the new H is nonpositive, use the old H to compute impact speed
floor(√(H + V²)), apply restitution, and reset H to zero.
