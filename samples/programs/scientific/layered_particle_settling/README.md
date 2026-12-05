# Layered particle settling (NEW030)

A complete bounded console application simulates a particle under declared
buoyancy and drag laws. The implementation and root search live here; it imports
only the existing core and standard console packages, with no worker or numerics
library dependencies. Input selects a workflow and particle density at runtime.

This is a nondimensional scientific sample model, not a calibrated prediction.
Particle volume and gravitational acceleration are both one. Positive depth and
velocity point down. Mass equals particle density. Net downward force is
`density - fluid_density - c*v` for linear drag and
`density - fluid_density - c*v*abs(v)` for quadratic drag. All drag coefficients
are positive; reversing velocity reverses drag. Neutral buoyancy cancels weight
and buoyancy, but moving neutral particles still experience drag.

| Layer | Depth | Fluid density | Drag law/coefficient |
|---|---|---:|---|
| 0 | depth < 0.5 | 2 | linear, 2 |
| 1 | 0.5 <= depth < 2 | 3 | quadratic, 1 |
| 2 | depth >= 2 | 4 | linear, 4 |

Each semi-implicit step samples the initial layer, computes force, updates
`v_next=v+dt*force/mass`, then `depth_next=depth+dt*v_next`. A crossing changes
the next step's law. The sample does not interpolate interface crossing times.
At depth -8 or +8 it clamps depth and ends the trace; its last velocity is the
pre-contact velocity, and it models no restitution or boundary impulse. Step
force residual is `mass*(stored_v_next-v)/dt-force`, checked before clamping.
The maximum simulated duration is four time units. Refinement is an explicitly
different discrete scheme, not an asserted equality to the coarse trajectory.

Input is exactly `M 0D`, followed by LF, CRLF, or EOF: mode 1..6, density 1..8.
The 16-byte input buffer rejects full, malformed, empty and overlong lines.
Only the first line is the request; later lines are outside this one-shot
protocol. EOF never invents a default. Exit 0 means completed, 64 means invalid
input, and 70 means a residual or finite-envelope check failed.

| Mode | Workflow | Initial depth/velocity | Steps/dt |
|---|---|---|---|
| 1 | homogeneous layer 0 | 0 / 0 | 8 / 0.5 |
| 2 | layered settling | 0 / 0 | 8 / 0.5 |
| 3 | layered rise | 3 / 0 | 16 / 0.25 |
| 4 | moving neutral/relaxation variant | 0 / 1 | 8 / 0.5 |
| 5 | refined layered trace | 0 / 0 | 16 / 0.25 |
| 6 | bounded bottom contact | 7.75 / 2 | 8 / 0.5, early stop |

Output starts with model/input rows, then three independent terminal force
balances. Linear terminal speed is drive/c; a private 40-iteration bisection
finds signed quadratic terminal speed in [-8,8]. `REGIME`, `NEUTRAL`, `CROSS`
and `BOUND` rows expose changes. `TRACE` columns are step, initial layer,
ending depth, ending velocity, initial net force, inertial residual. Depth,
speed, force and residual are signed integer microunits truncated toward zero;
step/layer are unscaled signed integers. No formatted floating output package
is needed. Fixed signed width preserves zero and negative values.

The oracle was independently frozen before Omega execution. `data/frozen.json` and
`frozen.sha256` preserve it. Trace output permits one microunit for floating
rounding/truncation boundaries; force residual checks permit absolute 1e-8. Bisection's
speed bracket after 40 halvings is at most 8/2^40, supporting the frozen analytic
terminal speed tolerance of 1e-8. The raw speed bound relies on the bisection interval
and runtime force checks. A printed zero alone cannot establish the force tolerance: the
application checks the unquantized residual at runtime. Event rows, layer choices,
counts, exits and invalid messages must match exactly.

`particle_sim` only evolves one constant-acceleration particle for five Euler
steps. `bouncing_particles` and `bouncing_ball_2d` cover grid/wall reflection and
rendering. None provides buoyancy, density validation, changing fluid drag,
terminal root search, force residuals or layered bidirectional crossings.

From the repository root, run the settling case on Linux x86-64. Give each
Psi run a fresh output directory.

```sh
sample=samples/programs/scientific/layered_particle_settling
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
omega --target linux_x86_64 --build-dir build/settling-native "$sample/build.omg"
build/settling-native/omega-program < "$sample/data/settle.stdin"
omega run --target linux_x86_64 --outputs build/settling-psi "$sample/build.omg" < "$sample/data/settle.stdin"
```

The nine frozen trajectories cover all six modes. Two more inputs repeat the
settling case with EOF and CRLF, and nine malformed requests exercise the input
refusals. On Linux x86-64, native and Psi matched the frozen rows, messages
and exits in all 20 cases. The separate `controls/missing_layer_bound` project indexes three
layers with an unconstrained runtime index. The checker must reject that access.
