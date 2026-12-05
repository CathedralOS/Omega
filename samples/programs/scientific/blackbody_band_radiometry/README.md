# Blackbody band radiometry

An explicit `main` Console entry reads one record of seven decimal fields:

```
emitter_K ambient_K grey_emissivity area_m2 view_factor minimum_um maximum_um
300 280 0.85 2 0.7 8 14
```

From the repository root, run all frozen requests on Linux x86-64 with the
bundled library and a new output directory.

```sh
sample=samples/programs/scientific/blackbody_band_radiometry
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
omega --target linux_x86_64 --build-dir build/radiometry-native "$sample/build.omg"
build/radiometry-native/omega-program < "$sample/data/room.stdin"
omega run --target linux_x86_64 --psi-work-budget 1000000000 --inputs "$sample/data" --outputs build/radiometry-psi "$sample/build.omg"
```

The native command shown runs the 300 K room-temperature example. The Psi
command runs all 65 inputs and records each guest exit status in `results.tsv`.
All 36 numerical cases matched the frozen reference within the tolerances
below, and all 29 invalid inputs exited 64. Native and Psi agreed byte for
byte on stdout and stderr for every case on Linux x86-64.

Input ends at LF or EOF and is bounded to 256 reads including the
terminator. Space, tab and carriage return separate fields. A decimal point and optional leading minus are accepted; exponents,
NaN, infinity, extra fields, incomplete tokens and overlong records are refused.
Numerical inputs are IEEE binary64 quantities, so extremely close temperatures and wavelengths refer to their parsed binary64 values rather than an exact decimal difference. Decimal conversion uses exact digit doubling and guard/sticky/parity rounding to match ordinary correctly rounded binary64 conversion; band bounds must remain distinct after parsing. There are no defaults.

Emitter temperature is 100–3000 K. Ambient temperature is either exactly zero
(no incident ambient radiation) or 100–3000 K. Emissivity and view factor lie in
[0,1], area in [0,10000] m², and wavelengths in [0.1,10000] µm with strictly
increasing bounds. Zero emissivity, area or view factor gives zero power.
Invalid syntax, nonfinite values and out-of-domain inputs print
`ERROR invalid input` and exit 64.

The CSV row reports emitted and ambient band powers in watts, signed net watts
(emitter minus ambient, integrated directly to preserve near-equilibrium accuracy), and the fraction of the emitter's total blackbody
emission within the band. Both powers include grey emissivity, area and view
factor. The fraction depends only on emitter temperature and band. This models
an isothermal grey diffuse surface exchanging radiation with an isothermal
blackbody environment through the supplied view factor; it does not solve
multiple reflections or wavelength-dependent emissivity.

The model integrates Planck spectral exitance with exact SI definitions of h,
c and k. A dimensionless substitution and composite four-point Gauss rule
resolve the band. The checked source contract bounds the quadrature at 320
panels. The private exponential is a range-reduced Taylor evaluator. The Wien
tail above dimensionless 80 is below the documented absolute floor throughout
the input envelope. Nine significant digits are printed in scientific notation.

The independent reference converts input tokens to binary64, then integrates
their exact binary denotations at high precision. `FROZEN_SHA256.txt` pins the
reference, fixtures and frozen expectations before application execution.
Validators use these files without regeneration. Each numerical column must
agree within `max(1e-12, 1e-6 * abs(reference))`: the absolute floor is 1e-12
W for powers, and 1e-12 for the fraction. Thus underflowed Wien tails are
qualified by an absolute bound rather than an unjustified relative claim.
Resolved near-zero net values retain this same rule; equal temperatures must
give exactly zero.

The fixtures cover 300 K / 8–14 µm, hot narrow and visible bands, wide-band
Stefan–Boltzmann limits, equal temperatures, band additivity, temperature swap,
zero coupling, endpoint bounds, EOF and CRLF. Runtime refusal cases cover every
input bound, malformed/nonfinite tokens and capacity. The separate [invalid control](controls/intended_invalid/README.md) passes
321 panels to a machine whose contract permits at most 320.

Package review and acceptance use normal tool decisions and do not grant unrequested
host authority.

The input scanner passes its seven values through a shared slice stored in a
record. This also exercises the general compiler rule that indexing and named
calls use the same declared record-field extent. General regression fixtures
check owned, borrowed, nested and generic records, actual floating reads, and
refusal of missing bounds, sibling bounds and stale saved descriptors.
