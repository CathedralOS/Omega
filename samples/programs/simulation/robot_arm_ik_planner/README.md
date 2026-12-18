# Six-axis arm planner

Six revolute joints alternate local yaw and elevation. Each rotation advances
the arm along its new forward axis. Lengths are in metres and angles in radians.
The planner follows a uniform Catmull–Rom segment between the middle two of
four Cartesian waypoints. The outer waypoints determine the end tangents.

At each sample, warm-start from the preceding joint angles. The position
Jacobian has one column per joint, the cross product of its world axis with
the displacement from its pivot to the tool. Solve the damped three-dimensional
normal system and project back through the transposed Jacobian. Clamp each
angle after every update. Tool orientation is unconstrained.

The collision test compares a spherical obstacle with each link segment
expanded by the arm radius. This checks discrete poses only. It cannot
certify clearance between samples or detect self-collision.

Run the sample with the release tools from the repository root.

```sh
xtask sample-gate --filter samples/programs/simulation/robot_arm_ik_planner --no-cache
```

The fixture samples phases 0 through 1 in eighths, taking six updates per
pose. It checks a one-micrometre residual bound, the spline midpoint and
the final six angles. An independent solve by Gaussian elimination gives
the reference angles in radians. A 5 cm sphere at (1.28, 0, 0.35) intersects
the 2 cm arm envelope only at indices 4 and 5. Raising its center to 0.8 m
clears every pose. A separate zero-error update exercises all six stops.
