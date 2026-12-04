# Build `ProgramLaunch` grant (`--allow ProgramLaunch`)

The [valid Build](valid/build.omg) calls `launch_program` inside an untaken
branch and passes under `omega --allow ProgramLaunch`, performing no launch
table lookup.

The [invalid twin](invalid/build.omg) keeps the same Build without `--allow
ProgramLaunch` and is rejected before Build entry because it uses
`ProgramLaunch` without permission.
