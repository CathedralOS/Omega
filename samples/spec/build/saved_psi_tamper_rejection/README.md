# Saved Psi artifact tamper, replay, and observation-profile rejection

Covers saved `.psi` artifact integrity and observation-profile binding
([embedding](../../../wiki/spec/build/embedding.md)):

- The [valid program](valid/main.omg) emits a saved `.psi` artifact and its
  canonical observation profile via `omega psi inspect --artifact ...`, verifies
  the untouched profile against the artifact, and runs with native/Psi agreement
  (unit return / exit `0`).
- The [tampered artifact twin](invalid_tampered_artifact/main.omg) mutates a
  payload byte in the saved `.psi` artifact and verifies that inspection rejects
  the corrupted artifact.
- The [tampered profile twin](invalid_tampered_profile/main.omg) mutates a byte
  in the emitted observation profile and verifies that `omega psi inspect
  --verify-observation-profile` rejects it.
- The [replayed profile twin](invalid_replayed_profile/main.omg) emits an
  observation profile for `build.omg`, compiles a distinct program from
  [replay_target/build.omg](invalid_replayed_profile/replay_target/build.omg),
  and verifies that replaying the original observation profile against the
  second `.psi` artifact is rejected on module commitment mismatch.
