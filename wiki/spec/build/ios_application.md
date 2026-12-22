# iOS application and shared-library publication

`ios_arm64` (physical iOS devices) and `ios_arm64_simulator` (Apple Silicon iOS Simulator) share the AArch64 AAPCS64 calling convention, 16 KiB page geometry, and Mach-O 64-bit container emitter with `macos_arm64`, while distinguishing their Mach-O load-command platform and application bundle layout.

## Mach-O platform identity

`LC_BUILD_VERSION` encodes the target's Darwin platform discriminator:

| Target profile | `LC_BUILD_VERSION` platform | MinOS / SDK |
| --- | --- | --- |
| `macos_arm64`, `macos_x86_64` | `PLATFORM_MACOS` (`1`) | `13.0.0` |
| `ios_arm64` | `PLATFORM_IOS` (`2`) | `17.0.0` |
| `ios_arm64_simulator` | `PLATFORM_IOSSIMULATOR` (`7`) | `17.0.0` |

Both `BuildProduct::Application` (`MH_EXECUTE`) and `BuildProduct::SharedLibrary` (`MH_DYLIB` with `@rpath/lib<name>.dylib` in `LC_ID_DYLIB` and `LC_DYLD_EXPORTS_TRIE`) carry their target's exact `LC_BUILD_VERSION` platform.

## Bundle layout and metadata

Every `BuildProduct::Application` published for `ios_arm64` or `ios_arm64_simulator` produces a flat `.app` bundle (no `Contents/MacOS/` nesting) and requires a validated `builder.identifier` supplying both `CFBundleIdentifier` and the Mach-O `CodeDirectory` signing identity:

```text
<application-name>.app/
  Info.plist
  <application-name>
```

`Info.plist` sets `CFBundleExecutable`, `CFBundleIdentifier`, `CFBundleName`, `CFBundlePackageType` (`APPL`), `CFBundleShortVersionString` (`1.0`), `CFBundleVersion` (`1`), `LSRequiresIPhoneOS` (`true`), `MinimumOSVersion` (`17.0`), and `CFBundleSupportedPlatforms` (`iPhoneOS` for `ios_arm64`, `iPhoneSimulator` for `ios_arm64_simulator`).

## Signing and deployment boundary

Matching [macOS application publication](macos_application.md), `omega build` emits deterministic, ad-hoc signed Mach-O images and bundles without touching host keychains, provisioning profiles, or connected devices. Credential-backed Apple Development signing (`codesign`), simulator execution (`xcrun simctl`), and physical device installation/launch (`xcrun devicectl`) are separate post-build operations (see `tools/ios_run.sh`).
