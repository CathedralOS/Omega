#!/usr/bin/env bash
# Post-build helper to launch an Omega-built iOS `.app` bundle on the iOS
# Simulator (`ios_arm64_simulator`) or a connected physical iPhone (`ios_arm64`).
#
# `omega build` intentionally stops at deterministic, ad-hoc signed `.app`
# publication (see `wiki/spec/build/ios_application.md`). Credential-backed
# signing, provisioning, and device deployment happen here as separate steps.
#
# Usage:
#   tools/ios_run.sh simulator <path/to/App.app> [--device <sim-udid-or-name>]
#   tools/ios_run.sh device    <path/to/App.app> --device <udid> \
#                              --sign "<Apple Development identity>" \
#                              --profile <path/to/embedded.mobileprovision>

set -euo pipefail

usage() {
    cat <<'EOF' >&2
Usage:
  tools/ios_run.sh simulator       <App.app> [--device <udid-or-name>]
  tools/ios_run.sh simulator-spawn <App.app> [--device <udid-or-name>]
  tools/ios_run.sh device          <App.app> --device <udid> --sign <identity> --profile <mobileprovision>
EOF
    exit 2
}

if [[ $# -lt 2 ]]; then
    usage
fi

mode="$1"
app_path="$2"
shift 2

if [[ ! -d "$app_path" || ! -f "$app_path/Info.plist" ]]; then
    echo "error: expected an iOS .app bundle containing Info.plist at: $app_path" >&2
    exit 1
fi

bundle_id="$(/usr/libexec/PlistBuddy -c 'Print :CFBundleIdentifier' "$app_path/Info.plist")"
if [[ -z "$bundle_id" ]]; then
    echo "error: could not read CFBundleIdentifier from $app_path/Info.plist" >&2
    exit 1
fi

device=""
sign_identity=""
provisioning_profile=""

while [[ $# -gt 0 ]]; do
    case "$1" in
        --device)
            device="${2:-}"
            shift 2
            ;;
        --sign)
            sign_identity="${2:-}"
            shift 2
            ;;
        --profile)
            provisioning_profile="${2:-}"
            shift 2
            ;;
        *)
            echo "error: unknown option: $1" >&2
            usage
            ;;
    esac
done

case "$mode" in
    simulator | simulator-spawn)
        if [[ -z "$device" ]]; then
            device="$(xcrun simctl list devices booted -j | python3 -c '
import json, sys
data = json.load(sys.stdin)
for runtime, devs in data.get("devices", {}).items():
    for d in devs:
        if d.get("state") == "Booted" and "iPhone" in d.get("name", ""):
            print(d["udid"])
            sys.exit(0)
' || true)"
        fi
        if [[ -z "$device" ]]; then
            device="$(xcrun simctl list devices available -j | python3 -c '
import json, sys
data = json.load(sys.stdin)
for runtime, devs in sorted(data.get("devices", {}).items(), reverse=True):
    if "iOS" not in runtime:
        continue
    for d in devs:
        if d.get("isAvailable") and "iPhone" in d.get("name", ""):
            print(d["udid"])
            sys.exit(0)
')"
        fi
        if ! xcrun simctl list devices booted -j | grep -q "$device"; then
            echo "Booting simulator $device..."
            xcrun simctl boot "$device" >/dev/null 2>&1 || true
            xcrun simctl bootstatus "$device" -b
        fi
        if [[ "$mode" == "simulator-spawn" ]]; then
            exec_name="$(/usr/libexec/PlistBuddy -c 'Print :CFBundleExecutable' "$app_path/Info.plist")"
            echo "Spawning $app_path/$exec_name on simulator $device..."
            xcrun simctl spawn "$device" "$app_path/$exec_name"
        else
            echo "Installing $app_path ($bundle_id) on simulator $device..."
            xcrun simctl install "$device" "$app_path"
            echo "Launching $bundle_id..."
            xcrun simctl launch --console "$device" "$bundle_id"
        fi
        ;;
    device)
        if [[ -z "$device" || -z "$sign_identity" || -z "$provisioning_profile" ]]; then
            echo "error: device mode requires --device, --sign, and --profile" >&2
            usage
        fi
        if [[ ! -f "$provisioning_profile" ]]; then
            echo "error: provisioning profile not found: $provisioning_profile" >&2
            exit 1
        fi
        work_dir="$(mktemp -d "${TMPDIR:-/tmp}/omega-ios-signed.XXXXXX")"
        trap 'rm -rf "$work_dir"' EXIT
        signed_app="$work_dir/$(basename "$app_path")"
        cp -R "$app_path" "$signed_app"
        cp "$provisioning_profile" "$signed_app/embedded.mobileprovision"
        entitlements="$work_dir/entitlements.plist"
        security cms -D -i "$provisioning_profile" > "$work_dir/profile.plist"
        /usr/libexec/PlistBuddy -x -c 'Print :Entitlements' "$work_dir/profile.plist" > "$entitlements"
        echo "Signing $signed_app with $sign_identity..."
        codesign --force --sign "$sign_identity" --entitlements "$entitlements" --timestamp=none "$signed_app"
        echo "Installing $signed_app on device $device..."
        xcrun devicectl device install app --device "$device" "$signed_app"
        echo "Launching $bundle_id on device $device..."
        xcrun devicectl device process launch --console --device "$device" "$bundle_id"
        ;;
    *)
        echo "error: unknown mode '$mode' (expected 'simulator' or 'device')" >&2
        usage
        ;;
esac
