# Image viewer

This windowed application loads the supplied 64×64, uncompressed 24-bit BMP files
from disk and decodes them into a framebuffer. Right and Left move through
`img0.bmp`, `img1.bmp`, and `img2.bmp`; Escape or closing the window exits.
Keys act only while the window has focus. Each navigation reloads the file.
The decoder expects the supplied format and a 12,342-byte file; it is not a
general BMP parser.

With the current `omega` executable, from the repository root:

```sh
omega build --target windows_x86_64 samples/programs/gui/image_viewer/build.omg
omega build --target macos_arm64 samples/programs/gui/image_viewer/build.omg
```

Launch the published executable from this directory so it can find the supplied
images (for macOS, run the inner executable under
`image_viewer.app/Contents/MacOS/image_viewer`).

Paths use the process working directory, with the existing parent-directory
fallback. Publication does not copy images into the bundle or change the
working directory; Finder/resource-relative launch is outside the current
contract. Per-target GUI, input, and clock providers cover `windows_x86_64`,
`macos_arm64`, and `macos_x86_64`.

The application owns its `Window` and destroys it on every exit. File reads
use the portable `Filesystem` service, accumulate short transfers until EOF,
and close the handle before decoding. Missing, truncated, and oversized files
fail with exit 1. Interactive rendering, navigation, and normal close require
a desktop session that permits observation and input.

## Native gate (macOS ARM64, 2026-10-13)

The gate therefore scores the build, not a run. Launched from this
directory, the built executable prints `loaded BMP: 64x64 (12342 bytes)`
once `img0.bmp` has been read to EOF and decoded, and stays alive in its
window until Escape or close.

The file service's `read` reaches libSystem's `_read` through the provider's
`@mutable buffer[0]` on its `@mutable [u8]` parameter: an inline byte element with no
declaration of its own.
