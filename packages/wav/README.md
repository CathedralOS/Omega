# WAV playback

Declare a path dependency on `packages/wav` with the `AudioOutput` service as in the [sine sample](../../samples/programs/audio/sine_tone/configure.omg).

Play a short, complete PCM WAV with the default output device:

```omega
use {wav}/playback.omg as audio;
use {system}/audio/audio.omg as output;

machine play_clip(image: @[u8]) -> i32
    blocks? terminates? reaches |output|::AudioOutput {
    blocks? |audio|::AudioPlayback::play(image)
}
```

Keep the bytes borrowed
until the call returns. Zero means completed; a negative result means invalid
input or playback failure. No mixer, event loop or background worker is
installed. Use the [sine sample](../../samples/programs/audio/sine_tone)
for a complete build and caller.

[The validator](playback.omg) checks a 44-byte header, a single
16-byte PCM format chunk, and one nonempty, even-sized data chunk containing
whole frames. Samples may be unsigned 8-bit or signed little-endian 16-bit,
mono or stereo. The WAV player doesn't support additional chunks or compression.

The player validates the entire image before opening a device.
[Windows and Linux](stream.omg)
submit whole frames in blocks, retry short transfers and drain before closing.
Linux uses the default ALSA PCM through `libasound.so.2`.
On macOS, [whole-file playback](darwin.omg)
copies the image into Core Foundation data and waits for NSSound to finish.
This keeps asynchronous Audio Queue callbacks out of serial Psi execution.
