# Audio

Play a short, complete PCM WAV with the default output device:

```omega
use {audio}/audio.omg;
use {system}/audio/audio.omg as output;

machine play_clip(image: @[u8]) -> i32
    blocks? terminates? reaches |output|::AudioOutput {
    blocks? |audio|::AudioPlayback::play(image)
}
```

Admit `AudioOutput` for the bundled audio dependency. Keep the bytes borrowed
until the call returns. Zero means completed; a negative result means invalid
input or playback failure. No mixer, event loop or background worker is
installed. Use the [sine sample](../../../samples/programs/audio/sine_tone)
for a complete build and caller.

[The validator](../system/audio/audio.omg) checks a 44-byte header, a single
16-byte PCM format chunk, and one nonempty, even-sized data chunk containing
whole frames. Samples may be unsigned 8-bit or signed little-endian 16-bit,
mono or stereo. The WAV player doesn't support additional chunks or compression.

Windows uses synchronous PlaySoundW. On macOS call on the main thread;
NSSound uses a copy of the image. Linux uses the default ALSA PCM through
`libasound.so.2`. The ALSA provider handles partial writes before draining.

## PCM streams on Linux

[PCM](pcm.omg) opens the default ALSA device or its null sink/source.
Specify mono or stereo, sample rate in Hz and requested latency in microseconds.
Use `open_output`, `write`, `drain` and `close_output` for playback.
Capture uses `open_input`, `read`, `close_input` and separate `AudioInput`
permission. Pass interleaved signed 16-bit samples. Transfers block and
return a frame count or negative error; retry the remaining whole frames
after a short transfer. No worker retains the buffer. See the
[null-device test](../../source-rust/application/tests/fixtures/audio/run/stream/main.omg).
