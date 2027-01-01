# Audio

Play a short, complete PCM WAV with the default output device:

```omega
use {system}/audio/playback.omg as audio;
use {system}/audio/audio.omg as output;

machine play_clip(image: @[u8]) -> i32
    blocks? terminates? reaches |output|::AudioOutput {
    blocks? |audio|::AudioPlayback::play(image)
}
```

Admit `AudioOutput` for the bundled system dependency. Keep the bytes borrowed
until the call returns. Zero means completed; a negative result means invalid
input or playback failure. No mixer, event loop or background worker is
installed. Use the [sine sample](../../../../samples/programs/audio/sine_tone)
for a complete build and caller.

[The validator](playback.omg) checks a 44-byte header, a single
16-byte PCM format chunk, and one nonempty, even-sized data chunk containing
whole frames. Samples may be unsigned 8-bit or signed little-endian 16-bit,
mono or stereo. The WAV player doesn't support additional chunks or compression.

The player validates the entire image before opening a device.
[Windows](platforms/windows/wave_provider.omg) and [Linux](platforms/linux/alsa_provider.omg)
submit whole frames in blocks, retry short transfers and drain before closing.
Linux uses the default ALSA PCM through `libasound.so.2`.
On macOS, [whole-file playback](platforms/darwin/sound_provider.omg)
copies the image into Core Foundation data and waits for NSSound to finish.
This keeps asynchronous Audio Queue callbacks out of serial Psi execution.

## PCM streams

[PCM](pcm.omg) opens the default device. Only ALSA supports `Device::Null`;
other providers reject it without accessing hardware.
Specify mono or stereo, sample rate in Hz and a positive latency hint in microseconds (used by ALSA).
Use `open_output`, `write`, `drain` and `close_output` for playback.
Capture uses `open_input`, `read`, `close_input` and separate `AudioInput`
permission. Pass interleaved signed 16-bit samples. Transfers block and
return a frame count or negative error; retry the remaining whole frames
after a short transfer. No worker retains the buffer. See the
[stream example](../../../../source-rust/application/tests/fixtures/audio/run/stream/main.omg).

Windows submits whole frames to WinMM in blocks of up to 4096 bytes. The
output header borrows the block so the native program and the Psi host can
each supply a pointer in their own address space. Each write waits for the
completion event and releases the header before returning the frame count.
The WAV player advances by that count until it has played the entire image.

macOS uses Audio Queue Services with a queue-owned buffer per transfer.
The callback signals completion without retaining any caller memory.
Use drain before closing to play out pending sound. Capture requires
permission from the host OS as well as the application's declared reach.
These blocking transfers make no gapless or low-latency scheduling guarantee.
