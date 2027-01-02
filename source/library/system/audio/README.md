# Audio

For whole-file playback, see the [WAV package](../../../../packages/wav).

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

For interleaved bytes, use `open_encoded_output` with `Encoding::Unsigned8`
or `Encoding::Signed16LE`. Pass whole frames to `write_bytes`. Its return value
counts frames. The typed `write` requires a signed 16-bit stream.

Windows submits whole frames to WinMM in blocks of up to 4096 bytes. The
output header borrows the block so the native program and the Psi host can
each supply a pointer in their own address space. Each write waits for the
completion event and releases the header before returning the frame count.

macOS uses Audio Queue Services with a queue-owned buffer per transfer.
The callback signals completion without retaining any caller memory.
Use drain before closing to play out pending sound. Capture requires
permission from the host OS as well as the application's declared reach.
These blocking transfers make no gapless or low-latency scheduling guarantee.
