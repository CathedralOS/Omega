# sine_tone

Synthesizes one second of a ~440 Hz sine wave as unsigned 8-bit mono PCM at
8000 Hz, and writes it to `sine_tone.wav` — one fixed `[u8; 8044]` buffer
holding the canonical 44-byte RIFF header plus 8000 samples, written once
through the portable `WavOutput` binding in `../wav_output`, path relative to
the current directory. `WavOutput` is satisfied per target over the raw
filesystem family: `PosixFilesystemHost` on linux/macOS,
`WindowsFilesystemHost` (CreateFileW) on windows_x86_64.

The oscillator is a 16.16 fixed-point phase accumulator (increment 115343)
stepping through a 32-entry one-cycle table centered on 128 with amplitude
100. The table is a value-position `match` on the wrapped index rather than a
dynamic array subscript, so the read needs no bounds proof.

After writing the file, the program passes its complete WAV buffer to the
bundled [audio package](../../../../source/library/audio/README.md) for blocking
playback on Windows, Linux (ALSA), or macOS.

Run from this directory on Windows, Linux, or macOS:

```sh
omega packages update --project .   # then complete the review it requests
omega build --build-dir build build.omg
```

Launch the published executable from this directory to write the WAV and hear it
on the host speaker. To cross-compile, use
`omega build --target linux_x86_64 --build-dir build build.omg` and launch the ELF on Linux.

Expected exit: `0` after printing `played sine_tone.wav`; `1` on a write
error, `2` on a playback failure (the WAV is still written). Verify with `python ../verify_wav.py sine_tone.wav --expect sine_tone` — expect
`channels=1 sampwidth=1 rate=8000 frames=8000` and an estimate near 440 Hz.
Any media player opens the WAV directly.
