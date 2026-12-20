# scale_melody

Synthesizes a two-second C-major scale — eight square-wave notes of 2000
samples each (C4 D4 E4 F4 G4 A4 B4 C5) — as unsigned 8-bit mono PCM at
8000 Hz, and writes it to `scale_melody.wav` — one fixed `[u8; 16044]` buffer
holding the canonical 44-byte RIFF header plus 16000 samples, written once
through the portable `WavOutput` binding in `../wav_output`, path relative to
the current directory. `WavOutput` is satisfied per target over the raw
filesystem family: `PosixFilesystemHost` on linux/macOS,
`WindowsFilesystemHost` (CreateFileW) on windows_x86_64.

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

Expected exit: `0` after printing `played scale_melody.wav`; `1` on a write
error, `2` on a playback failure (the WAV is still written). Verify with `python ../verify_wav.py scale_melody.wav --expect scale_melody --blocks=2000`
— expect `channels=1 sampwidth=1 rate=8000 frames=16000` and eight
estimates near 8000/31, 8000/27, 8000/24, 8000/23, 8000/20, 8000/18,
8000/16, 8000/15 Hz. Any media player opens the WAV directly.
