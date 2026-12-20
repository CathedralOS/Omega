# Windowing

## X11 and XWayland

On Linux, `Xlib::open_display(0)` connects to the default X display and returns zero if unavailable. Keep the connection and its `protocols` on the owning thread. Use `create_window` for each top-level, set its title, then map it. Wait with `next_event`, or call `pending` before taking an event when doing other work. Reuse one `Event`; check the window ID and event type before interpreting it. A close request is advisory. Destroy each live window once and close the display last. See the [native example](../../../source-rust/application/tests/fixtures/linux_window/run/x11/main.omg). This backend needs `libX11.so.6` and an X server, not a native Wayland connection.

For [software presentation](platforms/linux/surface.omg), keep the default surface alongside the display. Pass your own native 32-bit pixel words, row width in pixels, height and damaged rectangle to `present`. It supports the default depth-24 visual. Flush once after submitting the batch. The wrapper allocates no framebuffer and does not wait for completion; Xlib can still copy or convert data for transport.
