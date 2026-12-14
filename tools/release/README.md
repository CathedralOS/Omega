# Alpha.4 release-flow branch

This one-shot workflow packages the same pinned Rust compiler and standard library on the four existing distribution hosts. It does not change `main` or claim complete compiler qualification.

Build jobs package and smoke-test relocated installations. Only after all four succeed does the draft job validate the archive identities and create a new tag and draft. The four fresh download jobs verify the draft assets and build and run the fixed exit-42 fixture. The Linux x64 download also acquires the public system package from the same source commit and builds offline against the resulting lock. Only the last job publishes the prerelease. Existing assets are never replaced.

Homebrew and WinGet point at the public assets after that. WinGet requires a catalog PR and its own review and publish cycle.
