# Independent provider export

`interface/` owns the stable `Output` requirement. `build.omg` exports `Writer`
as its supplier while the application entry does not select or call that
boundary trait. The published Psi must contain one `Output` provider export
whose member is the checked `Writer::value` candidate;
an ordinary provider candidate alone does not satisfy this case.

Build on `windows_x86_64` and expect native exit 0. The export must remain
available to an authorized owned-provider loader without becoming this
application's static `Output` slot.
