# pr812_carrier_scoped_domains

Positive and fail-closed negative twins for distinct carrier-qualified domains sharing the same leaf name in one source unit (such as `RunScratch::RunMemory` and `SourceRunScratch::RunMemory` in `source/application/commands/run/run.omg`): `unique_carrier_domain` accepts same-leaf domains when every colliding declaration in the unit attaches to a different resolved `Data` carrier, while duplicate same-carrier domains and standalone domain collisions remain fail-closed.
