# Package Manager

The hosted `omega packages` commands enter through `os_handle_packages` in
[cli_live.omg](../../application/cli_live.omg). Project audit reads `build.omg`
and checks `omega.lock` when present. Install and update pass the locator and
requested action to `cli_packages_dispatch` in [cli_spec.omg](../../application/cli_spec.omg).

| Operation | Source |
| --- | --- |
| Compute package identities and validate dependency graphs | [package_key.omg](package_key.omg), [graph.omg](graph.omg) |
| Read lockfiles, capture local snapshots and check for drift | [lockfile.omg](lockfile.omg), [local_snapshot.omg](local_snapshot.omg) |
| Check locators and snapshot entries, prepare Git arguments and validate tree listings | [security.omg](security.omg), [fetch_git.omg](fetch_git.omg) |
| Review restricted build actions and resume or discard transactions | [review.omg](review.omg), [txn_journal.omg](txn_journal.omg) |
| Locate and edit dependency declarations in `build.omg` | [editable_build.omg](editable_build.omg) |
