# Retaining a domain through a mutable borrow

`@mutable main.value as =Small` keeps the same qualified scalar on the borrowed field.
The probe reads the field through the view, then through the owner after
the view's last use. Its entry returns normally.

Run `mbx xtask sample-gate --filter probes/domain_recast_alias` to compare native and Psi execution.
