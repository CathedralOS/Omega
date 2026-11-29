# membership_domain_field

Constructing `Message` requires its borrowed `text` field to hold at least one byte. The `NonEmpty` domain uses the core `non_empty` predicate to check that requirement. The literal `"omega"` satisfies it, and the entry returns without printing. Replacing the literal with `""` makes construction fail the requirement.
