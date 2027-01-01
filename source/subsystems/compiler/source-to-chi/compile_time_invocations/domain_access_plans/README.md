# Domain access plans

[Plan evaluation](domain_access_plans.omg) uses the public records and queries in
[demand/demanded.omg](demand/demanded.omg) alongside [reflection.omg](reflection.omg)
and [returned_plan.omg](returned_plan.omg). Start at `demanded_policy_domains` to trace
how the compiler selects live domain handles for evaluation.

## Rooms

- **`demand/`** — demand selection and policy reachability:
  1. [Live candidates](demand/live_candidates.omg) admits unevaluated roots in input order,
     excluding build prelude and deferred refusals. A separate sorted index supports
     symbol lookup without reordering the result.
  2. [Boundary bindings](demand/boundary_bindings.omg) follows declaration metadata and
     scans projected inputs. [Signature contracts](demand/signature_contracts.omg) identifies
     synthesized membership requirements and checks which parameters are needed.
  3. [Policy reachability](demand/policy_reachability.omg) validates specializations and
     follows dependencies, skipping edges that only describe a callable.
     [Policy roots](demand/policy_roots.omg) collects selection symbols and nested static
     arguments, backed by [scratch storage helpers](demand/demand_storage.omg).
- **`scan/`** — declaration and body scanning:
  [Declaration scans](scan/declarations.omg) and [declaration lookups](scan/declaration_lookup.omg)
  visit signatures and dispatch bodies to [the body scanner](scan/body_scan.omg) and its
  [worklist helpers](scan/body_worklist.omg).
- **`types/`** — domain type and expression classification:
  [Expression types](types/expression_types.omg) and [data domains](types/data_domains.omg)
  feed [type scanning](types/type_domains.omg), while
  [domain classification](types/domain_classification.omg) handles constrained types and alias cycles.

The [package build](build.omg) registers [demand tests](demanded_test.omg)
alongside [plan](domain_access_plans_test.omg) and [returned plan](returned_plan_test.omg) tests.
