# Domain access plans

[Plan evaluation](domain_access_plans.omg) uses the public records and queries in
[demanded.omg](demanded.omg). Start at `demanded_policy_domains` to trace how the
compiler selects live domain handles for evaluation.

1. [Live candidates](live_candidates.omg) admits unevaluated roots in input order,
   excluding build prelude and deferred refusals. A separate sorted index supports
   symbol lookup without reordering the result.
2. [Boundary bindings](boundary_bindings.omg) follows declaration metadata and
   scans projected inputs. [Signature contracts](signature_contracts.omg) identifies
   synthesized membership requirements and checks which parameters are needed.
3. [Policy reachability](policy_reachability.omg) validates specializations and
   follows dependencies, skipping edges that only describe a callable.
   [Policy roots](policy_roots.omg) collects selection symbols and nested static arguments.
4. [Declaration scans](declarations.omg) visit signatures and dispatch bodies to
   [the body scanner](body_scan.omg). Its [worklist helpers](body_worklist.omg)
   keep expression arguments separate from statement and transition arguments.

[Expression types](expression_types.omg) and [data domains](data_domains.omg)
feed [type scanning](type_domains.omg). [Domain classification](domain_classification.omg)
handles constrained types and alias cycles. Scans share [declaration lookups](declaration_lookup.omg)
and [scratch storage helpers](demand_storage.omg).

The [package build](build.omg) registers [demand tests](demanded_test.omg)
alongside [plan](domain_access_plans_test.omg) and [returned plan](returned_plan_test.omg) tests.
