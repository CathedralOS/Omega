# Typed preparation (Psi 04)

Static arguments, type guards and extent calls consume the type IDs recorded by Stage 03. When specializing an applied machine argument, Stage 04 looks up each nested builtin by its own source span.

View policies retain the resolved field owner so imported records with the same name cannot exchange access permissions.

`view_policies` settles closed layout and access conformances once per resolved symbol. The prepared rows carry field offsets, schema fingerprints, observations, and dense route operand slots. Each placed domain binds observations to its schema field slots. Unknown or repeated fields leave the placement unavailable.

Layout queries read the Stage 03 type for each operand. A missing type leaves the query deferred.

Record reflection pairs each closed visit with the field specializations selected for its visitor in `PreparedSideTable::record_visitors`. Reused specializations retain the same association as newly created ones.

The product driver calls
[`prepare_product_side_table`](src/side_table_preparation.rs)
to evaluate constants and close generic calls over frozen syntax. Stage 05 reads the
resulting [`PreparedSideTable`](../../../representations/prepared-source/side_table.rs)
and still refuses missing specializations, unresolved fields and unsupported shapes.

A callback argument such as `Channel<Cursor, State>` can first become
concrete inside a generic caller. [Resolve its nested parameters](src/side_table_preparation/static_arguments.rs)
in the caller's scope. When the concrete application has no type row
yet, parallel planning defers the call to serial commitment.
[NewApplications](src/side_table_preparation/applications.rs) interns
the missing rows for that wave, including shared nested arguments.
The product appends them in reservation order before preparing the
next wave. Existing IDs stay valid. Read-only queries and borrowed
build prefixes cannot extend the pool.

Specialization keys contain constant IDs. During folding, the prepared table
indexes integers and nullary cases by their full value so repeated arguments
reuse the first ID without scanning every earlier constant. The index stores
pool positions. Growing it leaves the IDs and the order of the pool intact.

The [declaration index](src/side_table_preparation/declaration_index.rs) groups
root items by resolved symbol. Static arguments, aliases and providers look up
only that symbol's declarations in source order. A helper nested inside a
machine stays outside this root lookup.

The index also records provider, conformance, domain and alias roots in source
order. Later phases visit only their own rows. Sibling helpers share a range
of captured parameters. Contiguous machine symbols address the sorted records
directly, while sparse and synthesized symbols use an open-addressed index.

For each specialization, preparation collects the selected expressions, dense
slots, and borrowed syntax nodes in reusable scratch, while scattering the
active coercion suffix into a tightly bounded flat table. A reverse traversal
in 128 KiB tiles folds children before parents and fills the four flat output
columns together. Slots outside the selected branches retain their empty values.
Calls and applied names occupy the consumed suffix of the scratch in source order.
Closing just those sites preserves specialization IDs and refusal order.
The tile size bounds a sweep, while scratch capacity follows the largest body.

A helper nested in a selected method keeps the enclosing specialization in
its key. Sibling requirements use that conformance even when another method
has the same type arguments. The prepared argument list puts captured
parameters before the helper’s own binders.


Generic calls that initialize a constant have no enclosing machine. Stage 04
walks the entire initializer and records each call's specialization by
expression slot. Two calls inside an array can use distinct static arguments
even if they name the same imported machine. A machine passed as an argument
also belongs to the initializer's reachable declarations.

Before product lowering, the driver runs deferred initializers through the
checked Psi evaluator. Each settled value is available to later initializers.
Stage 04 then completes any remaining constants that depend on those values,
including arrays made of generated rows. Integer fields of aggregate results retain the
Build integer carrier until Stage 05 applies each field's declared type.

Specialization reports invalid static arguments at the call site. Any request it
cannot handle stays on the owning declaration for lowering to report if the
program actually uses it. Subsequent passes attach domain theories and field
identities to the trees, and stage 06 checks the resulting lowered form.

For a file-qualified implementation argument such as `|engine|::Vector`,
[specialization](src/side_table_preparation.rs) uses the typed descriptor
of the declaration selected in stage 02. Forwarding the argument preserves
that descriptor so a call through the binder selects the same member.

An owned-activation operation has no Omega body. When its reply type is known,
specialization closes its parameter and result types like a normal body while
leaving the declaration bodyless; later stages keep the selected core operation
without looking for a provider.

The declaration index excludes machines that Stage 03 explicitly marked as Build-only in a shared source file. Missing type information by itself never excludes a product machine.

## The list today

| Pass | What it writes | Who reads it |
| --- | --- | --- |
| [specialization](src/passes/specialization/specialization.rs) | For static-argument calls (`relay::<u8>(..)`, `advance::<Hold>(..)`): parameter bindings on the application, and—when arguments are closed—the specialized machine copied from the generic template with parameters substituted, which the call then targets | Structural elaboration reads open applications in generic machines from bindings (`read/invocations/calls.rs`, `type_arguments`), reads specialized machines like ordinary closed machines, and reads the template and application from its declaration (`declare.rs`, `application`) |
| [conformance headers](src/passes/conformance_headers.rs) | Applied requirement signatures for concrete providers and record arguments, including guarantees added by a transparent refinement. A generic member keeps its own parameters even when no source call names it. | Lowering reads required inputs and results from each closed signature |
| [domain applications](src/passes/domain_applications.rs) | The declaration's underlying type, proof facts and cleanup selection with type and value arguments substituted, or a refusal on that application | Structural elaboration reads the theory for the exact declaration and semantic domain identity |

Record patterns already carry their record and field identities from typing.
Preparation preserves them while lowering checks the subject, full field
coverage and ownership rules.

For a reflected sum visitor, specialization checks both callback interfaces and
generates a candidate helper per declared case. Stage 05 tests the applied sum's
type contracts during dispatch and accepts callbacks only for reachable cases.
[Active-case expansion](src/passes/specialization/reflected_fields/active_cases.rs) · [Dispatch lowering](../../02_lower/05_prepared-typed-trees-to-lowered-program/src/read/bodies/transitions.rs)

Specialization handles single-state generic machines with bodies for two kinds of
arguments, bound through one operand shape:
- Type parameters given plain named types (a builtin, a parameterless data
  declaration, or an in-scope type parameter).
- Implementation parameters given plain named implementations (parameterless,
  matching the bound's trait at earlier binder types—such as `CoinByBoth` for `E satisfies
  EqualImpliesIdentity<T>` with `T` given `Coin`—or an in-scope
  implementation parameter).

A runtime value binder becomes an ordinary leading parameter of the specialized
machine. Calls that supply the same runtime type share that machine. Each call
passes its own value expression, including a field read, so the checker sees
the actual argument when it checks the machine's entry contract.

In a machine generated for an implementation, every call through the parameter
(in the body or a clause) targets the machine selected for that requirement and
records `StaticRequirementDispatch`, which structural elaboration reads
(`read/invocations/calls.rs`, `requirement_call`). Two names for one
implementation share one application. A call applying a trait requirement's own
parameters (`Probe::take::<Reading>(..)`) works the same way without copying a
body: side-table preparation records one closed requirement specialization and
contract per application, read as any requirement during Stage 05 lowering. Selected machines can also appear
inside data types: specializing `pack<S, At>` makes `Sequence<S, At>` reference
the same machine declaration the call enters. Applied types like `Pair<u8>`,
applied implementations, parameterized requirements on implementation calls, and
generic machines owning data or declaring lifetimes are not yet handled; the call
stays untouched and its owning machine records `DeferredRequest::StaticApplication`,
reported only if the program uses that machine. This pass generates what
applications request and checks no proofs: the lowered-form checker proves each
generic machine as written and re-checks each specialized copy.

Value parameters (`const Tag: u64`, `const Flag: bool`) accept integer literals,
`true`, or `false`. Constant literal arithmetic such as
`configure::<(8u64 + 9u64)>(..)` arrives already folded by typing
(`typed_trees::const_integer::closed_literal`), so `17u64`, `(8u64 + 9u64)` and
`(20 - 3)` map to one application. Expressions typing cannot fold (mixed integer
types, out-of-range results, names or calls) stay as pending requests on the
holding machine.

A Build selection inside a generic helper,
`Build::select_provider::<Reading<Tag>, FirstReading<Tag>>(builder, target)`, is
copied verbatim because its operands are the Build request rather than static
arguments to specialize. When the selection reader inspects the copy,
`typed_trees::product_operand::capture_static_environment` reads each parameter's
value from the generated machine's application.

Closing a generic machine copies its nested declarations alongside it. The pass
validates the tree and allocates fresh symbols for every machine, entry, formal
and local before rebinding bodies, so sibling calls share one symbol map. Each
copy keeps its own source, inherits the enclosing static arguments, leaves any
independent helper type parameters open for its own calls, and passes runtime
values through ordinary arguments.

A fully applied named map with a default type-only parameter list uses the same
[copier](src/passes/specialization/conformances/named_conformances.rs). The call
names the public requirement, and one `CapturedMachineApplication` stores the
map's constructor bindings, full argument tuple, supplying owner, selected root
member, and the source and entry of every copied private machine. Even unused map
parameters contribute to copy identity. Ordinary named calls still reject map
lifetimes, non-type map parameters and installation-bound reach rows.

When a call passes a record such as `Selected<u8>`, its copied members retain
the caller that supplied `u8` and the prepared trait arguments used to check
their bodies. These identify the same selection when the record is forwarded.

A copied implementation member with its own static parameters, such as a default
`forward<const Count: u64>` called as `forward::<17u64>`, stays a template copy
and is closed by a second specialization under the call's lexical owner.
`CapturedMachineApplication::closed_members` maps the call's application to that
closed copy so stage 05 targets it directly.

When a Build selects a generic provider, the same copier specializes each
supplied method—for example, binding `FirstReading<[Holder<u64>; 2], 17>` into
its methods. Target choices under the same owner share bodies when the
implementation and all arguments match. The lowered-form checker still checks
the original method against its public contract with the value parameter free.

## What is not here yet

The deleted preparation stage ran about forty passes across five categories.
Three categories return here: checker annotations, specialization of generic
machines and requirements, and value-receiver call selection. Typing in
[Psi 03](../03_symbol-resolved-trees-to-typed-trees/src/expressions/expression_meanings.rs)
already prepares operator calls with their authored selection and static
arguments. The first annotation pass and type-argument specialization are in
place; until the remaining passes return, unhandled requests remain in the trees
and structural elaboration refuses them by name (`generic application`,
`receiver call`, `static requirement dispatch`, and so on).

Two categories do not return here: old checker judgments (wire protocol,
assembly proof checks, domain membership types, mathematical declarations) now
belong to the lowered-form checker, and compile-time evaluation stays an explicit
request refused downstream until the route's evaluator handles it.

Two deleted annotations have no reader on this route and were dropped: an
assignment's receiving type and a local home for an assigned parameter.
Structural elaboration computes both directly from its own slots.

The prepared result owns the frozen source and the inputs used to evaluate named
constants, computed type arguments and array extents. Each evaluation records the
constants it references and the deployments that approved it; pending deployments
stay explicit. Build reads constant dependencies from this result after lowering,
and source validation rejects unsupported wire demands before evaluation.

When a compile-time call supplies a type argument such as `Buffer<capacity()>`,
[constant argument settlement](../../../representations/typed-trees/type_records/constant_arguments.rs)
writes the typed literal at the original type site and updates dependent array
lengths, domain facts and data members. The evaluator runs this step before
evaluating the next argument, and specialization runs it on expressions copied
into concrete machines.

Specialization associates each constant argument with its parameter symbol. An expression can read that argument only through a reference to the same parameter.

An array type like `[u8; WIDTH]` references the constant supplying its length;
preparation reads the evaluated value whether the initializer is a literal or a
machine call. Literal extents like `[u8; 4]` store their length directly.
[Extent handoff test](tests/computed_array_extents.rs)

For a nullary extent call, preparation records the expression slot when a boundary requirement lacks a unique provider. This lets lowering distinguish an unbound call from one awaiting target evaluation.

The Product driver binds Build-selected operands against authored typed
declarations before specialization, so source calls and applied Product
requirements share the same static argument binding and closed requirement header.
[Product policy](../../../driver/compile_product/policy/product_policy.rs) · [Static operand binding](../../../representations/typed-trees/callables/static_operand_binding/static_operand_binding.rs)

Because this stage sees the entire bundled library without knowing what an entry
uses, an immediate error would reject every program—even ones that never reach
the construct. Any pass handling constructs present in the library must either
serve every case or defer refusal to the declaration's reader.
