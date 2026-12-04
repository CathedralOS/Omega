# Expanded Gamma program

Start at [gamma.gamma](gamma.gamma). A program holds a counted, authored-order
list of definitions, each with its function name, ordered parameter binding
atoms, and fully expanded Gamma body. Fixed byte helpers and profile adapters
are emitted separately rather than built as function plans.

[gamma/expressions.gamma](gamma/expressions.gamma) defines expression nodes and
constructors. [gamma/names.gamma](gamma/names.gamma) separates source atoms,
source binding IDs, function names, generated names, integer constants, and
fixed words. [gamma/primitives.gamma](gamma/primitives.gamma) builds Gamma
primitive calls from those nodes instead of text templates.

Each expression stores its kind, expanded expression-list height, two
serialization summaries, and kind-specific payload. Atoms have height 0. A call
adds 1 to the maximum height of its arguments; a let adds 1 to the maximum of
its initializer and body. This counts generated Gamma lists, including lowering
wrappers, not Delta expression depth or compiler continuation frames. Reused
nodes are immutable; height records their expanded nesting at each use.

The byte-extent summary records one complete serialized occurrence, not unique
DAG storage. Constructors compute it once from the
[serializer's shared formatting helpers](../emission/extents.gamma) and child
extents, without writing bytes or running Delta lowering. Rebuilding a node
after helper extraction refreshes the extent automatically; free-binding
collection keeps the completed body and its summaries unchanged. Checked
addition prevents wraparound. Caching this extent stops payload preflight from
repeatedly unfolding shared projection tails. Function spelling depends on the
compilation profile; definition framing, fixed runtime text, and the final LF
stay outside expression extents.

The second summary is an optional compact prefix for unary calls with short
fixed-word heads. [Its emission helper](../emission/unary_words.gamma) derives
it from the call shape and visible word bytes without special-casing any
primitive. Zero selects ordinary serialization. Both summaries add two
immutable pairs per node beyond kind, height, and payload. Accessors hide this
layout from lowering and normalization. Rebuilt nodes refresh both summaries;
reused nodes keep theirs.

Source atom payloads hold exact source spans via retained-node accessors. The
serializer copies those bytes directly without walking Delta expressions,
classifying constructs, or resolving names.

Source parameters, lets, and pattern binders receive binding atoms. Every
lowered reference reuses its binding atom, so identical names in disjoint scopes
keep distinct declaration identities. Lowering-generated bindings carry a marker
and source coordinate; normalization uses the same atom form with a marker and
program-wide ID for fresh helper names. Helper parameters and call arguments
share the ordered original binding atoms, whose spelling safety in independently
scoped Gamma functions is shown in the
[normalizer's scope proof](../normalization/README.md#captured-bindings). No
comparison inspects the numeric address of a Gamma pair reference.

Lowering, [body-height normalization](../normalization/README.md), and Gamma
serialization all share this representation. Normalization reads heights and
binding atoms and produces another program in the same form. The complete
normalized plan exists before any output is written. The representation alone
does not prove full Gamma-profile acceptance, compiler resource accounting, or
internal-failure reporting.
