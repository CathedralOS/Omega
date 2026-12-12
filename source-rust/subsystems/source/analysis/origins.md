# Source evidence and isolation

The analyzer needs the code selected by a Build and precise locations for
the operations it reports. The CLI opens the requested file with the package
manager's `ProjectInput::File`, selects one target, and uses the resulting
Product stage. This follows the project's lock and handles Build entries
that return another Build. A workspace roster alone has no Product to inspect.
Planning runs Build code and normal compile-time evaluations. The analyzer
never invokes the application entry, emits a native image, or installs
providers for execution. Temporary inspection output lives outside the
project's build directory.

`compiler::inspect_with_origins` uses the normal source publication and
portable admission checks, including target availability and dependency
reach. Compiler failures retain the Product's diagnostic attribution.
The inspection keeps the resulting Psi artifact paired with the same
judgment's existing source publication. Publication preserves type, machine,
block and operation IDs. The rules see only the published module and an
optional `Origins` interface. Only a fresh checked source invocation enables
inferences that rely on the checker having discharged ranking obligations.
Decoding a standalone artifact alone provides no such assurance. Ordinary
compilation needs no inspection object, analyzer callback, extra pass,
additional source retention, or new artifact section.

| Query | Evidence and scope |
| --- | --- |
| Type and field names | The accepted primary form maps structural type IDs to source declarations. Field lookups verify the field ID within that type. Purely structural carriers can lack a source declaration. |
| Type location | The declaration symbol's retained source provenance can lead to the template for a generated instance. |
| Machine name | The checked elaboration retains the authored diagnostic name, including template names for specializations. |
| Block and operation locations | The machine's source tables supply authored spans. Synthetic sites can have no span. The tool does not infer a location from a nearby statement. |
| Selected lines | Sum of physical lines, including blank lines and comments, in selected non-toolchain Product source files, including selected dependencies. This input size excludes Build-only files and includes unreachable code. |

Locations use the package-relative logical filename and one-based line and
Unicode scalar column computed from the compiler's captured UTF-8 text.
Different packages may have matching filenames. Interpret a location with
the report's semantic subject. Unavailable coordinates stay absent. A
standalone module can supply semantic IDs alone, with no source companion.
Analysis covers the concrete published bodies after any requested Psi
optimizations. Separately checked generic templates and conformance witnesses
do not count as additional executable bodies.
