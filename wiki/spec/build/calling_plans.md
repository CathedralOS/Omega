# Boundary calling plans

Each boundary-trait requirement picks its calling policy. Terminal Psi keeps target-neutral demand, while each target's evaluated plan travels as a [realization input](../terminal-psi/boundary_calls.md).

<a id="syscall-binding-calling-policy"></a>

## Default calling convention

A boundary requirement with no declared or inherited `Calling<Policy>` uses Omega's compiler-owned calling convention for that target. C ABIs, kernel syscalls, and other foreign conventions require selecting a package-authored policy via `Calling<Policy>`. Ordinary Omega-to-Omega calls stay under compiler control.

## Authorship and evaluation

Arbitrary-width integers in boundary signatures keep their exact signedness and width. Ordinary Omega integer support implies no foreign ABI or atomic support: the selected plan must handle representation, fit, and placement, or the binding rejects. Internal multiword calls and software math helpers stay the compiler's job, with accounted scratch/stack and no hidden heap allocation or failure paths.

`Calling<Policy>` takes an explicit implementation parameter `const Policy: CallingPolicy` with no convention data subject. Its compile-time `plan` machine takes a normalized `BoundarySignature` and returns `Accepted(BoundaryEntryPlan)` or `Rejected(CallingPolicyRejection)`.

Evaluation is deterministic, terminating, and build-time admissible. Rejection pinpoints the incompatible feature at the relationship's span and yields no contract identity; accepted plans still undergo compiler validation and canonicalization.

Policies define `plan` inside their conformance block:

```omega
public FirmwarePolicy satisfies CallingPolicy {
    machine plan(signature: BoundarySignature) -> BoundaryPlanResult {
        make_firmware_plan(signature)
    }
}
```

`make_firmware_plan` is an ordinary package helper, or the member may build the plan inline. Both follow [inline conformance members](../language/conformances.md#declaration-and-selection). Accepting a plan validates only the calling description—not an opaque provider's claims or execution authority.

Omega source owns foreign ABI rules: classifying values, placing arguments/results, reserving stack, and choosing entry control. Bundled platform policies live in the [system library](declarations.md#library-responsibilities-and-names). Any package can define a convention in Omega from the same primitives without registering an ABI name. The evaluated plan is the sole source of foreign ABI rules for that call; the compiler checks it against signature and target, then emits calls and entries.

`{system}/calling/calling.omg` defines normalized signatures, placement, machine state, acceptance, and rejection using `u64` (never `address`; narrowing requires a checked range conversion). Policies compose closed primitives—they cannot emit instructions, supply relocations, inspect private carriers, or bypass validation. New register, placement, control, or state primitives require compiler support.

Boundary service parents add service reach; ordinary policy parents add contract identity only. Reusable boundary traits can parameterize their policy, giving each closed application its own contract. Providers cannot pick independent conventions for one requirement; mixed conventions need distinct applications or composed facets.

Static selection and direct calls need no runtime function values, environment capture, or code addresses. A boundary machine keeps its ordinary declaration and `satisfies` relationship; policy belongs on the requirement, not as a modifier on the machine.

## Plan structure

| Record | Owns |
| --- | --- |
| `CallPlan` | Parameter/result placement, private callback materialization, ordinary clobbers, stack alignment and shadow space, entry/return control. |
| `StatePlan` | Initial machine regime, interrupted state, saved/restored state, and permitted transitive machine-state use. |
| `BoundaryEntryPlan` | Both call and state plans, preserving separate identities. |
| `BoundaryPlanApplication` | Exact requirement, ordered native parameters (origins/shapes/placements), callback destinations, and evaluated entry plan. |

An ordinary call ABI does not describe hardware interrupting an active execution; alignment between the two facets for ordinary calls never merges their meanings.

One native-parameter identity space holds passed semantic parameters and private callbacks. Declaration order sets native position after excluding dispatch-only parameters; declared names give nominal identity under the requirement. Multi-register aggregates remain one parameter with multiple locations. Whole-parameter and private-field destinations share this space ([callback destinations](private_callbacks.md#declared-native-destinations)).

### Table dispatch argument accounting

A calling plan classifies the parameter chosen by its [function-table binding](foreign_bindings.md#function-table-bindings) as dispatch-only or passed normally. A dispatch-only parameter stays a semantic argument and checked read source, but takes no native slot. A passed table serves both lookup and native arguments; a separate receiver is passed normally.

Normalize this mapping before placing registers, stack slots, or aggregate pieces, keeping parameter identities, roles, native origins, and selected field in the plan application. The binding adds no second policy and cannot alter the mapping. Missing, duplicate, wrong-requirement, or incompatible mappings reject; a native binding without table lookup cannot leave a dispatch-only parameter unaccounted for.

Policies return `BoundaryEntryPlan.table_arguments`: `TableArguments::PassAll` places every argument; `TableArguments::DispatchOnly { parameter: id }` takes the lookup parameter's `NativeParameterIdentity.identity` from this signature. Private callbacks and foreign-requirement identities cannot supply it.

Other parameters keep declaration order and callback mappings, with no dispatch-prefix rule or general reordering. Evaluation, readability, lifetime, authority, and memory effects of the table still apply without a native slot.

## Shape and placement

[Boundary shapes](boundary_shapes.md) defines classifiable types. Separately, [structural access](../terminal-psi/structural_access.md) requires borrowed parameters to preserve their referents; indirect ABI placement of an owned value never creates a borrow.

For by-value opaque runtime values, [representation selection](opaque_representations.md) closes shape, movement, and lifecycle before policy evaluation. The policy classifies that closed application without choosing or reconstructing private layouts. Reference-only pointees need no by-value application.

## Validation

One validated plan governs outbound calls and inbound entry/exit code, checking:

- every native parameter and result is placed once and compatibly;
- stack ranges, alignment, shadow space, and register classes agree;
- ordinary clobbers fit the ABI regime;
- saved/restored state covers the state commitment;
- entry/exit control fits the initial regime; and
- target and provider applicability match the requirement.

Unordered register/clobber sets normalize before fingerprinting so equivalent encodings match. Regime-changing instructions require their starting regime and establish the next; regions on each side keep separate plans rather than one mixed-mode plan.

## Checked assembly implementations

An `asm machine` can implement ordinary machine requirements. A selected boundary implementation consumes the requirement's validated entry plan—assembly adds neither a second policy nor an `outputs` interface. Semantic signatures may return aggregates across registers or an indirect buffer. Every result location must be initialized and valid at return, with stack and preservation obligations satisfied. Permitted parameter mutations stay independent effects.

Entry register bindings initialize working state rather than redefining native positions. Setup may emit instructions, preserving overlapping incoming values until read. Internal assembly CFG edges neither repeat setup nor add another boundary.

The entry contract binds native pointer lanes to authorized argument/result storage; checked copies, offsets, and joins keep only justified provenance, extents, and permissions. Naming a hidden result pointer's register grants no access authority by itself. Inferred clobbers record writes. Saved-state restoration proves preservation ([assembly](../language/assembly.md#register-initialization-and-calling-plans)).

## Identity and selection

ABI identity is the canonical evaluated promise—not policy source, construction order, or a friendly name—committed by domain-separated BLAKE3 (compact fingerprints are report coordinates only). Refactoring policy code while preserving normalized output keeps ABI identity; observable placement or state changes break it.

Physical-plan identity is weaker than application identity, which adds the requirement, ordered nominal parameter map, callback materializations, and opaque representation applications. Swapping identically shaped parameters breaks application identity even when register placement is unchanged.

[Provider selection](provider_selection.md) picks checked implementations or derives native backing from package-local Build bindings. `Build::bind_native::<Requirement>(builder, target, locator)` keeps the requirement's full signature and calling-policy application with no forwarding stub, inferring literal byte lengths. Locators, syscall numbers, and target labels never pick a policy; the compiler checks locators against the evaluated plan. `Syscall` needs compatible `SupervisorCall` entry control (rejecting syscall bindings on ordinary Omega calls), and `DllImport` needs compatible `CallReturn`.

A descendant boundary trait may own an inherited requirement's schema while the row keeps the declaring requirement's identity.

Import, vtable, and service-table consumers carry the evaluated plan through layout and emission; they cannot reselect it from the target or duplicate its arity in a dispatch recipe. Dispatch-only operands are semantic parameters in the plan, never synthetic operands added by a binding kind. Missing or unrealizable plans reject. Wider scratch slots never redefine foreign scalar types, and insufficient storage rejects.

The evaluated plan is the published promise; backend stages carry it through realization, and emitted code must obey its [machine-state limits](machine_state_evidence.md).

## WebAssembly calling policies and regimes

WebAssembly targets use three compiler-owned boundary calling policies and two linear-memory `MachineRegime` values:

| Calling policy | Target profiles | `MachineRegime` | Entry control |
| --- | --- | --- | --- |
| `Wasm32Core` | `wasm32_wasi`, `wasm32_freestanding` | `Wasm32Linear` | `CallReturn` |
| `Wasm64Core` | `wasm64_wasi`, `wasm64_freestanding` | `Wasm64Linear` | `CallReturn` |
| `WasmCanonicalAbi` | `wasm32_wasi_p2` | `Wasm32Linear` | `CallReturn` |

`Wasm32Linear` executes against 32-bit linear memory (`Address(32)` shadow-stack pointer in `i32`), and `Wasm64Linear` executes against 64-bit `memory64` linear memory (`Address(64)` shadow-stack pointer in `i64`). Neither regime exposes hardware general-purpose registers, vector register banks, or interrupt state, so `SupervisorCall` and `InterruptReturn` entry controls reject on all WebAssembly targets.

Placement follows the selected policy:

- **Scalars (`Wasm32Core` and `Wasm64Core`):** Integers up to 32 bits pass as Wasm `i32`; 64-bit integers pass as `i64`; `f32` and `f64` pass as Wasm `f32` and `f64`; admitted `v128` vectors pass as `v128`; `address` and `Ptr<Value>` pass as `i32` under `Wasm32Linear` and `i64` under `Wasm64Linear`.
- **Aggregates (`Wasm32Core` and `Wasm64Core`):** Fixed-layout aggregates pass either as explicit flattened core operands/results when permitted by the policy or indirectly via a linear-memory pointer (`i32` or `i64`) backed by caller or shadow-stack storage with checked alignment and borrow/copy custody.
- **Canonical ABI (`WasmCanonicalAbi`):** Component imports and exports on `wasm32_wasi_p2` lift and lower strings, lists/slices, records, variants, and resource handles under the Component Model Canonical ABI, representing guest buffers in linear memory as `(pointer: i32, length: i32)` pairs allocated through `cabi_realloc` for inbound lifting/lowering.
