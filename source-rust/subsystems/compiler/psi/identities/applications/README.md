# Application identities in published Psi

Source typing writes the canonical type, constant, conformance, and callback identities that Psi carries through compilation. Native compilation, the interpreter, and package review read these same records. Builtin symbol conversion lives in [typed trees](../../../source-to-psi/representations/typed-trees/type_records/type_identity/type_identity.rs).

- [Callback declarations](src/callback_declarations.rs) bind a private destination to its chosen application.
- [Conformance identities](src/conformance_identity.rs) encode selected applications and compute their digests.
- [Opaque representations](src/opaque_representations.rs) bind a chosen representation to its exact conformance.
- [Constant values](src/const_value.rs) and [type identities](src/type_identity.rs) encode and decode canonical identity forms.

Encoding checks verify framing and digests over supplied bytes; source selection, evaluation, and approval belong to their compiler stages.

A suffixed integer operation in a callable contract records its policy and both signed or unsigned operand widths before its two operands, distinguishing Wrapping, Saturating, and Trapping operations. Shift counts use their own integer type; all other arithmetic requires matching operand types.
