/*
    Activation claim ledgers, primitive local storage, scalar backing cells,
    paid runtime row reservations, runtime indexes, storage addresses, and
    execution-wide structural identities.

    We manage live cell reservations (`RuntimeRows`), primitive local homes and
    encodings, activation-scoped claim ledgers, and fresh structural referent
    identities.
*/

macro_rules! frame_fields {
    ($exec:expr, $depth:expr => $field:ident $(,)?) => {{
        let depth = $depth;
        if depth == $exec.call_stack.current() {
            &$exec.$field
        } else {
            &$exec
                .call_stack
                .get(depth)
                .ok_or_else(crate::boundary::errors::malformed)?
                .$field
        }
    }};
    ($exec:expr, $depth:expr => $($field:ident),+ $(,)?) => {{
        let depth = $depth;
        if depth == $exec.call_stack.current() {
            ($(&$exec.$field),+)
        } else {
            let frame = $exec
                .call_stack
                .get(depth)
                .ok_or_else(crate::boundary::errors::malformed)?;
            ($(&frame.$field),+)
        }
    }};
}
pub(crate) use frame_fields;

macro_rules! delegate_methods {
    (to $target:tt; $($rest:tt)*) => {
        delegate_methods!(@munch $target; $($rest)*);
    };
    (@munch $target:tt;) => {};
    (@munch $target:tt; $vis:vis fn $name:ident(&self $(, $arg:ident : $arg_ty:ty)*) -> $ret:ty; $($rest:tt)*) => {
        $vis fn $name(&self $(, $arg: $arg_ty)*) -> $ret {
            delegate_methods!(@field self, $target).$name($($arg),*)
        }
        delegate_methods!(@munch $target; $($rest)*);
    };
    (@munch $target:tt; $vis:vis fn $name:ident(&mut self $(, $arg:ident : $arg_ty:ty)*) -> $ret:ty; $($rest:tt)*) => {
        $vis fn $name(&mut self $(, $arg: $arg_ty)*) -> $ret {
            delegate_methods!(@field self, $target).$name($($arg),*)
        }
        delegate_methods!(@munch $target; $($rest)*);
    };
    (@munch $target:tt; $vis:vis fn $name:ident(&mut self $(, $arg:ident : $arg_ty:ty)*); $($rest:tt)*) => {
        $vis fn $name(&mut self $(, $arg: $arg_ty)*) {
            delegate_methods!(@field self, $target).$name($($arg),*);
        }
        delegate_methods!(@munch $target; $($rest)*);
    };
    (@field $self:ident, ($field:tt)) => { $self.$field };
}
pub(crate) use delegate_methods;

pub(crate) mod activation_storage;
mod component_scalar_loans;
pub(crate) mod guest_memory;
mod overlay;
#[path = "primitives/primitive_storage/primitive_storage.rs"]
pub(crate) mod primitive_storage;
pub(crate) mod runtime_indexes;
pub(crate) mod runtime_rows;
pub(crate) mod scalar_slots;
pub(crate) mod scalar_storage;
pub(crate) mod sorted_id_tables;
pub(crate) mod storage_addresses;
pub(crate) mod structural_identities;
