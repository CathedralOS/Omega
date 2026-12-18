// Declarative accessor macro (`record_views!`) for encapsulated `wire` record
// structs, generating read-only getters and optional `const fn new` from one
// grouped field list.
//
// Accessor groups:
// - `copied`: takes `self` by value on a `Copy` record and returns the field by value.
// - `shared`: takes `&self` and returns a `Copy` field by value.
// - `borrowed`: takes `&self` and returns `&T` to an owned field.
// - `slice`: takes `&self` and returns `&[Element]` over an owned `Vec<Element>`.
// Adding `new;` after `record $record_name;` also generates `pub const fn new(...)`
// from the `copied` group when construction requires no runtime validation.

#[macro_export]
macro_rules! record_views {
    (
        record $record_name:ident; new;
        copied { $($copied_field:ident : $copied_type:ty),+ $(,)? }
        $(shared { $($shared_field:ident : $shared_type:ty),+ $(,)? })?
        $(borrowed { $($borrowed_field:ident : $borrowed_type:ty),+ $(,)? })?
        $(slice { $($slice_field:ident : $slice_element:ty),+ $(,)? })?
    ) => {
        impl $record_name {
            pub const fn new($($copied_field: $copied_type),+) -> Self {
                Self { $($copied_field),+ }
            }

            $crate::record_views!(@copied $($copied_field : $copied_type),+);
            $($crate::record_views!(@shared $($shared_field : $shared_type),+);)?
            $($crate::record_views!(@borrowed $($borrowed_field : $borrowed_type),+);)?
            $($crate::record_views!(@slice $($slice_field : $slice_element),+);)?
        }
    };
    (
        record $record_name:ident;
        $(copied { $($copied_field:ident : $copied_type:ty),+ $(,)? })?
        $(shared { $($shared_field:ident : $shared_type:ty),+ $(,)? })?
        $(borrowed { $($borrowed_field:ident : $borrowed_type:ty),+ $(,)? })?
        $(slice { $($slice_field:ident : $slice_element:ty),+ $(,)? })?
    ) => {
        impl $record_name {
            $($crate::record_views!(@copied $($copied_field : $copied_type),+);)?
            $($crate::record_views!(@shared $($shared_field : $shared_type),+);)?
            $($crate::record_views!(@borrowed $($borrowed_field : $borrowed_type),+);)?
            $($crate::record_views!(@slice $($slice_field : $slice_element),+);)?
        }
    };
    (@copied $($field:ident : $field_type:ty),+ $(,)?) => {
        $(pub const fn $field(self) -> $field_type {
            self.$field
        })+
    };
    (@shared $($field:ident : $field_type:ty),+ $(,)?) => {
        $(pub const fn $field(&self) -> $field_type {
            self.$field
        })+
    };
    (@borrowed $($field:ident : $field_type:ty),+ $(,)?) => {
        $(pub const fn $field(&self) -> &$field_type {
            &self.$field
        })+
    };
    (@slice $($field:ident : $element:ty),+ $(,)?) => {
        $(pub fn $field(&self) -> &[$element] {
            &self.$field
        })+
    };
}
