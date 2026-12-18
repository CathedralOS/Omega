// Closed `#[repr(u8)]` wire-tagged enum macros (`tagged_vocabulary!`,
// `tag_from_all!`) that keep variant declarations, `ALL`, and `from_tag` in sync.
//
// We take `$variant_count` explicitly so the array length in `pub const ALL:
// [Self; $variant_count]` fails to compile if a variant is added or dropped
// without updating the count. `tag_from_all!` scans `Self::ALL` linearly so
// decoding cannot drift from the declared tags.

#[macro_export]
macro_rules! tagged_vocabulary {
    (
        $variant_count:literal;
        $(#[$enum_attribute:meta])*
        $visibility:vis enum $enum_name:ident {
            $($variant:ident = $wire_tag:literal),+ $(,)?
        }
    ) => {
        $(#[$enum_attribute])*
        #[repr(u8)]
        $visibility enum $enum_name {
            $($variant = $wire_tag),+
        }

        impl $enum_name {
            pub const ALL: [Self; $variant_count] = [$(Self::$variant),+];
        }
    };
    (
        $variant_count:literal;
        $(#[$enum_attribute:meta])*
        $visibility:vis enum $enum_name:ident {
            $($variant:ident = $wire_tag:literal => $label:literal),+ $(,)?
        }
    ) => {
        $crate::tagged_vocabulary! {
            $variant_count;
            $(#[$enum_attribute])*
            $visibility enum $enum_name {
                $($variant = $wire_tag),+
            }
        }

        impl $enum_name {
            pub const fn name(self) -> &'static str {
                match self {
                    $(Self::$variant => $label),+
                }
            }
        }
    };
}

#[macro_export]
macro_rules! tag_from_all {
    ($enum_name:ty, $error:ty => $unknown_tag_error:path) => {
        impl $enum_name {
            fn from_tag(tag: u8) -> Result<Self, $error> {
                Self::ALL
                    .into_iter()
                    .find(|variant| *variant as u8 == tag)
                    .ok_or($unknown_tag_error(tag))
            }
        }
    };
}
