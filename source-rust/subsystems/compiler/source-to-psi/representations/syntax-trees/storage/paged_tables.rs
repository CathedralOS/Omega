// Support macro generating multi-arena table structs whose paged arenas stay synchronized across checkpoints, pages, and relocation.

// Every `arena` and nested `roster` declared in a `paged_roster!` advances
// generations, checkpoints, rewinds, shares pages, adopts, and relocates in
// lockstep so cross-arena handles within a table never drift out of sync.
macro_rules! paged_roster {
    (
        $(#[$table_meta:meta])*
        $table_vis:vis struct $table:ident => $checkpoint_vis:vis $checkpoint:ident {
            $( arena $field:ident: $ty:ty, )*
            $( roster $nested:ident: $nested_ty:ty => $nested_checkpoint:ty, )*
        }
    ) => {
        $(#[$table_meta])*
        #[derive(Debug, Clone, syntax_trees_derive::SyntaxEquivalent, record_storage::Record)]
        $table_vis struct $table {
            $( $field: arena::PagedArenaSet<$ty>, )*
            $( $nested: $nested_ty, )*
        }

        $checkpoint_vis struct $checkpoint {
            $( $field: arena::PagedArenaFrontier<$ty>, )*
            $( $nested: $nested_checkpoint, )*
        }

        impl $table {
            #[inline]
            pub(crate) fn append_checkpoint(&self) -> $checkpoint {
                $checkpoint {
                    $( $field: self.$field.frontier(), )*
                    $( $nested: self.$nested.append_checkpoint(), )*
                }
            }

            #[inline]
            pub(crate) fn rewind_appended(&mut self, checkpoint: $checkpoint) {
                $( self.$field.rewind_appended(checkpoint.$field); )*
                $( self.$nested.rewind_appended(checkpoint.$nested); )*
            }

            pub(crate) fn share_pages(&mut self) {
                $( self.$field.share_pages(); )*
                $( self.$nested.share_pages(); )*
            }

            pub(crate) fn shrink_to_fit_exact(&mut self) {
                $( self.$field.shrink_to_fit_exact(); )*
                $( self.$nested.shrink_to_fit_exact(); )*
            }

            #[inline]
            pub(crate) fn new_with_generation(generation: u32) -> Self {
                Self {
                    $( $field: arena::PagedArenaSet::with_generation(generation), )*
                    $( $nested: <$nested_ty>::new_with_generation(generation), )*
                }
            }

            pub(crate) fn reset_retain_capacity_with_generation(&mut self, generation: u32) {
                $( self.$field.reset_retain_capacity_with_generation(generation); )*
                $( self.$nested.reset_retain_capacity_with_generation(generation); )*
            }

            pub(crate) fn adopt(&mut self, other: Self) {
                $( self.$field.adopt(other.$field); )*
                $( self.$nested.adopt(other.$nested); )*
            }

            pub(crate) fn begin_page(&mut self, generation: u32) {
                $( self.$field.begin_page(generation); )*
                $( self.$nested.begin_page(generation); )*
            }

            pub(crate) fn relocate_page(
                &mut self,
                relocation: &crate::PageRelocation,
            ) -> Result<(), &'static str> {
                $( self.$field.relocate_single_page(relocation.generation, |row| {
                    crate::SyntaxRelocate::relocate(row, relocation)
                })?; )*
                $( self.$nested.relocate_page(relocation)?; )*
                Ok(())
            }
        }
    };
}

pub(crate) use paged_roster;
