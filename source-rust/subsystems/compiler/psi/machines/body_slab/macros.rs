// A field with a column name is a span. All other fields live in the
// typed payload itself. Generate both directions from the same roster.
macro_rules! store_field {
    ($slab:ident,$field:ident,$column:ident) => {
        append(&mut $slab.$column, $field)
    };
    ($slab:ident,$field:ident) => {
        $field.clone()
    };
}
macro_rules! load_field {
    ($slab:ident,$field:ident,$column:ident) => {
        $field.slice(&$slab.$column).iter().cloned().collect()
    };
    ($slab:ident,$field:ident) => {
        $field.clone()
    };
}
