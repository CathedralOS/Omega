use crate::Diagnostic;
use std::borrow::Borrow;

#[macro_export]
macro_rules! debug_display {
    ($type:ty) => {
        impl std::fmt::Display for $type {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                std::fmt::Debug::fmt(self, formatter)
            }
        }
    };
}

#[macro_export]
macro_rules! diagnostic_display {
    ($type:ty) => {
        impl std::fmt::Display for $type {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                self.diagnostic.fmt(formatter)
            }
        }
    };
}

#[macro_export]
macro_rules! string_diagnostic {
    ($type:ty) => {
        impl std::fmt::Display for $type {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.write_str(&self.0)
            }
        }

        impl std::error::Error for $type {}
    };
}

#[macro_export]
macro_rules! failed_display {
    ($type:ty, $message:literal) => {
        impl std::fmt::Display for $type {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(formatter, concat!($message, ": {:?}"), self)
            }
        }
    };
}

pub fn error_in_context(context: &str, message: impl std::fmt::Display) -> Vec<Diagnostic> {
    vec![Diagnostic::error(format!("{context}: {message}"))]
}

fn join_display<'item, I, T, R>(
    items: I,
    separator: &str,
    mut render_item: impl FnMut(&'item T) -> R,
) -> String
where
    I: IntoIterator<Item = &'item T>,
    T: 'item,
    R: Borrow<str>,
{
    let items = items.into_iter();
    let mut joined_text = String::with_capacity(items.size_hint().0.saturating_mul(8));
    for (item_index, item) in items.enumerate() {
        if item_index > 0 {
            joined_text.push_str(separator);
        }
        joined_text.push_str(render_item(item).borrow());
    }
    joined_text
}

pub fn comma_join_display<'item, I, T>(
    values: I,
    display_name: impl FnMut(&'item T) -> String,
) -> String
where
    I: IntoIterator<Item = &'item T>,
    T: 'item,
{
    join_display(values, ", ", display_name)
}

pub fn bracketed_display_names<'item, I, T>(
    items: I,
    mut display_name: impl FnMut(&'item T) -> String,
) -> String
where
    I: IntoIterator<Item = &'item T>,
    T: 'item,
{
    let items = items.into_iter();
    let lower_bound = items.size_hint().0;
    if items.size_hint() == (0, Some(0)) {
        return "[]".to_owned();
    }
    let mut bracketed_names =
        String::with_capacity(lower_bound.saturating_mul(8).saturating_add(2));
    bracketed_names.push('[');
    for (item_index, item) in items.enumerate() {
        if item_index > 0 {
            bracketed_names.push_str(", ");
        }
        bracketed_names.push_str(&display_name(item));
    }
    bracketed_names.push(']');
    bracketed_names
}

pub fn join_messages(diagnostics: &[Diagnostic]) -> String {
    if diagnostics.is_empty() {
        return String::new();
    }
    if diagnostics.len() == 1 {
        return diagnostics[0].message.clone();
    }
    let separator_bytes = (diagnostics.len() - 1) * 2;
    let total_bytes: usize = diagnostics
        .iter()
        .map(|diagnostic| diagnostic.message.len())
        .sum::<usize>()
        .saturating_add(separator_bytes);
    let mut joined_messages = String::with_capacity(total_bytes);
    for (diagnostic_index, diagnostic) in diagnostics.iter().enumerate() {
        if diagnostic_index > 0 {
            joined_messages.push_str("; ");
        }
        joined_messages.push_str(&diagnostic.message);
    }
    joined_messages
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ordered_lists_render_once_per_item_with_their_separator() {
        let names = ["alpha", "beta"];
        let name = |name: &&str| name.to_string();

        let mut renders = 0;
        let counted = |name: &&str| {
            renders += 1;
            name.to_string()
        };
        assert_eq!(comma_join_display(names.iter(), counted), "alpha, beta");
        assert_eq!(renders, 2);

        assert_eq!(bracketed_display_names(names.iter(), name), "[alpha, beta]");
        assert_eq!(comma_join_display(names.iter().take(0), name), "");
        assert_eq!(bracketed_display_names(names.iter().take(0), name), "[]");

        let diagnostics = [Diagnostic::error("first"), Diagnostic::warning("second")];
        assert_eq!(join_messages(&diagnostics), "first; second");
        assert_eq!(join_messages(&diagnostics[..1]), "first");
        assert_eq!(join_messages(&diagnostics[..0]), "");
    }
}
