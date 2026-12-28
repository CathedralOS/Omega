// We implement the `#[derive(Record)]` procedural macro for
// `record_storage::Record`, generating structural `write` and `read`
// implementations across structs and enums. Struct fields serialize in
// declaration order, enums serialize their zero-based variant index as a varint
// `u32` tag followed by variant fields, and fields annotated with
// `#[record(skip)]` are omitted on write and reconstructed via
// `Default::default()` on read. A type annotated with
// `#[record(write_scope = path)]` writes its fields inside
// `path(self, output, |output| ...)`, which lets it prepare the writer for its
// own fields (such as installing a renumbering) and restore it afterward. An
// optional `#[record(format = b"...")]` prefix identifies an incompatible layout
// before reading its fields.

// This wire format is compiler-private and guarded by producer identity because
// field and variant order directly determine the stored bytes. Each generated
// `write` and `read` enters the enclosing record's nesting budget via
// `output.record` / `input.record`, and each field delegates to its own
// `Record` implementation to charge decoded allocations.

// Every generic type parameter on a derived type automatically receives a
// `::record_storage::Record` bound. Rust `union` declarations are rejected at
// compile time because compiler records never store untagged unions.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

use proc_macro::TokenStream;
use quote::{format_ident, quote};
use syn::{Data, DeriveInput, Fields, GenericParam, parse_macro_input, parse_quote};

#[proc_macro_derive(Record, attributes(record))]
pub fn derive_record(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    match expand(input) {
        Ok(output) => output.into(),
        Err(error) => error.to_compile_error().into(),
    }
}

fn skipped(field: &syn::Field) -> syn::Result<bool> {
    let mut skip = false;
    for attribute in &field.attrs {
        if attribute.path().is_ident("record") {
            attribute.parse_nested_meta(|nested_attribute| {
                if nested_attribute.path.is_ident("skip") {
                    skip = true;
                    Ok(())
                } else {
                    Err(nested_attribute
                        .error("expected record(skip) for derived, nonsemantic state"))
                }
            })?;
        }
    }
    Ok(skip)
}

#[derive(Default)]
struct RecordOptions {
    write_scope: Option<syn::Path>, // Optional wrapper called around field writes to scope writer state.
    format: Option<syn::LitByteStr>, // Optional nonempty magic byte prefix checked before decoding fields.
}

fn options(input: &DeriveInput) -> syn::Result<RecordOptions> {
    let mut options = RecordOptions::default();
    for attribute in &input.attrs {
        if attribute.path().is_ident("record") {
            attribute.parse_nested_meta(|nested_attribute| {
                if nested_attribute.path.is_ident("write_scope") && options.write_scope.is_none() {
                    options.write_scope = Some(nested_attribute.value()?.parse()?);
                } else if nested_attribute.path.is_ident("format") && options.format.is_none() {
                    let format: syn::LitByteStr = nested_attribute.value()?.parse()?;
                    if format.value().is_empty() {
                        return Err(
                            nested_attribute.error("record format must have a nonempty prefix")
                        );
                    }
                    options.format = Some(format);
                } else {
                    return Err(nested_attribute
                        .error("expected one write_scope or format on a record type"));
                }
                Ok(())
            })?;
        }
    }
    Ok(options)
}

fn fields(
    fields: &Fields,
) -> syn::Result<(
    Vec<proc_macro2::TokenStream>,
    Vec<proc_macro2::TokenStream>,
    Vec<proc_macro2::TokenStream>,
)> {
    let mut bindings = Vec::new();
    let mut writes = Vec::new();
    let mut reads = Vec::new();
    for (position, field) in fields.iter().enumerate() {
        let binding = format_ident!("value_{}", position);
        let skip = skipped(field)?;
        let pattern = if skip { quote!(_) } else { quote!(#binding) };
        let read = if skip {
            quote!(::core::default::Default::default())
        } else {
            writes.push(quote!(::record_storage::Record::write(#binding, output)?;));
            quote!(::record_storage::Record::read(input)?)
        };
        if let Some(name) = &field.ident {
            bindings.push(quote!(#name: #pattern));
            reads.push(quote!(#name: #read));
        } else {
            bindings.push(pattern);
            reads.push(read);
        }
    }
    Ok((bindings, writes, reads))
}

fn shape(fields: &Fields, values: &[proc_macro2::TokenStream]) -> proc_macro2::TokenStream {
    match fields {
        Fields::Named(_) => quote!({ #(#values),* }),
        Fields::Unnamed(_) => quote!((#(#values),*)),
        Fields::Unit => quote!(),
    }
}

fn expand(mut input: DeriveInput) -> syn::Result<proc_macro2::TokenStream> {
    let name = &input.ident;
    for parameter in &mut input.generics.params {
        if let GenericParam::Type(parameter) = parameter {
            parameter
                .bounds
                .push(parse_quote!(::record_storage::Record));
        }
    }
    let (implementation, arguments, conditions) = input.generics.split_for_impl();
    let (write, read) = match &input.data {
        Data::Struct(data) => {
            let (bindings, writes, reads) = fields(&data.fields)?;
            let binding = shape(&data.fields, &bindings);
            let construction = shape(&data.fields, &reads);
            (
                quote!(let Self #binding = self; #(#writes)* Ok(())),
                quote!(Ok(Self #construction)),
            )
        }
        Data::Enum(data) => {
            let mut writes = Vec::new();
            let mut reads = Vec::new();
            for (position, variant) in data.variants.iter().enumerate() {
                let tag = u32::try_from(position).map_err(|_| {
                    syn::Error::new_spanned(
                        &variant.ident,
                        "compiler record enum exceeds u32 variant tag range",
                    )
                })?;
                let variant_name = &variant.ident;
                let (bindings, fields_write, fields_read) = fields(&variant.fields)?;
                let binding = shape(&variant.fields, &bindings);
                let construction = shape(&variant.fields, &fields_read);
                writes.push(quote!(Self::#variant_name #binding => { output.write_var_u32(#tag)?; #(#fields_write)* Ok(()) }));
                reads.push(quote!(#tag => Ok(Self::#variant_name #construction)));
            }
            (
                quote!(match self { #(#writes),* }),
                quote!(match input.read_var_u32()? { #(#reads,)* _ => Err(input.error(concat!("unknown ", stringify!(#name), " variant"))) }),
            )
        }
        Data::Union(_) => {
            return Err(syn::Error::new_spanned(
                name,
                "compiler records do not store Rust unions",
            ));
        }
    };
    let options = options(&input)?;
    let write = match options.write_scope {
        None => write,
        Some(scope) => quote!(#scope(self, output, |output| { #write })),
    };
    let (write, read) = match options.format {
        Some(format) => (
            quote! { output.extend(#format)?; #write },
            quote! {
                if input.take(#format.len())? != #format {
                    return Err(input.error(concat!("unsupported ", stringify!(#name), " record format")));
                }
                #read
            },
        ),
        None => (write, read),
    };
    Ok(quote! {
        impl #implementation ::record_storage::Record for #name #arguments #conditions {
            fn write(&self, output: &mut ::record_storage::RecordWriter) -> Result<(), ::record_storage::RecordError> { output.record(|output| { #write }) }
            fn read<__CompilerRecordContext>(input: &mut ::record_storage::RecordReader<'_, __CompilerRecordContext>) -> Result<Self, ::record_storage::RecordError> { input.record(|input| { #read }) }
        }
    })
}
