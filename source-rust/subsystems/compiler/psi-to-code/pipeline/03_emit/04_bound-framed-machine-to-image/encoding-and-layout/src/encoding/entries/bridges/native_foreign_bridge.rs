// We encode bound foreign adapters and their `NativeForeignBridgePlan`
// instructions with their unresolved foreign-call relocation field.
use encoded_body::entries::EncodedForeignAdapter;
use physical_recipes::native_foreign_bridge::ForeignAdapterParts;
use physical_recipes::native_foreign_bridge::{
    NativeForeignBridgeCode, NativeForeignBridgeError as Error, NativeForeignBridgePlan,
};

pub fn encode_foreign_adapter<Origin>(
    plan: bound_framed_machine::entries::BoundForeignAdapter<Origin>,
) -> Result<EncodedForeignAdapter, Error> {
    let ForeignAdapterParts {
        bridge,
        imports,
        locator,
        application,
    } = plan.into_parts();
    Ok(EncodedForeignAdapter::from_encoding(
        encoded_body::issuer::ENCODER,
        ForeignAdapterParts {
            bridge: encode_native_foreign_bridge(bridge)?.into_code(),
            imports: super::imports::encode_import_program(imports),
            locator,
            application,
        },
    ))
}

pub fn encode_native_foreign_bridge<Origin>(
    plan: NativeForeignBridgePlan<Origin>,
) -> Result<NativeForeignBridge<Origin>, Error> {
    let (bytes, call_field_offset) =
        super::adapters::encode_instructions(plan.instructions()).map_err(|_| Error::Encoding)?;
    Ok(NativeForeignBridge {
        origin: std::marker::PhantomData,
        code: NativeForeignBridgeCode::from_recipe(plan, bytes, call_field_offset),
    })
}

/// A bridge encoded from the selected physical plan.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeForeignBridge<Origin> {
    code: NativeForeignBridgeCode,
    origin: std::marker::PhantomData<fn(Origin) -> Origin>,
}

impl<Origin> std::ops::Deref for NativeForeignBridge<Origin> {
    type Target = NativeForeignBridgeCode;
    fn deref(&self) -> &Self::Target {
        &self.code
    }
}

impl<Origin> NativeForeignBridge<Origin> {
    pub fn into_code(self) -> NativeForeignBridgeCode {
        self.code
    }
}
