// Collects, declares, and relocates private function symbols referenced by
// foreign callbacks and direct private-function image addresses within the
// caller's `TerminalPsiIdentity` namespace.

use super::Error;
use super::ObjectFunctionLocation;
use crate::ObjectForeignCall;
use crate::{
    FunctionSymbolPlan, ObjectPlan, RelocationOrigin, RelocationRecord, SymbolKind, SymbolPlan,
};
use function_identity::MachineFunctionIdentity;
use machine_code::PlacedImageAddress;
use selected_instructions::SelectedImageAddressReference;
use terminal_psi::TerminalPsiIdentity;

fn direct_identity(address: &PlacedImageAddress) -> Option<MachineFunctionIdentity> {
    match address.reference {
        SelectedImageAddressReference::PrivateFunction { identity } => Some(identity),
        SelectedImageAddressReference::NativeCodeLayout { .. }
        | SelectedImageAddressReference::RetainedEntryStorageStart
        | SelectedImageAddressReference::ByteLiteral { .. }
        | SelectedImageAddressReference::InlinedByteLiteral { .. }
        | SelectedImageAddressReference::MachineDescriptor { .. } => None,
    }
}

pub fn identities(
    calls: &[ObjectForeignCall],
    addresses: &[PlacedImageAddress],
    psi: TerminalPsiIdentity,
) -> Result<Vec<MachineFunctionIdentity>, Error> {
    unique_identities(
        calls
            .iter()
            .flat_map(|call| &call.callback_addresses)
            .map(|row| row.target.callback_function)
            .chain(addresses.iter().filter_map(direct_identity)),
        psi,
    )
}

fn unique_identities(
    identities: impl Iterator<Item = MachineFunctionIdentity>,
    psi: TerminalPsiIdentity,
) -> Result<Vec<MachineFunctionIdentity>, Error> {
    let mut rows = identities
        .enumerate()
        .map(|(position, identity)| {
            if !identity.is_valid() || identity.caller() != psi {
                return Err(Error::Mismatch(
                    "private function reference escaped its exact caller namespace",
                ));
            }
            Ok((identity.to_bytes(), position, identity))
        })
        .collect::<Result<Vec<_>, _>>()?;
    // Sort by `(key, position)` to deduplicate on identity while keeping the
    // earliest occurrence, then restore first-seen `position` order so symbol
    // table indices remain deterministic.
    if !rows.is_sorted_by_key(|(key, position, _)| (*key, *position)) {
        rows.sort_unstable_by_key(|(key, position, _)| (*key, *position));
    }
    rows.dedup_by_key(|(key, _, _)| *key);
    if !rows.is_sorted_by_key(|(_, position, _)| *position) {
        rows.sort_unstable_by_key(|(_, position, _)| *position);
    }
    Ok(rows.into_iter().map(|(_, _, identity)| identity).collect())
}

pub(super) fn declare(
    identities: &[MachineFunctionIdentity],
    object: &mut ObjectPlan,
) -> Result<(), Error> {
    if !object.layout.function_symbols.is_empty() {
        return Err(Error::Mismatch(
            "private function symbols were already declared",
        ));
    }
    if identities.is_empty() {
        return Ok(());
    }
    const PRIVATE_CALLBACK_PREFIX: &str = "__omega_callback_v";
    let initial_symbol_count = object.layout.symbols.len();
    let mut existing_callback_names = object
        .layout
        .symbols
        .iter()
        .filter(|(_, row)| row.name.starts_with(PRIVATE_CALLBACK_PREFIX))
        .map(|(_, row)| row.name.clone())
        .collect::<Vec<_>>();
    if !existing_callback_names.is_sorted() {
        existing_callback_names.sort_unstable();
    }
    for identity in identities {
        let name = crate::private_function_symbol_name(*identity).ok_or(Error::Mismatch(
            "private reference has no function identity",
        ))?;
        let collides = if name.starts_with(PRIVATE_CALLBACK_PREFIX) {
            existing_callback_names
                .binary_search_by(|existing| existing.as_ref().cmp(name.as_str()))
                .is_ok()
        } else {
            object
                .layout
                .symbols
                .iter()
                .take(initial_symbol_count)
                .any(|(_, row)| row.name.as_ref() == name)
        };
        if collides {
            return Err(Error::Mismatch("private function symbol name collision"));
        }
        let symbol = object.layout.symbols.insert(SymbolPlan {
            name: name.into(),
            kind: SymbolKind::Function,
            ..Default::default()
        });
        object.layout.function_symbols.insert(FunctionSymbolPlan {
            identity: *identity,
            symbol,
        });
    }
    Ok(())
}

pub fn records(
    addresses: &[PlacedImageAddress],
    object: &ObjectPlan,
    functions: &[impl AsRef<ObjectFunctionLocation>],
    psi: TerminalPsiIdentity,
) -> Result<Vec<RelocationRecord>, Error> {
    let private_count = addresses
        .iter()
        .filter(|row| direct_identity(row).is_some())
        .count();
    if private_count == 0 {
        return Ok(Vec::new());
    }
    let mut symbols = object
        .layout
        .function_symbols
        .iter()
        .map(|(_, row)| (row.identity.to_bytes(), row.symbol))
        .collect::<Vec<_>>();
    if !symbols.is_sorted_by_key(|(key, _)| *key) {
        symbols.sort_unstable_by_key(|(key, _)| *key);
    }
    if symbols.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(Error::Mismatch(
            "private function symbol identity is duplicated",
        ));
    }
    let functions_strictly_sorted = functions
        .windows(2)
        .all(|pair| pair[0].as_ref().machine < pair[1].as_ref().machine);
    let owners = if functions_strictly_sorted {
        None
    } else {
        let mut owners = functions
            .iter()
            .map(AsRef::as_ref)
            .map(|row| (row.machine, row.symbol))
            .collect::<Vec<_>>();
        if !owners.is_sorted_by_key(|(key, _)| *key) {
            owners.sort_unstable_by_key(|(key, _)| *key);
        }
        if owners.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(Error::Mismatch(
                "private address has duplicate caller functions",
            ));
        }
        Some(owners)
    };
    let mut records = Vec::with_capacity(private_count);
    for address in addresses {
        let Some(identity) = direct_identity(address) else {
            continue;
        };
        if !identity.is_valid() || identity.caller() != psi {
            return Err(Error::Mismatch(
                "private address changed its caller namespace",
            ));
        }
        let target = symbols
            .binary_search_by_key(&identity.to_bytes(), |(key, _)| *key)
            .ok()
            .map(|position| symbols[position].1)
            .ok_or(Error::Mismatch(
                "private address has no declared function symbol",
            ))?;
        let owner = if let Some(owners) = owners.as_deref() {
            owners
                .binary_search_by_key(&address.machine, |(key, _)| *key)
                .ok()
                .map(|position| owners[position].1)
        } else {
            // Fast path for dense 1-based `MachineId`s: probe `id - 1` before
            // falling back to binary search for sparse function tables.
            let probe = usize::try_from(address.machine.get().saturating_sub(1)).ok();
            if let Some(row) = probe
                .and_then(|index| functions.get(index))
                .map(AsRef::as_ref)
                .filter(|row| row.machine == address.machine)
            {
                Some(row.symbol)
            } else {
                functions
                    .binary_search_by_key(&address.machine, |row| row.as_ref().machine)
                    .ok()
                    .map(|position| functions[position].as_ref().symbol)
            }
        }
        .ok_or(Error::Mismatch(
            "private address has no exact observing function",
        ))?;
        if !object.layout.symbols.is_valid(target) || !object.layout.symbols.is_valid(owner) {
            return Err(Error::Mismatch(
                "private address has an invalid object symbol",
            ));
        }
        super::image_addresses::push_records(
            &mut records,
            address.fields,
            RelocationOrigin::SemanticOperation {
                function_symbol_handle: owner,
                operation_identity: address.operation.get(),
            },
            target,
            0,
        )?;
    }
    Ok(records)
}
