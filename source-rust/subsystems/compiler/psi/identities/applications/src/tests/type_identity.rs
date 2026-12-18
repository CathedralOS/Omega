// Unit tests locking type-identity framing, rejection of retired dynamic-trait
// forms, source type descriptions, and malformed-identity byte offsets.
use crate::type_identity::{
    TypeIdentityPackageOwnerVisitor, TypeIdentityVisitError, malformed_identity_offset,
    validate_source_type_description, visit_type_identity_package_owners,
};

struct PackageOwnerCounter {
    owners: usize,
}

impl TypeIdentityPackageOwnerVisitor for PackageOwnerCounter {
    fn enter(&mut self) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }
    fn leave(&mut self) {}
    fn reserve(&mut self, _: usize) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }
    fn package_owner(&mut self, _: [u8; 32]) -> Result<(), TypeIdentityVisitError> {
        self.owners += 1;
        Ok(())
    }
    fn embedded_name(&mut self, _: &str) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }
}

#[test]
fn compiler_type_name_and_complete_identity_keep_the_published_frames() {
    assert_eq!(
        crate::type_identity::compiler_type_name("u8"),
        "compiler-type(atom(u8))"
    );
    assert_eq!(
        crate::type_identity::compiler_type_identity("u8"),
        r"named(name(compiler-type\(atom\(u8\)\)))"
    );
}

#[test]
fn retired_dynamic_trait_identities_are_rejected() {
    let identity = concat!(
        r"dynamic-trait(name(nominal\(package-owner\(32:",
        "7f51c408406b55784a8d8130b3ddf511c938d99257c59be2ea74046ebc7bd4e2",
        r"\)\,path\(src::structures::structs::symbolic_struct_resolver::SymbolicStructResolverHooks\)\)),",
        "named(name(type-parameter:0)))",
    );
    let mut counter = PackageOwnerCounter { owners: 0 };
    let bare = r"dynamic-trait(name(compiler-type\(atom\(u8\)\)))";
    for retired in [identity, bare] {
        assert_eq!(
            visit_type_identity_package_owners(retired, &mut counter),
            Err(TypeIdentityVisitError::MalformedIdentity)
        );
    }
    assert_eq!(counter.owners, 0);
}

#[test]
fn generic_identity_reads_const_index_arguments() {
    let identity = concat!(
        r"generic(name(nominal\(toolchain-source-owner\(32:",
        "9ced29a4dddb319ba059ac16618d7e595ebb8d643d3a3b9f51c56245361ce613",
        r"\)\,path\(ForeignBinding\)\)),integer(50),integer(18),integer(0))",
    );
    let mut counter = PackageOwnerCounter { owners: 0 };
    visit_type_identity_package_owners(identity, &mut counter)
        .expect("const index arguments complete a generic identity");
    let mixed = concat!(
        r"generic(name(compiler-type\(atom\(u8\)\)),",
        r"named(name(type-parameter:0)),integer(3))",
    );
    visit_type_identity_package_owners(mixed, &mut counter)
        .expect("type and const arguments may share one application");
    let malformed = r"generic(name(compiler-type\(atom\(u8\)\)),conformance(x))";
    assert!(visit_type_identity_package_owners(malformed, &mut counter).is_err());
}

#[test]
fn source_type_description_reads_an_open_toolchain_application() {
    let description = concat!(
        r"generic(name(nominal\(toolchain-owner\,path\(Buffer\)\)),named(name(u32)),",
        r"const-name(nominal\(toolchain-owner\,path\(accept::N\)\)))",
    );
    assert_eq!(validate_source_type_description(description), Ok(()));
    let mut counter = PackageOwnerCounter { owners: 0 };
    assert!(visit_type_identity_package_owners(description, &mut counter).is_err());
    assert!(validate_source_type_description(&format!("{description}!")).is_err());
    let unresolved = description.replace("toolchain-owner", "unresolved-owner");
    assert!(validate_source_type_description(&unresolved).is_err());
}

#[test]
fn malformed_identity_offset_names_the_byte_the_grammar_stopped_on() {
    let readable = "ref(compiler-type(atom(u8)))";
    assert_eq!(malformed_identity_offset(readable), None);
    let trailing = format!("{readable},elided-region");
    assert_eq!(malformed_identity_offset(&trailing), Some(readable.len()));
    // The comma introduces a region operand. The ordinary reader stops at
    // the unsupported operand after consuming the separator.
    let second_operand = "ref(compiler-type(atom(u8)),elided-region)";
    assert_eq!(
        malformed_identity_offset(second_operand),
        second_operand.find("elided-region")
    );
    assert_eq!(malformed_identity_offset(""), Some(0));
    assert_eq!(malformed_identity_offset("unknown(x)"), Some(0));
    assert_eq!(malformed_identity_offset("ref(unknown(x))"), Some(4));
    let scoped = "generic(name(compiler-type\\(atom\\(u8\\)\\)),unresolved-region)";
    assert_eq!(
        malformed_identity_offset(scoped),
        Some(scoped.len() - ")".len())
    );
}
