// Selected conformance applications stored as receipt-free, source-handle-free
// policy records. Each application captures the full nominal declaration,
// lifetime and static argument telescopes, trait identity, and realization
// rows so package review can compare conformance selections without replaying
// compiler receipts.

mod policy;

pub use policy::{
    PackagePolicyClosedConformanceApplication, PackagePolicyConformanceConstArgument,
    PackagePolicyConformanceRow,
};
