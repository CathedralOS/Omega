// Summarizes per-function virtual register and fragment totals into `FunctionCounts` for live-range receipts.

use selected_instructions::FunctionLiveRanges;

pub use selected_analysis_facts::LiveRangeFunctionCounts as FunctionCounts;

pub(crate) fn count_function(function: &FunctionLiveRanges) -> FunctionCounts {
    FunctionCounts {
        virtual_register_count: function.virtual_registers.len(),
        virtual_fragment_count: function
            .virtual_registers
            .iter()
            .map(|row| row.fragments.len())
            .sum(),
    }
}
