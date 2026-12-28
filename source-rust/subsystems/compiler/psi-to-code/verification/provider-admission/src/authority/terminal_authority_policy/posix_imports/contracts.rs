// Support module defining the checked call-shape and constant-argument
// contracts for selected libSystem and glibc imports.

use calling_conventions::{
    BoundaryEntryPlan, CallSignature, CallingPolicy, terminal_layout::scalar_shape,
};
use semantic_vocabulary::{IntegerSign, IntegerValue, ScalarType, TerminalAuthorityClass, ValueId};
use terminal_authority_receipts::NormalizedForeignTerminalMechanismIdentity;
use terminal_psi::{BoundaryMachineDeclaration, BoundaryParameterKind};

#[derive(Clone, Copy)]
pub(in super::super) enum Contract {
    DescriptorFreePoll(CallingPolicy),
    OpenInternetDatagram { abi: CallingPolicy, darwin: bool },
}

impl Contract {
    pub(in super::super) fn for_import(
        import: NormalizedForeignTerminalMechanismIdentity,
    ) -> Option<Self> {
        use host_provider_inputs::capabilities::services::PosixOperation;
        let operation = PosixOperation::lookup(import.target(), import.locator_identity())?;
        let abi = CallingPolicy::native_for_target(import.target().native_realization()?);
        Some(match operation {
            PosixOperation::DescriptorFreePoll => Self::DescriptorFreePoll(abi),
            PosixOperation::OpenInternetDatagram { darwin } => {
                Self::OpenInternetDatagram { abi, darwin }
            }
        })
    }

    pub(super) fn domain(self) -> &'static [u8] {
        match self {
            Self::DescriptorFreePoll(_) => b"omega.macos.poll.zero-descriptor-count.v1\0",
            Self::OpenInternetDatagram { darwin: true, .. } => {
                b"omega.macos.socket.unconnected-internet-datagram.v1\0"
            }
            Self::OpenInternetDatagram { darwin: false, .. } => {
                b"omega.glibc.socket.unconnected-internet-datagram.v1\0"
            }
        }
    }

    pub(super) fn classes(self) -> &'static [TerminalAuthorityClass] {
        match self {
            Self::DescriptorFreePoll(_) => &[],
            Self::OpenInternetDatagram { .. } => &[TerminalAuthorityClass::HostNetworkStack],
        }
    }

    pub(super) fn admits_signature(
        self,
        declaration: &BoundaryMachineDeclaration,
        entry: &BoundaryEntryPlan,
    ) -> bool {
        let [first_param, second_param, third_param] = declaration.scalar_parameters.as_slice()
        else {
            return false;
        };
        if declaration.parameter_order != [BoundaryParameterKind::Scalar; 3]
            || !declaration.structural_parameters.is_empty()
            || declaration.completion != terminal_psi::BoundaryCompletion::NormalReturn
        {
            return false;
        }
        let integer = |ty: &ScalarType, sign, widths: &[u16]| matches!(ty, ScalarType::Integer(integer_type) if !integer_type.is_address() && integer_type.sign() == sign && integer_type.bits().is_some_and(|width| widths.contains(&width)));
        let shape = match self {
            Self::DescriptorFreePoll(_) => {
                integer(first_param, IntegerSign::Unsigned, &[64])
                    && integer(second_param, IntegerSign::Unsigned, &[32, 64])
                    && integer(third_param, IntegerSign::Signed, &[32])
                    && (declaration.result.is_unit()
                        || declaration.result.scalar() == Some(*third_param))
            }
            Self::OpenInternetDatagram { .. } => {
                integer(first_param, IntegerSign::Signed, &[32])
                    && first_param == second_param
                    && second_param == third_param
                    && declaration.result.scalar() == Some(*third_param)
            }
        };
        if !shape {
            return false;
        }
        let parameters = declaration
            .scalar_parameters
            .iter()
            .copied()
            .map(scalar_shape)
            .collect::<Result<_, _>>();
        let result = declaration.result.scalar().map(scalar_shape).transpose();
        let (Ok(parameters), Ok(result)) = (parameters, result) else {
            return false;
        };
        calling_conventions::evaluate_call_plan(
            match self {
                Self::DescriptorFreePoll(abi) => abi,
                Self::OpenInternetDatagram { abi, .. } => abi,
            },
            &CallSignature { parameters, result },
        )
        .is_ok_and(|expected| expected == entry.call)
    }

    pub(super) fn admits_arguments(
        self,
        selected: &[ValueId],
        original: &[ValueId],
        types: &[ScalarType],
        constant: impl Fn(ValueId) -> Option<(ScalarType, IntegerValue)>,
    ) -> bool {
        let ([first_arg, second_arg, third_arg], [ta, tb, tc]) = (original, types) else {
            return false;
        };
        if selected != original {
            return false;
        }
        let value = |id, ty| {
            constant(id)
                .and_then(|(actual, constant_value)| (actual == ty).then_some(constant_value))
        };
        match self {
            Self::DescriptorFreePoll(_) => {
                value(*second_arg, *tb) == Some(IntegerValue::Unsigned(0))
            }
            Self::OpenInternetDatagram { darwin, .. } => {
                // AF_INET6 is 30 on Darwin and 10 on Linux. AF_INET,
                // SOCK_DGRAM and IPPROTO_UDP share values on these targets.
                let ipv6 = if darwin { 30 } else { 10 };
                // Creating this unconnected socket supplies neither a destination nor payload.
                matches!(value(*first_arg, *ta), Some(IntegerValue::Signed(family)) if family == 2 || family == ipv6)
                    && value(*second_arg, *tb) == Some(IntegerValue::Signed(2))
                    && matches!(value(*third_arg, *tc), Some(IntegerValue::Signed(0 | 17)))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::IntegerType;

    #[test]
    fn a_wait_needs_the_zero_in_the_original_descriptor_count_argument() {
        let word = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let arguments = [
            ValueId::FIRST,
            ValueId::new(2).unwrap(),
            ValueId::new(3).unwrap(),
        ];
        let known_zero =
            |value| (value == arguments[1]).then_some((word, IntegerValue::Unsigned(0)));
        let poll = Contract::DescriptorFreePoll(CallingPolicy::DarwinAapcs64);
        assert!(poll.admits_arguments(&arguments, &arguments, &[word; 3], known_zero));
        assert!(!poll.admits_arguments(&arguments, &arguments, &[word; 3], |_| None));
        assert!(
            !poll.admits_arguments(&arguments, &arguments, &[word; 3], |value| {
                (value == arguments[0]).then_some((word, IntegerValue::Unsigned(0)))
            })
        );
        assert!(!poll.admits_arguments(
            &arguments,
            &[arguments[1], arguments[0], arguments[2]],
            &[word; 3],
            known_zero
        ));
        assert!(
            !poll.admits_arguments(&arguments, &arguments, &[word; 3], |_| {
                Some((word, IntegerValue::Unsigned(1)))
            })
        );
    }
}
