// Unit tests for immediate and runtime port-write dispatch to `TerminalEffectHandler`.

use super::*;
use crate::TerminalScalarValue;
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, OperationId, ServiceId, ValueId,
};
use terminal_psi::{Operation, OperationResult, RegisterAccessEvent};

#[test]
fn literal_and_runtime_operands_reach_the_supplied_port_handler() {
    #[derive(Default)]
    struct Ports(Vec<(ServiceId, u16, u8)>);
    impl TerminalEffectHandler for Ports {
        fn handle_effect(
            &mut self,
            effect: &TerminalEffect,
            memory: crate::TerminalEffectMemory<'_>,
        ) -> Result<crate::TerminalEffectResult, TerminalEffectRejection> {
            memory.require_empty()?;
            let TerminalEffect::PortWrite {
                service,
                port,
                value,
                ..
            } = *effect
            else {
                return Err(TerminalEffectRejection::new(
                    "unexpected effect in port test",
                ));
            };
            if !matches!(port, 0x20 | 0xa0) {
                return Err(TerminalEffectRejection::new("port outside modeled PIC"));
            }
            self.0.push((service, port, value));
            Ok(crate::TerminalEffectResult::Unit)
        }
    }

    let mut execution = TerminalExecution::start_with_program(
        frames::tests::empty_program(),
        &[],
        Default::default(),
        None,
        None,
    )
    .unwrap();
    let port = ValueId::new(1).unwrap();
    let byte = ValueId::new(2).unwrap();
    for (id, width, value) in [(port, 16, 0xa0), (byte, 8, 0x31)] {
        execution
            .values
            .insert(
                id,
                TerminalScalarValue::Integer {
                    scalar_type: IntegerType::new(IntegerSign::Unsigned, width).unwrap(),
                    value: IntegerValue::Unsigned(value),
                },
            )
            .unwrap();
    }
    let service = ServiceId::new(1).unwrap();
    let mut ports = Ports::default();
    let immediate = Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::PortWrite {
            service,
            port: 0x20,
            value: 0x20,
        },
    );
    let dynamic = Operation::unsuspended(
        OperationId::new(2).unwrap(),
        OperationResult::Unit,
        OperationKind::RegisterAccess {
            service: Some(service),
            event: RegisterAccessEvent::PortWrite { port, value: byte },
        },
    );
    execution
        .execute_port_write(&immediate, &mut ports)
        .unwrap();
    execution.execute_port_write(&dynamic, &mut ports).unwrap();
    assert_eq!(ports.0, [(service, 0x20, 0x20), (service, 0xa0, 0x31)]);

    execution
        .values
        .insert(
            port,
            TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 16).unwrap(),
                value: IntegerValue::Unsigned(0x40),
            },
        )
        .unwrap();
    assert!(matches!(
        execution.execute_port_write(&dynamic, &mut ports),
        Err(TerminalInterpretError::EffectRejected { .. })
    ));
    assert_eq!(ports.0.len(), 2);
    assert_eq!(execution.effects().len(), 2);

    execution
        .values
        .insert(
            byte,
            TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 16).unwrap(),
                value: IntegerValue::Unsigned(0x31),
            },
        )
        .unwrap();
    assert!(matches!(
        execution.execute_port_write(&dynamic, &mut ports),
        Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
    ));
    assert_eq!(ports.0.len(), 2);

    execution.effects.stop();
    execution
        .execute_port_write(&immediate, &mut ports)
        .unwrap();
    assert_eq!(ports.0[2], (service, 0x20, 0x20));
    assert_eq!(execution.effects().len(), 2);
    let refused = Operation::unsuspended(
        OperationId::new(3).unwrap(),
        OperationResult::Unit,
        OperationKind::PortWrite {
            service,
            port: 0x40,
            value: 0x20,
        },
    );
    assert!(matches!(
        execution.execute_port_write(&refused, &mut ports),
        Err(TerminalInterpretError::EffectRejected { .. })
    ));
    assert_eq!(ports.0.len(), 3);
    assert_eq!(execution.effects().len(), 2);
}

#[test]
fn port_write_refuses_a_value_without_recording_completion() {
    struct ReturnsValue;
    impl TerminalEffectHandler for ReturnsValue {
        fn handle_effect(
            &mut self,
            _: &TerminalEffect,
            memory: crate::TerminalEffectMemory<'_>,
        ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
            memory.require_empty()?;
            Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                value: IntegerValue::Unsigned(42),
            }))
        }
    }
    let mut execution = TerminalExecution::start_with_program(
        frames::tests::empty_program(),
        &[],
        Default::default(),
        None,
        None,
    )
    .unwrap();
    let write = Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::PortWrite {
            service: ServiceId::new(1).unwrap(),
            port: 0x20,
            value: 0x20,
        },
    );
    assert!(matches!(
        execution.execute_port_write(&write, &mut ReturnsValue),
        Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
    ));
    assert_eq!(execution.effects().len(), 0);
}
