// Static research oracle for `dag-trial` verifying that single-site placement
// sizes predict joint text sizes up to 16-byte section alignment slack.
const ALIGNMENT: i64 = 16;

fn round_up(bytes: i64) -> i64 {
    -(-bytes).div_euclid(ALIGNMENT) * ALIGNMENT
}

#[derive(Clone, Copy, Debug)]
struct Measurement {
    bodies: [i64; 3], // Individual function body byte sizes for the three tracked sites.
    placed: i64,      // Combined placed byte size before final `.text` section alignment.
    text: i64,        // Final 16-byte-aligned `.text` section size.
}

struct Model {
    ordinary: Measurement,     // Baseline measurement with no sites rewritten.
    singles: [Measurement; 3], // Measurements with each single site rewritten in isolation.
    function_alignment: bool, // True when each function body rounds up to `ALIGNMENT` bytes individually.
}

impl Model {
    fn place(&self, bytes: i64) -> i64 {
        if self.function_alignment {
            round_up(bytes)
        } else {
            bytes
        }
    }

    fn predict_placement(&self, mask: usize) -> i64 {
        let mut total = self.ordinary.placed;
        for (index, single) in self.singles.iter().enumerate() {
            if mask & (1 << index) != 0 {
                total += self.place(single.bodies[index]) - self.place(self.ordinary.bodies[index]);
            }
        }
        total
    }

    fn predict_text(&self, placement: i64) -> Vec<i64> {
        let mut predictions = Vec::new();
        for slack in 0..ALIGNMENT {
            let predict =
                |placed| self.ordinary.text + round_up(placed - self.ordinary.placed - slack);
            if self
                .singles
                .iter()
                .all(|single| predict(single.placed) == single.text)
            {
                let text = predict(placement);
                if !predictions.contains(&text) {
                    predictions.push(text);
                }
            }
        }
        predictions
    }
}

#[test]
fn single_site_sizes_predict_joint_placements_and_text() {
    let fixture = include_str!("../../../tests/fixtures/graph/context/placement/measurements.csv");
    let mut lines = fixture.lines().skip(1);
    let mut additive_misses = 0;
    for case in ["dx", "da", "sx", "sa", "joint"] {
        let measurements: [Measurement; 8] = std::array::from_fn(|mask| {
            let mut fields = lines.next().unwrap().split(',');
            assert_eq!(fields.next(), Some(case));
            let mut number = || fields.next().unwrap().parse::<i64>().unwrap();
            assert_eq!(number(), mask as i64);
            let bodies = std::array::from_fn(|_| number());
            let placed = number();
            let text = number();
            assert!(number() >= text);
            assert_eq!(fields.next(), None);
            Measurement {
                bodies,
                placed,
                text,
            }
        });
        let model = Model {
            ordinary: measurements[0],
            singles: [measurements[1], measurements[2], measurements[4]],
            function_alignment: matches!(case, "dx" | "sx"),
        };
        for (mask, measured) in measurements.iter().enumerate() {
            let mut additive = model.ordinary.text;
            for (index, single) in model.singles.iter().enumerate() {
                let kept = mask & (1 << index) != 0;
                let source = if kept {
                    additive += single.text - model.ordinary.text;
                    single
                } else {
                    &model.ordinary
                };
                assert_eq!(
                    measured.bodies[index], source.bodies[index],
                    "{case}/{mask}"
                );
            }
            let predicted = model.predict_placement(mask);
            assert_eq!(predicted, measured.placed, "{case}/{mask}");
            if mask.count_ones() >= 2 {
                assert_eq!(
                    model.predict_text(predicted),
                    [measured.text],
                    "{case}/{mask}"
                );
                additive_misses += usize::from(additive != measured.text);
            }
        }
    }
    assert!(lines.next().is_none());
    assert_eq!(additive_misses, 6);
}

#[test]
fn ambiguous_or_inconsistent_alignment_never_yields_a_unique_prediction() {
    let ordinary = Measurement {
        bodies: [32; 3],
        placed: 96,
        text: 128,
    };
    let single = Measurement {
        placed: 100,
        ..ordinary
    };
    let mut model = Model {
        ordinary,
        singles: [single; 3],
        function_alignment: false,
    };
    assert_eq!(model.predict_text(104), [144, 128]);
    model.singles[0].text += 16;
    assert!(model.predict_text(104).is_empty());
}
