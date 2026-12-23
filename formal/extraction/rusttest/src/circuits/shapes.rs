use ff::Field;
use midnight_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Advice, Circuit, Column, ConstraintSystem, Constraints, Error, Expression, Fixed, SecondPhase, Selector},
    poly::Rotation,
};
type F = midnight_curves::Fq;
// Verbatim from proofs/solidity-verifier/src/test.rs at the pin (see lines in helper README).
#[derive(Clone, Debug)]
struct PublicWordsCircuit {
    instances: Vec<F>,
}

impl Circuit<F> for PublicWordsCircuit {
    type Config = (Column<Advice>, Selector);
    type FloorPlanner = SimpleFloorPlanner;
    type Params = ();

    fn without_witnesses(&self) -> Self {
        Self {
            instances: vec![F::ZERO; self.instances.len()],
        }
    }

    fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
        let advice = meta.advice_column();
        let committed = meta.instance_column();
        let public = meta.instance_column();
        let selector = meta.selector();
        meta.create_gate("bind public accumulator", |meta| {
            Constraints::with_selector(
                selector,
                vec![(
                    "accumulator word",
                    meta.query_advice(advice, Rotation::cur())
                        - meta.query_instance(public, Rotation::cur())
                        - meta.query_instance(committed, Rotation::cur()),
                )],
            )
        });
        (advice, selector)
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<F>,
    ) -> Result<(), Error> {
        layouter.assign_region(
            || "public words",
            |mut region| {
                for (row, value) in self.instances.iter().enumerate() {
                    config.1.enable(&mut region, row)?;
                    region.assign_advice(
                        || "accumulator word",
                        config.0,
                        row,
                        || Value::known(*value),
                    )?;
                }
                Ok(())
            },
        )
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct ShapeFuzzSpec {
    next_rotation: bool,
    second_phase: bool,
    permutation: bool,
    lookup: bool,
    additive_selector: bool,
    complex_selector: bool,
    fixed_scale: bool,
    tag: u64,
}

#[derive(Clone, Copy, Debug)]
struct ShapeFuzzCase {
    name: &'static str,
    k: u32,
    spec: ShapeFuzzSpec,
    seed: u64,
}

#[derive(Clone, Debug)]
struct ShapeFuzzConfig {
    a: Column<Advice>,
    b: Column<Advice>,
    out: Column<Advice>,
    phase2: Option<Column<Advice>>,
    fixed_scale: Option<Column<Fixed>>,
    lookup_table: Option<Column<Fixed>>,
    selector: Selector,
}

#[derive(Clone, Debug)]
struct ShapeFuzzCircuit {
    spec: ShapeFuzzSpec,
    a: F,
    b: F,
}

impl ShapeFuzzCircuit {
    /// Deterministically construct a shape-fuzz witness.
    fn new(spec: ShapeFuzzSpec, seed: u64) -> Self {
        let a = F::from(seed.wrapping_mul(17).wrapping_add(5));
        let b = F::from(seed.wrapping_mul(29).wrapping_add(11));
        Self { spec, a, b }
    }

    /// Advice output constrained by the synthetic circuit.
    fn out(&self) -> F {
        self.a + self.b + F::from(self.spec.tag + 19)
    }

    /// Public input derived from the output and advice values.
    fn public_instance(&self) -> F {
        self.out() - self.a - self.b
    }

    /// Next-row advice value used when the shape enables rotations.
    fn next_a(&self) -> F {
        self.a + F::from(self.spec.tag + 7)
    }

    /// Second-phase advice value used when the shape enables phase two.
    fn phase2_value(&self) -> F {
        self.out() + F::from(self.spec.tag + 23)
    }
}

impl Circuit<F> for ShapeFuzzCircuit {
    /// Config columns for the generated shape-fuzz circuit.
    type Config = ShapeFuzzConfig;
    /// Simple floor planner is enough for these synthetic fixtures.
    type FloorPlanner = SimpleFloorPlanner;
    /// Shape parameters are supplied through Halo2's parameterized configure.
    type Params = ShapeFuzzSpec;

    /// Return the circuit shape without witness values.
    fn without_witnesses(&self) -> Self {
        Self {
            spec: self.spec,
            a: F::ZERO,
            b: F::ZERO,
        }
    }

    /// Return the shape parameters used during configuration.
    fn params(&self) -> Self::Params {
        self.spec
    }

    /// The non-parameterized configure path is intentionally disabled.
    fn configure(_meta: &mut ConstraintSystem<F>) -> Self::Config {
        unreachable!("ShapeFuzzCircuit is always configured with explicit params")
    }

    /// Configure a synthetic circuit with optional features toggled by `spec`.
    fn configure_with_params(meta: &mut ConstraintSystem<F>, spec: Self::Params) -> Self::Config {
        let a = meta.advice_column();
        let b = meta.advice_column();
        let out = meta.advice_column();
        let phase2 = spec.second_phase.then(|| meta.advice_column_in(SecondPhase));
        let fixed_scale = spec.fixed_scale.then(|| meta.fixed_column());
        let lookup_table = spec.lookup.then(|| meta.fixed_column());
        let committed_instance = meta.instance_column();
        let public_instance = meta.instance_column();

        if spec.permutation {
            for column in [a, b, out] {
                meta.enable_equality(column);
            }
        }

        let selector = if spec.additive_selector || spec.complex_selector || spec.lookup {
            meta.complex_selector()
        } else {
            meta.selector()
        };

        meta.create_gate("shape-fuzz arithmetic", |meta| {
            let a_cur = meta.query_advice(a, Rotation::cur());
            let b_cur = meta.query_advice(b, Rotation::cur());
            let out_cur = meta.query_advice(out, Rotation::cur());
            let committed = meta.query_instance(committed_instance, Rotation::cur());
            let public = meta.query_instance(public_instance, Rotation::cur());

            let mut balance = a_cur.clone() + b_cur + public + committed - out_cur.clone();
            if let Some(scale) = fixed_scale {
                balance = meta.query_fixed(scale, Rotation::cur()) * balance;
            }

            let mut constraints = vec![("public balance", balance)];
            if spec.next_rotation {
                constraints.push((
                    "next rotation",
                    meta.query_advice(a, Rotation::next())
                        - a_cur
                        - Expression::Constant(F::from(spec.tag + 7)),
                ));
            }
            if let Some(phase2) = phase2 {
                constraints.push((
                    "second phase",
                    meta.query_advice(phase2, Rotation::cur())
                        - out_cur
                        - Expression::Constant(F::from(spec.tag + 23)),
                ));
            }

            if spec.additive_selector {
                Constraints::with_additive_selector(selector, constraints)
            } else {
                Constraints::with_selector(selector, constraints)
            }
        });

        if let Some(table) = lookup_table {
            meta.lookup_any("shape-fuzz lookup", Some(selector), |meta| {
                vec![(
                    meta.query_advice(a, Rotation::cur()),
                    meta.query_fixed(table, Rotation::cur()),
                )]
            });
        }

        ShapeFuzzConfig {
            a,
            b,
            out,
            phase2,
            fixed_scale,
            lookup_table,
            selector,
        }
    }

    /// Assign witness rows and optional lookup/permutation/phase-two cells.
    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<F>,
    ) -> Result<(), Error> {
        layouter.assign_region(
            || "shape-fuzz witness",
            |mut region| {
                config.selector.enable(&mut region, 0)?;
                region.assign_advice(|| "a", config.a, 0, || Value::known(self.a))?;
                region.assign_advice(|| "b", config.b, 0, || Value::known(self.b))?;
                region.assign_advice(|| "out", config.out, 0, || Value::known(self.out()))?;

                if self.spec.next_rotation {
                    region.assign_advice(
                        || "a next",
                        config.a,
                        1,
                        || Value::known(self.next_a()),
                    )?;
                }
                if let Some(column) = config.phase2 {
                    region.assign_advice(
                        || "second phase value",
                        column,
                        0,
                        || Value::known(self.phase2_value()),
                    )?;
                }
                if let Some(column) = config.fixed_scale {
                    region.assign_fixed(|| "fixed scale", column, 0, || Value::known(F::ONE))?;
                }
                if let Some(column) = config.lookup_table {
                    region.assign_fixed(
                        || "lookup table value",
                        column,
                        0,
                        || Value::known(self.a),
                    )?;
                }

                if self.spec.permutation {
                    let copied = region.assign_advice(
                        || "permutation source",
                        config.a,
                        2,
                        || Value::known(self.b),
                    )?;
                    copied.copy_advice(|| "permutation target", &mut region, config.b, 3)?;
                }

                Ok(())
            },
        )
    }
}

fn supported_shape_evm_cases() -> [ShapeFuzzCase; 7] {
    [
        ShapeFuzzCase {
            name: "simple-selector current-row fixed-scale",
            k: 5,
            seed: 101,
            spec: ShapeFuzzSpec {
                fixed_scale: true,
                tag: 1,
                ..ShapeFuzzSpec::default()
            },
        },
        ShapeFuzzCase {
            name: "next-rotation permutation",
            k: 5,
            seed: 202,
            spec: ShapeFuzzSpec {
                next_rotation: true,
                permutation: true,
                tag: 2,
                ..ShapeFuzzSpec::default()
            },
        },
        ShapeFuzzCase {
            name: "second-phase lookup",
            k: 5,
            seed: 303,
            spec: ShapeFuzzSpec {
                second_phase: true,
                lookup: true,
                fixed_scale: true,
                tag: 3,
                ..ShapeFuzzSpec::default()
            },
        },
        ShapeFuzzCase {
            name: "trash-additive selector with lookup",
            k: 5,
            seed: 404,
            spec: ShapeFuzzSpec {
                next_rotation: true,
                lookup: true,
                additive_selector: true,
                fixed_scale: true,
                tag: 4,
                ..ShapeFuzzSpec::default()
            },
        },
        ShapeFuzzCase {
            name: "complex-selector second-phase permutation",
            k: 5,
            seed: 505,
            spec: ShapeFuzzSpec {
                second_phase: true,
                permutation: true,
                complex_selector: true,
                fixed_scale: true,
                tag: 5,
                ..ShapeFuzzSpec::default()
            },
        },
        ShapeFuzzCase {
            name: "additive-selector phase2 permutation",
            k: 5,
            seed: 606,
            spec: ShapeFuzzSpec {
                second_phase: true,
                permutation: true,
                additive_selector: true,
                tag: 6,
                ..ShapeFuzzSpec::default()
            },
        },
        ShapeFuzzCase {
            name: "full mixed lookup permutation shape",
            k: 5,
            seed: 707,
            spec: ShapeFuzzSpec {
                next_rotation: true,
                second_phase: true,
                permutation: true,
                lookup: true,
                complex_selector: true,
                fixed_scale: true,
                tag: 7,
                ..ShapeFuzzSpec::default()
            },
        },
    ]
}
pub fn public_words_with(instances: Vec<F>) -> impl Circuit<F, Params = ()> + Clone { PublicWordsCircuit { instances } }
pub fn public_words(n: usize) -> impl Circuit<F, Params = ()> { PublicWordsCircuit { instances: vec![F::ZERO; n] } }
pub fn shapes() -> Vec<(&'static str, u32, impl Circuit<F>)> {
    supported_shape_evm_cases().iter().map(|c| (c.name, c.k, ShapeFuzzCircuit::new(c.spec, c.seed))).collect()
}
pub fn shapes_with_instance() -> Vec<(&'static str, u32, impl Circuit<F> + Clone, F)> {
    supported_shape_evm_cases().iter().map(|c| {
        let circuit = ShapeFuzzCircuit::new(c.spec, c.seed);
        let instance = circuit.public_instance();
        (c.name, c.k, circuit, instance)
    }).collect()
}
