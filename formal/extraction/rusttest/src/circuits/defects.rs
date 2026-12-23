//! Circuits that try to trigger the two suspected generator defects.
use ff::PrimeField;
use midnight_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Advice, Circuit, Column, ConstraintSystem, Constraints, Error, Expression, Selector},
    poly::Rotation,
};
type F = midnight_curves::Fq;

#[derive(Clone, Copy, Debug, Default)]
pub struct Spec {
    /// Small gates placed first (the generator emits the first four gate identities inline).
    pub leading: usize,
    /// Large gates meant to win the four native-callback slots.
    pub decoys: usize,
    /// Gates `a * c`, each with a fresh constant.
    pub fillers: usize,
    /// Final gate `a * c1 + b * c2` with two fresh constants.
    pub two_const: bool,
    /// Gate `(x0 + B x1 + .. + B^6 x6) * (x0 + B x1)`.
    pub limb: bool,
    /// If false, the limb gate is `(x0 + B x1 + .. + B^6 x6) * x0` (control).
    pub shared_prefix: bool,
}
#[derive(Clone, Copy, Debug, Default)]
pub struct Defect(pub Spec);

impl Circuit<F> for Defect {
    type Config = (Column<Advice>, Selector);
    type FloorPlanner = SimpleFloorPlanner;
    type Params = Spec;
    fn without_witnesses(&self) -> Self { *self }
    fn params(&self) -> Spec { self.0 }
    fn configure(_: &mut ConstraintSystem<F>) -> Self::Config { unreachable!() }
    fn configure_with_params(meta: &mut ConstraintSystem<F>, s: Spec) -> Self::Config {
        let x: Vec<Column<Advice>> = (0..7).map(|_| meta.advice_column()).collect();
        let committed = meta.instance_column();
        let public = meta.instance_column();
        let sel = meta.selector();
        let gate = |meta: &mut ConstraintSystem<F>, name: &'static str, f: &dyn Fn(&[Expression<F>]) -> Expression<F>| {
            meta.create_gate(name, |m| {
                let v: Vec<_> = x.iter().map(|c| m.query_advice(*c, Rotation::cur())).collect();
                Constraints::with_selector(sel, vec![(name, f(&v))])
            });
        };
        // The generator's own seven-limb coefficients, LIMB7_YUL_COEFFS (vm/mod.rs:517-524).
        let coeffs = [56u32, 112, 34, 90, 12, 68].map(|e| F::from_u128(1u128 << e));
        let b = coeffs[0];
        for i in 0..s.leading {
            gate(meta, "leading", &|v| v[i % 7].clone() * v[(i + 1) % 7].clone());
        }
        if s.limb {
            gate(meta, "limb product", &|v| {
                let mut sum = v[0].clone();
                for (xi, c) in v[1..7].iter().zip(coeffs) { sum = sum + xi.clone() * c; }
                let rhs = if s.shared_prefix { v[0].clone() + v[1].clone() * b } else { v[0].clone() };
                sum * rhs
            });
        }
        for i in 0..s.decoys {
            gate(meta, "decoy", &|v| {
                let mut e = v[i % 7].clone();
                for j in 0..40 { e = e + v[j % 7].clone() * v[(j * 3 + i + 1) % 7].clone(); }
                e
            });
        }
        for i in 0..s.fillers {
            gate(meta, "filler", &|v| v[0].clone() * F::from(1000 + i as u64));
        }
        if s.two_const {
            gate(meta, "two new constants", &|v| v[1].clone() * F::from(900_001) + v[2].clone() * F::from(900_002));
        }
        meta.create_gate("bind instances", |m| {
            let a = m.query_advice(x[0], Rotation::cur());
            let p = m.query_instance(public, Rotation::cur());
            let c = m.query_instance(committed, Rotation::cur());
            Constraints::with_selector(sel, vec![("bind", a - p - c)])
        });
        (x[0], sel)
    }
    fn synthesize(&self, c: Self::Config, mut l: impl Layouter<F>) -> Result<(), Error> {
        l.assign_region(|| "r", |mut r| {
            c.1.enable(&mut r, 0)?;
            r.assign_advice(|| "x", c.0, 0, || Value::known(F::from(0)))?;
            Ok(())
        })
    }
}
