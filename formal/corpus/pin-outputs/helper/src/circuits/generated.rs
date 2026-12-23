//! **Generated circuits**: from a seed, a small circuit whose gates are random polynomials in a few
//! advice, fixed and instance columns at random rotations, with simple, complex and additive
//! selectors (the last ones make trash arguments) or a fixed column as the factor of a gate; lookups
//! of random input expressions into fixed tables (wide, parallel, with or without a selector); a
//! permutation over some columns with copies; a second, sometimes a third advice phase with
//! challenges. Each has a valid witness: the witness is chosen first, and every gate polynomial has
//! the form `P - out`, where `out` is an advice cell of its own that is given the value of `P`; the
//! lookup tables are filled with the values that are looked up.
//!
//! `run` writes, for each seed, what `emit` writes for a recorded circuit (both quotient modes), a
//! proof with changed copies of it and Rust's verdicts on them (`calls/<name>.json`, the form of
//! `corpus/plain-proofs`), and runs these calls again on both contracts (`direct::replay`).
//! `run_variants` does the same for the seven shapes of `shapes.rs` with one parameter changed.
//! When solc cannot compile the interpreter's verifier (seed 65), the calls are judged by the
//! direct quotient's contract; the status line says so.
//!
//! `reduce` makes a design smaller, one change at a time, as long as solc still fails on its
//! interpreter's verifier, and writes the smallest one found, also with a proof of the zero
//! witness. `probes` compiles a few hand-made shapes near it, and makes the keys of two more
//! findings with the zero witness: a fixed column that nothing reads (`probe-unused-fixed`), a
//! product with the constant zero in a gate (`probe-zero-product`); and of two controls.
//!
//! The setup is the PUBLIC TEST SETUP of the other folders: whoever has it can forge proofs.
#![allow(dead_code)]
use crate::{BASE, BOTH, Params, SEED, calls::*, conformance_json::*, direct, emit, kvk, put, srs};
use ff::Field;
use group::Group;
use halo2_solidity_verifier::*;
use midnight_curves::{Bls12, G1Projective};
use midnight_proofs::{
    circuit::{Cell, Layouter, SimpleFloorPlanner, Value},
    dev::MockProver,
    plonk::{
        Advice, Challenge, Circuit, Column, ConstraintSystem, Constraints, Error, Expression,
        FirstPhase, Fixed, Instance, SecondPhase, Selector, ThirdPhase, VirtualCells, create_proof,
        keygen_pk,
    },
    poly::{Rotation, kzg::KZGCommitmentScheme},
    transcript::{CircuitTranscript, Hashable, Transcript},
};
use num_bigint::BigUint;
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha8Rng;
use serde_json::{Value as J, json};
use sha3::Keccak256;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write,
    panic::{AssertUnwindSafe, catch_unwind},
    path::Path,
};

// ---- expressions ------------------------------------------------------------------------------

/// A polynomial of the design. `A(c, r)` is advice column `c` at rotation `r`, `X` a fixed column,
/// `I(0)` the committed and `I(1)` the public instance column (current row), `Ch` a challenge.
#[derive(Clone, Debug)]
pub enum E {
    C(F),
    A(usize, i32),
    X(usize, i32),
    I(usize),
    Ch(usize),
    Neg(Box<E>),
    Sum(Box<E>, Box<E>),
    Prod(Box<E>, Box<E>),
    Sc(Box<E>, F),
}

impl E {
    fn degree(&self) -> usize {
        match self {
            E::C(_) | E::Ch(_) => 0,
            E::A(..) | E::X(..) | E::I(_) => 1,
            E::Neg(a) | E::Sc(a, _) => a.degree(),
            E::Sum(a, b) => a.degree().max(b.degree()),
            E::Prod(a, b) => a.degree() + b.degree(),
        }
    }
    fn walk(&self, f: &mut impl FnMut(&E)) {
        f(self);
        match self {
            E::Neg(a) | E::Sc(a, _) => a.walk(f),
            E::Sum(a, b) | E::Prod(a, b) => { a.walk(f); b.walk(f) }
            _ => {}
        }
    }
    fn uses_challenge(&self) -> bool { let mut u = false; self.walk(&mut |e| if let E::Ch(_) = e { u = true }); u }
    fn leaves(&self) -> usize { let mut n = 0; self.walk(&mut |e| if matches!(e, E::C(_) | E::A(..) | E::X(..) | E::I(_) | E::Ch(_)) { n += 1 }); n }
    /// The expression of the proof system. The tree is built as it is, without the simplifications
    /// of the operators.
    fn expr(&self, m: &mut VirtualCells<'_, F>, c: &Cfg) -> Expression<F> {
        match self {
            E::C(v) => Expression::Constant(*v),
            E::A(i, r) => m.query_advice(c.adv[*i], Rotation(*r)),
            E::X(i, r) => m.query_fixed(c.fix[*i], Rotation(*r)),
            E::I(i) => m.query_instance(c.inst[*i], Rotation::cur()),
            E::Ch(i) => m.query_challenge(c.ch[*i]),
            E::Neg(a) => Expression::Negated(Box::new(a.expr(m, c))),
            E::Sum(a, b) => Expression::Sum(Box::new(a.expr(m, c)), Box::new(b.expr(m, c))),
            E::Prod(a, b) => Expression::Product(Box::new(a.expr(m, c)), Box::new(b.expr(m, c))),
            E::Sc(a, s) => Expression::Scaled(Box::new(a.expr(m, c)), *s),
        }
    }
    /// The value at row `r`.
    fn eval(&self, r: usize, w: &Wit, ch: &[F]) -> F {
        let at = |r: usize, rot: i32| -> usize {
            let x = r as i64 + rot as i64;
            assert!(x >= 0 && (x as usize) < w.u, "row {r} rotation {rot} outside the usable rows");
            x as usize
        };
        match self {
            E::C(v) => *v,
            E::A(i, rot) => w.adv[*i][at(r, *rot)],
            E::X(i, rot) => w.fixed[*i][at(r, *rot)],
            E::I(0) => F::ZERO,
            E::I(_) => w.public.get(r).copied().unwrap_or(F::ZERO),
            E::Ch(i) => ch[*i],
            E::Neg(a) => -a.eval(r, w, ch),
            E::Sum(a, b) => a.eval(r, w, ch) + b.eval(r, w, ch),
            E::Prod(a, b) => a.eval(r, w, ch) * b.eval(r, w, ch),
            E::Sc(a, s) => a.eval(r, w, ch) * s,
        }
    }
}

// ---- the shape (what `configure` sees) and the witness -----------------------------------------

/// How a gate is switched on.
#[derive(Clone, Copy, Debug)]
pub enum Gating {
    /// `selector * poly`: selector `s` (simple or complex).
    Mul(usize),
    /// A trash argument with the complex selector `s`.
    Add(usize),
    /// `fixed(rot) * poly`, without a selector: fixed column `f` is nonzero exactly where the gate
    /// must hold.
    Factor(usize, i32),
}

/// A gate polynomial `p - out(rot)`.
#[derive(Clone, Debug)]
pub struct Poly { pub p: E, pub out: usize, pub rot: i32 }

#[derive(Clone, Debug)]
pub struct Gate { pub gating: Gating, pub polys: Vec<Poly> }

/// A lookup: `inputs[width][parallel]` into the fixed columns `tables[width]`.
#[derive(Clone, Debug)]
pub struct Lookup { pub sel: Option<usize>, pub tables: Vec<usize>, pub inputs: Vec<Vec<E>> }

/// A column in the permutation argument. `I` is the public instance column.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Col { A(usize), X(usize), I }

/// What `configure` builds.
#[derive(Clone, Debug, Default)]
pub struct Shape {
    /// The phase of each advice column.
    pub adv_phase: Vec<u8>,
    pub n_fixed: usize,
    /// For each challenge, the phase after which it is usable.
    pub ch_after: Vec<u8>,
    /// For each selector: simple (`true`) or complex.
    pub sels: Vec<bool>,
    pub gates: Vec<Gate>,
    pub lookups: Vec<Lookup>,
    pub equality: Vec<Col>,
}

/// The witness and the fixed values, on the usable rows `0..u`.
#[derive(Clone, Debug, Default)]
pub struct Wit {
    pub u: usize,
    pub fixed: Vec<Vec<F>>,
    pub adv: Vec<Vec<F>>,
    /// Cells whose value depends on a challenge: (advice column, row, gate, polynomial).
    pub late: Vec<(usize, usize, usize, usize)>,
    pub sel_rows: Vec<Vec<usize>>,
    pub copies: Vec<((Col, usize), (Col, usize))>,
    pub public: Vec<F>,
}

#[derive(Clone, Debug)]
pub struct Cfg { adv: Vec<Column<Advice>>, fix: Vec<Column<Fixed>>, inst: [Column<Instance>; 2], ch: Vec<Challenge>, sel: Vec<Selector> }

#[derive(Clone, Debug)]
pub struct GenCircuit { pub shape: Shape, pub w: Wit }

impl Circuit<F> for GenCircuit {
    type Config = Cfg;
    type FloorPlanner = SimpleFloorPlanner;
    type Params = Shape;

    fn without_witnesses(&self) -> Self { self.clone() }
    fn params(&self) -> Shape { self.shape.clone() }
    fn configure(_meta: &mut ConstraintSystem<F>) -> Cfg { unreachable!("configured with params") }

    fn configure_with_params(meta: &mut ConstraintSystem<F>, s: Shape) -> Cfg {
        // the proof system wants the columns of a phase after one of the phase before: they are
        // allocated by phase, and `adv[i]` is the column of the design's advice column `i`
        let mut adv: Vec<Option<Column<Advice>>> = vec![None; s.adv_phase.len()];
        for i in order_by_phase(&s.adv_phase) {
            adv[i] = Some(match s.adv_phase[i] {
                0 => meta.advice_column(),
                1 => meta.advice_column_in(SecondPhase),
                _ => meta.advice_column_in(ThirdPhase),
            });
        }
        let adv: Vec<_> = adv.into_iter().map(|c| c.unwrap()).collect();
        let fix: Vec<_> = (0..s.n_fixed).map(|_| meta.fixed_column()).collect();
        let inst = [meta.instance_column(), meta.instance_column()];
        let ch: Vec<_> = s.ch_after.iter().map(|p| match p {
            0 => meta.challenge_usable_after(FirstPhase),
            _ => meta.challenge_usable_after(SecondPhase),
        }).collect();
        let sel: Vec<_> = s.sels.iter().map(|simple| if *simple { meta.selector() } else { meta.complex_selector() }).collect();
        let c = Cfg { adv, fix, inst, ch, sel };
        for e in &s.equality {
            match e {
                Col::A(i) => meta.enable_equality(c.adv[*i]),
                Col::X(i) => meta.enable_equality(c.fix[*i]),
                Col::I => meta.enable_equality(c.inst[1]),
            }
        }
        for (gi, g) in s.gates.iter().enumerate() {
            let name: &'static str = Box::leak(format!("generated gate {gi}").into_boxed_str());
            let c2 = c.clone();
            let g = g.clone();
            meta.create_gate(name, move |m| {
                let polys: Vec<(String, Expression<F>)> = g.polys.iter().enumerate().map(|(pi, p)| {
                    let out = m.query_advice(c2.adv[p.out], Rotation(p.rot));
                    (format!("poly {pi}"), Expression::Sum(Box::new(p.p.expr(m, &c2)), Box::new(Expression::Negated(Box::new(out)))))
                }).collect();
                match g.gating {
                    Gating::Mul(s) => Constraints::with_selector(c2.sel[s], polys),
                    Gating::Add(s) => Constraints::with_additive_selector(c2.sel[s], polys),
                    Gating::Factor(f, rot) => {
                        let q = m.query_fixed(c2.fix[f], Rotation(rot));
                        Constraints::without_selector(polys.into_iter().map(|(n, p)| (n, Expression::Product(Box::new(q.clone()), Box::new(p)))).collect())
                    }
                }
            });
        }
        for (li, l) in s.lookups.iter().enumerate() {
            let c2 = c.clone();
            meta.batch_lookup_any(format!("generated lookup {li}"), l.sel.map(|s| c.sel[s]), |m| {
                l.inputs.iter().zip(&l.tables).map(|(ins, t)| {
                    (ins.iter().map(|e| e.expr(m, &c2)).collect(), m.query_fixed(c2.fix[*t], Rotation::cur()))
                }).collect()
            });
        }
        c
    }

    fn synthesize(&self, c: Cfg, mut layouter: impl Layouter<F>) -> Result<(), Error> {
        let w = &self.w;
        // the challenges known before each phase (the others are 0 there; no polynomial reads them)
        let chs: Vec<Value<Vec<F>>> = (0..3u8).map(|ph| c.ch.iter().enumerate().fold(Value::known(Vec::<F>::new()), |a, (i, x)| {
            if self.shape.ch_after[i] < ph { a.zip(layouter.get_challenge(*x)).map(|(mut a, b)| { a.push(b); a }) } else { a.map(|mut a| { a.push(F::ZERO); a }) }
        })).collect();
        let late: BTreeMap<(usize, usize), (usize, usize)> = w.late.iter().map(|(a, r, g, p)| ((*a, *r), (*g, *p))).collect();
        let inst_copies = layouter.assign_region(|| "generated", |mut region| {
            for (s, rows) in w.sel_rows.iter().enumerate() {
                for r in rows { c.sel[s].enable(&mut region, *r)? }
            }
            let mut cells: BTreeMap<(Col, usize), Cell> = BTreeMap::new();
            for (f, col) in w.fixed.iter().enumerate() {
                for (r, v) in col.iter().enumerate() {
                    let v = *v;
                    let a = region.assign_fixed(|| "f", c.fix[f], r, || Value::known(v))?;
                    cells.insert((Col::X(f), r), a.cell());
                }
            }
            for (i, col) in w.adv.iter().enumerate() {
                for (r, v) in col.iter().enumerate() {
                    let v = match late.get(&(i, r)) {
                        None => Value::known(*v),
                        Some((g, p)) => {
                            let poly = &self.shape.gates[*g].polys[*p];
                            let row = (r as i64 - poly.rot as i64) as usize;
                            chs[self.shape.adv_phase[i] as usize].clone().map(|ch| poly.p.eval(row, w, &ch))
                        }
                    };
                    let a = region.assign_advice(|| "a", c.adv[i], r, || v)?;
                    cells.insert((Col::A(i), r), a.cell());
                }
            }
            let mut to_instance = vec![];
            for (a, b) in &w.copies {
                match (a, b) {
                    ((Col::I, ri), x) | (x, (Col::I, ri)) => to_instance.push((cells[x], *ri)),
                    _ => region.constrain_equal(cells[a], cells[b])?,
                }
            }
            Ok(to_instance)
        })?;
        for (cell, row) in inst_copies { layouter.constrain_instance(cell, c.inst[1], row)? }
        Ok(())
    }
}

/// The design's advice columns in the order in which they are allocated: by phase, then by index.
/// The column of the proof system for the design's column `order[j]` has index `j`.
pub fn order_by_phase(phases: &[u8]) -> Vec<usize> {
    let mut o: Vec<usize> = (0..phases.len()).collect();
    o.sort_by_key(|i| (phases[*i], *i));
    o
}

// ---- the random design ------------------------------------------------------------------------

/// A designed circuit.
pub struct Design { pub seed: u64, pub k: u32, pub circuit: GenCircuit, pub notes: Vec<String> }

fn pick<T: Copy>(rng: &mut ChaCha8Rng, w: &[(T, u32)]) -> T {
    let t: u32 = w.iter().map(|x| x.1).sum();
    let mut x = rng.gen_range(0..t);
    for (v, p) in w { if x < *p { return *v } x -= p }
    unreachable!()
}
fn coeff(rng: &mut ChaCha8Rng) -> F {
    match rng.gen_range(0..100) {
        0..=29 => F::ONE,
        30..=44 => -F::ONE,
        45..=74 => F::from(rng.gen_range(2..20u64)),
        75..=84 => -F::from(rng.gen_range(2..300u64)),
        85..=86 => F::ZERO,
        _ => F::random(&mut *rng),
    }
}
fn value(rng: &mut ChaCha8Rng) -> F {
    if rng.gen_bool(0.7) { F::from(rng.gen_range(0..1000u64)) } else { F::random(&mut *rng) }
}

/// What a polynomial may read.
struct Leaves { adv: Vec<usize>, fixed: Vec<(usize, i32)>, ch: Vec<usize>, inst: bool, rots: Vec<(i32, u32)>, cur_only: bool }

impl Leaves {
    fn leaf(&self, rng: &mut ChaCha8Rng, deg0: bool) -> E {
        if deg0 {
            return if !self.ch.is_empty() && rng.gen_bool(0.4) { E::Ch(self.ch[rng.gen_range(0..self.ch.len())]) } else { E::C(coeff(rng)) };
        }
        let mut w = vec![(0, 60)];
        if !self.fixed.is_empty() { w.push((1, 18)) }
        if self.inst { w.push((2, 10)) }
        if !self.ch.is_empty() { w.push((3, 6)) }
        w.push((4, 6));
        match pick(rng, &w) {
            0 if !self.adv.is_empty() => {
                let r = if self.cur_only { 0 } else { pick(rng, &self.rots) };
                E::A(self.adv[rng.gen_range(0..self.adv.len())], r)
            }
            1 => { let (f, r) = self.fixed[rng.gen_range(0..self.fixed.len())]; E::X(f, r) }
            2 => E::I(if rng.gen_bool(0.25) { 0 } else { 1 }),
            3 => E::Ch(self.ch[rng.gen_range(0..self.ch.len())]),
            _ => E::C(coeff(rng)),
        }
    }
    /// A product of `d` leaves of degree 1, sometimes with repeats (powers).
    fn mono(&self, rng: &mut ChaCha8Rng, d: usize) -> E {
        if d == 0 { return self.leaf(rng, true) }
        let first = self.leaf_deg1(rng);
        let mut e = first.clone();
        for _ in 1..d {
            let l = if rng.gen_bool(0.3) { first.clone() } else { self.leaf_deg1(rng) };
            e = E::Prod(Box::new(e), Box::new(l));
        }
        e
    }
    fn leaf_deg1(&self, rng: &mut ChaCha8Rng) -> E {
        loop { let l = self.leaf(rng, false); if l.degree() == 1 { return l } }
    }
    /// A random tree of degree at most `d`.
    fn tree(&self, rng: &mut ChaCha8Rng, d: usize, depth: u32) -> E {
        if depth == 0 || rng.gen_bool(0.2) {
            return if d == 0 { self.leaf(rng, true) } else { self.leaf(rng, false) };
        }
        match rng.gen_range(0..10) {
            0..=2 => E::Sum(Box::new(self.tree(rng, d, depth - 1)), Box::new(self.tree(rng, d, depth - 1))),
            3..=5 if d >= 2 => { let a = rng.gen_range(1..d); E::Prod(Box::new(self.tree(rng, a, depth - 1)), Box::new(self.tree(rng, d - a, depth - 1))) }
            6 => E::Neg(Box::new(self.tree(rng, d, depth - 1))),
            7 => E::Sc(Box::new(self.tree(rng, d, depth - 1)), coeff(rng)),
            8 if d >= 2 => self.mono(rng, d),
            _ => E::Prod(Box::new(self.leaf(rng, true)), Box::new(self.tree(rng, d, depth - 1))),
        }
    }
    /// A random polynomial of degree at most `d` (exactly `d` in the monomial form).
    fn poly(&self, rng: &mut ChaCha8Rng, d: usize) -> E {
        if rng.gen_bool(0.55) {
            let terms = rng.gen_range(1..=4);
            let mut e: Option<E> = None;
            for t in 0..terms {
                let dt = if t == 0 { d } else { rng.gen_range(0..=d) };
                let m = self.mono(rng, dt);
                let m = match rng.gen_range(0..4) { 0 => m, 1 => E::Sc(Box::new(m), coeff(rng)), 2 => E::Prod(Box::new(E::C(coeff(rng))), Box::new(m)), _ => E::Neg(Box::new(m)) };
                e = Some(match e { None => m, Some(e) => E::Sum(Box::new(e), Box::new(m)) });
            }
            let e = e.unwrap();
            if rng.gen_bool(0.4) { E::Sum(Box::new(e), Box::new(E::C(coeff(rng)))) } else { e }
        } else {
            let depth = rng.gen_range(2..=4);
            let e = self.tree(rng, d, depth);
            if e.leaves() > 24 { self.mono(rng, d) } else { e }
        }
    }
}

/// The design of seed `seed`.
pub fn design(seed: u64) -> Design {
    let mut rng = ChaCha8Rng::seed_from_u64(0x6e6e_7261_0000 ^ seed);
    let mut notes = vec![];
    let n_ph: u8 = pick(&mut rng, &[(1, 50), (2, 40), (3, 10)]);
    let mut s = Shape::default();
    // free advice columns of each phase
    let mut free: Vec<Vec<usize>> = vec![];
    let mut need_out: Vec<u8> = vec![];
    for ph in 0..n_ph {
        let n = if ph == 0 { rng.gen_range(1..=4) } else { pick(&mut rng, &[(0, 30), (1, 50), (2, 20)]) };
        if n == 0 { need_out.push(ph) }
        free.push((0..n).map(|_| { s.adv_phase.push(ph); s.adv_phase.len() - 1 }).collect());
    }
    for ph in 0..n_ph.saturating_sub(1) {
        let n = pick(&mut rng, &[(0, 15), (1, 60), (2, 25)]);
        for _ in 0..n { s.ch_after.push(ph) }
    }
    // challenges usable before phase `ph`
    let ch_before = |s: &Shape, ph: u8| -> Vec<usize> { (0..s.ch_after.len()).filter(|i| s.ch_after[*i] < ph).collect() };
    let rots: Vec<(i32, u32)> = if rng.gen_bool(0.15) { vec![(0, 45), (1, 20), (-1, 20), (2, 8), (-2, 7)] } else { vec![(0, 50), (1, 25), (-1, 25)] };
    // fixed columns read by the gates, each at one rotation (two rotations make finding A5)
    let n_gf = pick(&mut rng, &[(0, 25), (1, 35), (2, 25), (3, 15)]);
    let mut gate_fixed: Vec<(usize, i32)> = (0..n_gf).map(|i| (i, pick(&mut rng, &[(0, 55), (1, 20), (-1, 20), (2, 5)]))).collect();
    s.n_fixed = n_gf;
    let a5 = n_gf > 0 && rng.gen_bool(0.05);
    if a5 {
        let (f, r) = gate_fixed[0];
        gate_fixed.push((f, if r == 0 { 1 } else { 0 }));
        notes.push(format!("fixed column {f} is read at two rotations (finding A5)"));
    }
    let ni: usize = pick(&mut rng, &[(0, 8), (1, 30), (2, 20), (3, 15), (5, 12), (8, 10), (17, 5)]);
    let d_max: usize = pick(&mut rng, &[(1, 8), (2, 25), (3, 25), (4, 15), (5, 10), (6, 6), (7, 6), (8, 5)]);
    // gates
    let n_g = pick(&mut rng, &[(1, 30), (2, 35), (3, 25), (4, 10)]);
    let mut complex: Vec<usize> = vec![];
    let mut simple: Vec<usize> = vec![];
    for _ in 0..n_g {
        let kind = pick(&mut rng, &[(0, 30), (1, 20), (2, 25), (3, 25)]);
        let gating = match kind {
            0 | 1 | 2 => {
                let want_simple = kind == 0;
                let pool = if want_simple { &simple } else { &complex };
                let sel = if !pool.is_empty() && rng.gen_bool(0.2) { pool[rng.gen_range(0..pool.len())] } else {
                    s.sels.push(want_simple);
                    let i = s.sels.len() - 1;
                    if want_simple { simple.push(i) } else { complex.push(i) }
                    i
                };
                if kind == 2 { Gating::Add(sel) } else { Gating::Mul(sel) }
            }
            _ => { s.n_fixed += 1; Gating::Factor(s.n_fixed - 1, pick(&mut rng, &[(0, 60), (1, 20), (-1, 20)])) }
        };
        let n_p = pick(&mut rng, &[(1, 55), (2, 30), (3, 15)]);
        let mut polys = vec![];
        for _ in 0..n_p {
            let ph = if let Some(p) = need_out.pop() { p } else if n_ph == 1 { 0 } else {
                pick(&mut rng, &[(0u8, 60), (1, 30), (2, 10)].iter().copied().filter(|x| x.0 < n_ph).collect::<Vec<_>>())
            };
            let leaves = Leaves {
                adv: free.iter().take(ph as usize + 1).flatten().copied().collect(),
                fixed: gate_fixed.clone(),
                ch: ch_before(&s, ph),
                inst: true,
                rots: rots.clone(),
                cur_only: false,
            };
            let d = rng.gen_range(1..=d_max);
            let p = leaves.poly(&mut rng, d);
            s.adv_phase.push(ph);
            let out = s.adv_phase.len() - 1;
            let rot = pick(&mut rng, &[(0, 80), (1, 10), (-1, 10)]);
            polys.push(Poly { p, out, rot });
        }
        s.gates.push(Gate { gating, polys });
    }
    for ph in need_out { free[ph as usize].push({ s.adv_phase.push(ph); s.adv_phase.len() - 1 }) }
    let outs: Vec<usize> = s.gates.iter().flat_map(|g| g.polys.iter().map(|p| p.out)).collect();
    // lookups
    let n_l = pick(&mut rng, &[(0, 40), (1, 35), (2, 18), (3, 7)]);
    let phase0: Vec<usize> = (0..s.adv_phase.len()).filter(|i| s.adv_phase[*i] == 0).collect();
    for _ in 0..n_l {
        let kind = pick(&mut rng, &[(0, 20), (1, 45), (2, 35)]);
        let sel = match kind {
            0 => None,
            2 if !complex.is_empty() => Some(complex[rng.gen_range(0..complex.len())]),
            _ => { s.sels.push(false); complex.push(s.sels.len() - 1); Some(s.sels.len() - 1) }
        };
        let width = pick(&mut rng, &[(1, 60), (2, 30), (3, 10)]);
        let par = if sel.is_none() { 1 } else { pick(&mut rng, &[(1, 55), (2, 25), (3, 12), (5, 8)]) };
        let cur_only = sel.is_none();
        let leaves = Leaves {
            adv: phase0.clone(),
            fixed: gate_fixed.iter().copied().filter(|x| !cur_only || x.1 == 0).collect(),
            ch: vec![],
            inst: true,
            rots: rots.clone(),
            cur_only,
        };
        let deg = pick(&mut rng, &[(1, 80), (2, 20)]);
        let inputs: Vec<Vec<E>> = (0..width).map(|_| (0..par).map(|_| {
            if deg == 1 && rng.gen_bool(0.6) { leaves.leaf_deg1(&mut rng) } else { leaves.poly(&mut rng, deg) }
        }).collect()).collect();
        let tables = (0..width).map(|_| { s.n_fixed += 1; s.n_fixed - 1 }).collect();
        s.lookups.push(Lookup { sel, tables, inputs });
    }
    // every advice and gate fixed column is read somewhere
    let mut read = BTreeSet::new();
    let mut readx = BTreeSet::new();
    let mut mark = |e: &E| e.walk(&mut |x| match x { E::A(i, _) => { read.insert(*i); } E::X(i, _) => { readx.insert(*i); } _ => {} });
    for g in &s.gates { for p in &g.polys { mark(&p.p); mark(&E::A(p.out, 0)); } }
    for l in &s.lookups { for ins in &l.inputs { for e in ins { mark(e) } } }
    // permutation
    let mut copyable: Vec<Col> = vec![];
    if rng.gen_bool(0.55) {
        let mut cand: Vec<Col> = free.iter().flatten().map(|i| Col::A(*i)).collect();
        cand.extend(outs.iter().map(|i| Col::A(*i)));
        cand.extend(gate_fixed.iter().filter(|x| x.1 == 0 && !(a5 && x.0 == gate_fixed[0].0)).map(|x| Col::X(x.0)));
        if ni > 0 { cand.push(Col::I) }
        let m = rng.gen_range(1..=6.min(cand.len()));
        let mut chosen = BTreeSet::new();
        while chosen.len() < m { chosen.insert(cand[rng.gen_range(0..cand.len())]); }
        s.equality = chosen.into_iter().collect();
        copyable = s.equality.iter().copied().filter(|c| match c { Col::A(i) => free[0].contains(i), _ => true }).collect();
    }
    for i in 0..s.adv_phase.len() {
        if !read.contains(&i) && !s.equality.contains(&Col::A(i)) {
            // add the column, at the current row, to a polynomial whose output is in its phase or later
            let ph = s.adv_phase[i];
            let mut done = false;
            for g in s.gates.iter_mut() { for p in g.polys.iter_mut() {
                if !done && s.adv_phase[p.out] >= ph { p.p = E::Sum(Box::new(p.p.clone()), Box::new(E::A(i, 0))); done = true }
            }}
            if !done { s.equality.push(Col::A(i)) }
        }
    }
    for (f, r) in gate_fixed.clone() {
        if !readx.contains(&f) && !s.equality.contains(&Col::X(f)) {
            let p = &mut s.gates[0].polys[0];
            p.p = E::Sum(Box::new(p.p.clone()), Box::new(E::X(f, r)));
            readx.insert(f);
        }
    }
    // the domain: enough usable rows
    let mut cs = ConstraintSystem::<F>::default();
    let _ = GenCircuit::configure_with_params(&mut cs, s.clone());
    let b = cs.blinding_factors();
    let margin = {
        let mut m = 0i32;
        for g in &s.gates { for p in &g.polys { m = m.max(p.rot.abs()); p.p.walk(&mut |e| if let E::A(_, r) | E::X(_, r) = e { m = m.max(r.abs()) }) }
            if let Gating::Factor(_, r) = g.gating { m = m.max(r.abs()) } }
        for l in &s.lookups { for ins in &l.inputs { for e in ins { e.walk(&mut |e| if let E::A(_, r) | E::X(_, r) = e { m = m.max(r.abs()) }) } } }
        m as usize
    };
    let u_min = (ni + 1).max(2 * margin + 8);
    let mut k: u32 = rng.gen_range(4..=8);
    while (1usize << k) < b + 1 + u_min { k += 1 }
    let u = (1usize << k) - b - 1;
    // the witness
    let mut w = Wit { u, ..Default::default() };
    w.public = (0..ni).map(|_| value(&mut rng)).collect();
    w.fixed = vec![vec![F::ZERO; u]; s.n_fixed];
    for (f, _) in &gate_fixed { for r in 0..u { w.fixed[*f][r] = value(&mut rng) } }
    w.adv = (0..s.adv_phase.len()).map(|_| (0..u).map(|_| value(&mut rng)).collect()).collect();
    let lo = margin;
    let hi = u - 1 - margin; // inclusive
    let rows_of = |rng: &mut ChaCha8Rng, max: usize| -> Vec<usize> {
        let n = rng.gen_range(1..=max.max(1).min(6).min(hi - lo + 1));
        let mut set = BTreeSet::new();
        while set.len() < n { set.insert(rng.gen_range(lo..=hi)); }
        set.into_iter().collect()
    };
    // the largest number of rows for each selector, so that the lookup tables fit
    let mut cap = vec![6usize; s.sels.len()];
    for l in &s.lookups { if let Some(sl) = l.sel { cap[sl] = cap[sl].min(u / l.inputs[0].len()) } }
    w.sel_rows = (0..s.sels.len()).map(|i| rows_of(&mut rng, cap[i])).collect();
    let mut gate_rows: Vec<Vec<usize>> = vec![];
    for g in &s.gates {
        match g.gating {
            Gating::Mul(sl) | Gating::Add(sl) => gate_rows.push(w.sel_rows[sl].clone()),
            Gating::Factor(f, rot) => {
                let rows = rows_of(&mut rng, 6);
                for r in &rows { w.fixed[f][(*r as i64 + rot as i64) as usize] = loop { let v = value(&mut rng); if v != F::ZERO { break v } } }
                gate_rows.push(rows);
            }
        }
    }
    // copies: the target is a free advice cell of the first phase that is used once
    if copyable.len() >= 1 {
        let targets: Vec<usize> = copyable.iter().filter_map(|c| if let Col::A(i) = c { Some(*i) } else { None }).collect();
        if !targets.is_empty() {
            let mut used = BTreeSet::new();
            // a source must keep its value: not a cell that a gate's output or a table writes later,
            // and not the target of another copy (seeds 202, 231, 290 and 301 had such copies)
            let mut written: BTreeSet<(Col, usize)> = BTreeSet::new();
            for (gi, g) in s.gates.iter().enumerate() { for p in &g.polys { for r in &gate_rows[gi] {
                written.insert((Col::A(p.out), (*r as i64 + p.rot as i64) as usize));
            }}}
            for l in &s.lookups { for t in &l.tables { for r in 0..u { written.insert((Col::X(*t), r)); } } }
            let mut sources = BTreeSet::new();
            for _ in 0..rng.gen_range(0..=5) {
                let src_col = copyable[rng.gen_range(0..copyable.len())];
                let src_row = if src_col == Col::I { rng.gen_range(0..ni) } else { rng.gen_range(0..u) };
                let dst = (Col::A(targets[rng.gen_range(0..targets.len())]), rng.gen_range(0..u));
                if dst == (src_col, src_row) || used.contains(&dst) || used.contains(&(src_col, src_row)) { continue }
                if written.contains(&(src_col, src_row)) || sources.contains(&dst) { continue }
                sources.insert((src_col, src_row));
                used.insert(dst);
                let v = match src_col { Col::A(i) => w.adv[i][src_row], Col::X(i) => w.fixed[i][src_row], Col::I => w.public[src_row] };
                if let Col::A(i) = dst.0 { w.adv[i][dst.1] = v }
                w.copies.push(((src_col, src_row), dst));
            }
        }
    }
    // the outputs of the gates
    for (gi, g) in s.gates.iter().enumerate() {
        for (pi, p) in g.polys.iter().enumerate() {
            for r in &gate_rows[gi] {
                let at = (*r as i64 + p.rot as i64) as usize;
                if p.p.uses_challenge() { w.late.push((p.out, at, gi, pi)) } else { w.adv[p.out][at] = p.p.eval(*r, &w, &[]) }
            }
        }
    }
    // the tables
    for l in &s.lookups {
        let rows: Vec<usize> = match l.sel { Some(sl) => w.sel_rows[sl].clone(), None => (0..u).collect() };
        let mut tuples: Vec<Vec<F>> = vec![];
        for r in rows { for j in 0..l.inputs[0].len() {
            let t: Vec<F> = l.inputs.iter().map(|ins| ins[j].eval(r, &w, &[])).collect();
            if !tuples.contains(&t) { tuples.push(t) }
        }}
        assert!(tuples.len() <= u, "seed {seed}: a table of {} rows for {} usable rows", tuples.len(), u);
        for (i, t) in tuples.iter().enumerate() { for (c, v) in t.iter().enumerate() { w.fixed[l.tables[c]][i] = *v } }
    }
    notes.push(format!("blinding factors {b}, usable rows {u}, margin {margin}, cs degree {}", cs.degree()));
    Design { seed, k, circuit: GenCircuit { shape: s, w }, notes }
}

impl Design {
    pub fn name(&self) -> String {
        let s = &self.circuit.shape;
        let mut cs = ConstraintSystem::<F>::default();
        let _ = GenCircuit::configure_with_params(&mut cs, s.clone());
        let phases = s.adv_phase.iter().max().unwrap() + 1;
        format!("gen-{:03}-k{}-d{}-ph{}-g{}-l{}-t{}-p{}", self.seed, self.k, cs.degree(), phases, cs.gates().len(),
            s.lookups.len(), cs.trashcans().len(), s.equality.len())
    }
    pub fn about(&self) -> String {
        let s = &self.circuit.shape;
        let mut t = format!("seed {}\nk {}\nnotes {:?}\npublic inputs {}\nadvice phases {:?} (aN below is advice column N of this list; in vk.json and cs.json it has the index of N in {:?})\nfixed columns {}\nchallenges after phases {:?}\nselectors (simple?) {:?}\nequality {:?}\ncopies {:?}\nselector rows {:?}\n",
            self.seed, self.k, self.notes, self.circuit.w.public.len(), s.adv_phase, order_by_phase(&s.adv_phase), s.n_fixed, s.ch_after, s.sels, s.equality, self.circuit.w.copies, self.circuit.w.sel_rows);
        for (i, g) in s.gates.iter().enumerate() {
            t += &format!("gate {i}: {:?}\n", g.gating);
            for p in &g.polys { t += &format!("  out {} at {}: degree {}, {}\n", p.out, p.rot, p.p.degree(), show(&p.p)) }
        }
        for (i, l) in s.lookups.iter().enumerate() {
            t += &format!("lookup {i}: selector {:?}, tables {:?}\n", l.sel, l.tables);
            for ins in &l.inputs { t += &format!("  {}\n", ins.iter().map(show).collect::<Vec<_>>().join(" | ")) }
        }
        t
    }
}

fn show(e: &E) -> String {
    let c = |v: &F| { let h = be_hex(v); let n = BigUint::parse_bytes(h.as_bytes(), 16).unwrap(); if n.bits() < 20 { n.to_string() } else { let m = BigUint::parse_bytes(be_hex(&-*v).as_bytes(), 16).unwrap(); if m.bits() < 20 { format!("-{m}") } else { format!("0x{}..", &h[..8]) } } };
    match e {
        E::C(v) => c(v),
        E::A(i, r) => format!("a{i}[{r}]"),
        E::X(i, r) => format!("f{i}[{r}]"),
        E::I(i) => format!("i{i}"),
        E::Ch(i) => format!("ch{i}"),
        E::Neg(a) => format!("-({})", show(a)),
        E::Sum(a, b) => format!("({} + {})", show(a), show(b)),
        E::Prod(a, b) => format!("{}*{}", show(a), show(b)),
        E::Sc(a, s) => format!("({})*{}", show(a), c(s)),
    }
}

// ---- calls ------------------------------------------------------------------------------------

/// The changes of `Judge::tampered`, also for a key without public inputs (where `tampered` would
/// change a word after the calldata).
fn tampered(j: &mut Judge, base: &str, cd: &[u8], step: usize) -> Vec<J> {
    if j.ni > 0 { return j.tampered(base, cd, 0, step) }
    let r = BigUint::from_bytes_be(&hex::decode(be_hex(&-F::ONE)).unwrap()) + 1u8;
    let plus = |cd: &[u8], at: usize, n: &BigUint| {
        let v = (BigUint::from_bytes_be(&cd[at..at + 32]) + n).to_bytes_be();
        let mut out = cd.to_vec();
        out[at..at + 32].fill(0);
        out[at + 32 - v.len()..at + 32].copy_from_slice(&v);
        out
    };
    let one = BigUint::from(1u8);
    let at = offsets(&j.kinds);
    let mut todo: Vec<(String, Vec<u8>)> = vec![];
    for (i, (o, k)) in at.iter().enumerate().step_by(step) {
        todo.push(match k {
            Slot::Fr => (format!("place {i}, a scalar, plus 1"), plus(cd, *o, &one)),
            Slot::G1 => {
                let p = -g1(&cd[*o..*o + 128]).unwrap();
                let mut out = cd.to_vec();
                out[*o..*o + 128].copy_from_slice(&<G1Projective as Hashable<Keccak256>>::to_input(&p));
                (format!("place {i}, a point, negated"), out)
            }
        });
    }
    let first = |k: Slot| at.iter().find(|e| e.1 == k).unwrap().0;
    let last = |k: Slot| at.iter().rev().find(|e| e.1 == k).unwrap().0;
    todo.push(("the first scalar plus r".into(), plus(cd, first(Slot::Fr), &r)));
    todo.push(("the first point, y plus 1".into(), plus(cd, first(Slot::G1) + 96, &one)));
    todo.push(("the last point, y plus 1".into(), plus(cd, last(Slot::G1) + 96, &one)));
    let mut zero = cd.to_vec();
    zero[last(Slot::G1)..][..128].fill(0);
    todo.push(("the last point, the identity".into(), zero));
    todo.push(("another selector".into(), { let mut c = cd.to_vec(); c[3] ^= 1; c }));
    todo.push(("one word more".into(), [cd, &[0; 32]].concat()));
    todo.push(("one word less".into(), cd[..cd.len() - 32].to_vec()));
    todo.into_iter().map(|(n, c)| j.call(&format!("{base}; {n}"), c, Some((base, cd)))).collect()
}

/// The calls of one key: the proof and changed copies, with Rust's verdicts. Returns the verdicts
/// of the valid call, the number of calls, and whether the contract is the direct quotient's: that
/// is when solc cannot compile the interpreter's verifier (seed 65).
fn calls(out: &Path, name: &str, p: &Params, vk: &Vk, inst: &[F], proof: &[u8], step: usize) -> (String, String, usize, bool) {
    let g = SolidityGenerator::new(p, vk, GeneratorConfig::new(inst.len(), 1));
    let packed = match g.repack_proof(proof) {
        Ok(packed) => packed,
        Err(e) => panic!("the generator cannot repack the proof: {e:?}; the pinned verifier on the native proof: {}",
            native_verdict(p, vk, inst, proof)),
    };
    let judge = |lowering| {
        let r = g.render(RenderOptions { vk: RenderVk::Separate, quotient_lowering: lowering, ..Default::default() }).unwrap();
        Judge::new(vk, p.verifier_params(), None, inst.len(), proof, &packed, r.verifying_key.as_ref().unwrap(), &r.verifier)
    };
    let (mut j, direct) = match catch_unwind(AssertUnwindSafe(|| judge(QuotientLowering::Vm))) {
        Ok(j) => (j, false),
        Err(_) => (judge(QuotientLowering::Direct), true),
    };
    let cd = encode_calldata(&packed, inst);
    println!("== {name}");
    let mut calls = vec![j.call("valid", cd.clone(), None)];
    calls.extend(tampered(&mut j, "valid", &cd, step));
    let v = (calls[0]["rust"]["proof"].as_str().unwrap().to_string(), calls[0]["rust"]["contract"].as_str().unwrap().to_string(), calls.len(), direct);
    put(&out.join("calls"), &format!("{name}.json"), serde_json::to_string_pretty(&json!({"schema": 1, "key": name, "calls": calls})).unwrap() + "\n");
    v
}

/// The pinned verifier's verdict on a proof in its native form, as `Judge` words it.
fn native_verdict(p: &Params, vk: &Vk, inst: &[F], proof: &[u8]) -> String {
    let run = || -> Result<(), &'static str> {
        let mut t = CircuitTranscript::<Keccak256>::init_from_bytes(proof);
        let guard = midnight_proofs::plonk::prepare::<F, KZGCommitmentScheme<Bls12>, CircuitTranscript<Keccak256>>(
            vk, &[&[G1Projective::identity()]], &[&[inst]], &mut t).map_err(|_| "prepare")?;
        t.assert_empty().map_err(|_| "bytes left")?;
        midnight_proofs::poly::commitment::Guard::verify(guard, &p.verifier_params()).map_err(|_| "pairing")
    };
    match catch_unwind(AssertUnwindSafe(run)) {
        Ok(Ok(())) => "accept".into(),
        Ok(Err(e)) => format!("reject: {e}"),
        Err(_) => "reject: panic".into(),
    }
}

fn panic_text(e: Box<dyn std::any::Any + Send>) -> String {
    e.downcast_ref::<String>().cloned().or(e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default()
}

/// One key: the outputs of both modes, a proof, the calls, and their replay on both contracts. A
/// line of `OUT/status.tsv` says how it went.
pub fn one<C: Circuit<F> + Clone>(out: &Path, name: &str, k: u32, c: &C, public: &[F], about: &str) {
    let step: usize = std::env::var("GEN_STEP").ok().and_then(|s| s.parse().ok()).unwrap_or(2);
    let t0 = std::time::Instant::now();
    let r = catch_unwind(AssertUnwindSafe(|| -> Result<String, String> {
        let p = srs(k);
        let vk = kvk(&p, c, k);
        put(&out.join("design"), &format!("{name}.txt"), about);
        emit(out, name, &p, k, &vk, GeneratorConfig::new(public.len(), 1), BASE, true);
        // the mock prover wants every instance cell that a gate reads, also the zeros after the inputs
        let mut padded = public.to_vec();
        let mut cs = ConstraintSystem::<F>::default();
        let _ = C::configure_with_params(&mut cs, c.params());
        padded.resize((1 << k) - cs.blinding_factors() - 1, F::ZERO);
        let mock = match MockProver::run(k, c, vec![vec![F::ZERO], padded]) {
            Ok(m) => match m.verify() { Ok(()) => "mock ok".to_string(), Err(e) => format!("MOCK FAILS: {:?}", e.iter().take(3).collect::<Vec<_>>()) },
            Err(e) => format!("MOCK ERROR: {e:?}"),
        };
        let pk = keygen_pk(vk, c).map_err(|e| format!("keygen_pk: {e:?}"))?;
        let cols: [&[F]; 2] = [&[F::ZERO], public];
        let mut t = CircuitTranscript::<Keccak256>::init();
        create_proof::<F, KZGCommitmentScheme<Bls12>, _, _>(&p, &pk, &[c.clone()], 1, &[&cols], &mut ChaCha8Rng::seed_from_u64(SEED), &mut t)
            .map_err(|e| format!("create_proof: {e:?}; {mock}"))?;
        let proof = t.finalize();
        let (pv, cv, n, vm_fails) = calls(out, name, &p, pk.get_vk(), public, &proof, step);
        let file = out.join("calls").join(format!("{name}.json"));
        let vm = out.join("vm").join(name);
        let dir = out.join("direct").join(name);
        let refused = dir.join("refused.txt").exists();
        let rep = catch_unwind(AssertUnwindSafe(|| direct::replay(&file, if vm_fails { &dir } else { &vm }, if refused { &vm } else { &dir })));
        let rep = match rep { Ok(()) => "replay: no difference".to_string(), Err(e) => format!("REPLAY FAILS: {}", panic_text(e)) };
        let vm_fails = if vm_fails { "; VM VERIFIER DOES NOT COMPILE: calls judged by the direct one" } else { "" };
        Ok(format!("{n} calls; valid proof: rust {pv}, contract {cv}; {rep}{}{vm_fails}; {mock}", if refused { "; DIRECT REFUSED" } else { "" }))
    }));
    let line = match r {
        Ok(Ok(s)) => format!("{name}\tok\t{s}"),
        Ok(Err(e)) => format!("{name}\tERROR\t{e}"),
        Err(e) => format!("{name}\tPANIC\t{}", panic_text(e).replace('\n', " ")),
    };
    let line = format!("{line}\t{:.1}s", t0.elapsed().as_secs_f64());
    println!("STATUS {line}");
    let mut f = fs::OpenOptions::new().create(true).append(true).open(out.join("status.tsv")).unwrap();
    writeln!(f, "{line}").unwrap();
}

/// The generated circuits of the seeds `first..first + count`.
pub fn run(out: &Path, first: u64, count: u64) {
    let _ = BOTH.set(());
    fs::create_dir_all(out).unwrap();
    for seed in first..first + count {
        let d = match catch_unwind(AssertUnwindSafe(|| design(seed))) {
            Ok(d) => d,
            Err(e) => { println!("STATUS seed {seed}\tDESIGN PANIC\t{}", panic_text(e)); continue }
        };
        let name = d.name();
        one(out, &name, d.k, &d.circuit, &d.circuit.w.public.clone(), &d.about());
    }
}

/// The seven shapes of `shapes.rs`, each with one parameter changed.
pub fn run_variants(out: &Path) {
    let _ = BOTH.set(());
    fs::create_dir_all(out).unwrap();
    let mut seen: BTreeSet<Vec<u8>> = BTreeSet::new();
    // the recorded shapes themselves are not run again
    for (_, k, c, _) in super::shape_variants::recorded() {
        let p = srs(k);
        seen.insert(vk_bytes(&kvk(&p, &c, k)));
    }
    for (name, k, c, public, about) in super::shape_variants::variants() {
        let p = srs(k);
        if !seen.insert(vk_bytes(&kvk(&p, &c, k))) { println!("STATUS {name}\tskipped\tthe key of another shape"); continue }
        one(out, &name, k, &c, &[public], &about);
    }
}

fn vk_bytes(vk: &Vk) -> Vec<u8> {
    let mut b = vk.to_bytes(midnight_proofs::utils::SerdeFormat::RawBytes);
    b.extend(format!("{:?}", vk.cs().pinned()).into_bytes());
    b
}

// ---- probes: hand-made shapes, to reduce a failure to its smallest case ------------------------

/// A shape with an empty witness, for keys whose outputs alone are examined.
pub fn bare(k: u32, s: Shape) -> GenCircuit {
    let mut cs = ConstraintSystem::<F>::default();
    let _ = GenCircuit::configure_with_params(&mut cs, s.clone());
    let u = (1usize << k) - cs.blinding_factors() - 1;
    let w = Wit { u, fixed: vec![vec![F::ZERO; u]; s.n_fixed], adv: vec![vec![F::ZERO; u]; s.adv_phase.len()],
        sel_rows: vec![vec![1]; s.sels.len()], ..Default::default() };
    GenCircuit { shape: s, w }
}

/// Renders both quotient modes of a shape and compiles each with solc; prints the outcome.
pub fn compile_check(name: &str, k: u32, s: Shape, ni: usize) -> (bool, bool) {
    let c = bare(k, s);
    let p = srs(k);
    let vk = kvk(&p, &c, k);
    let g = SolidityGenerator::new(&p, &vk, GeneratorConfig::new(ni, 1));
    let mut ok = vec![];
    for lowering in [QuotientLowering::Vm, QuotientLowering::Direct] {
        let r = g.render(RenderOptions { vk: RenderVk::Separate, quotient_lowering: lowering, ..Default::default() }).unwrap();
        let res = catch_unwind(AssertUnwindSafe(|| compile_solidity(&r.verifier)));
        ok.push(res.is_ok());
    }
    println!("PROBE {name}: vm compiles {}, direct compiles {}", ok[0], ok[1]);
    (ok[0], ok[1])
}

fn a(i: usize) -> E { E::A(i, 0) }
fn sum(x: E, y: E) -> E { E::Sum(Box::new(x), Box::new(y)) }
fn prod(x: E, y: E) -> E { E::Prod(Box::new(x), Box::new(y)) }
fn neg(x: E) -> E { E::Neg(Box::new(x)) }

/// Probes for the compile failure of `gen-065`: a lookup without selector, of width two, whose inputs
/// are products of advice cells, in the program of the interpreter.
pub fn probes(out: &Path) {
    // a fixed column that nothing reads, and a complex selector that nothing uses: does the Rust
    // verifier accept the proof of the zero witness? (Its count of fixed evaluations is by column.)
    let _ = BOTH.set(());
    let base = || {
        let mut s = Shape { adv_phase: vec![0; 2], ..Default::default() };
        s.sels.push(true);
        s.gates.push(Gate { gating: Gating::Mul(0), polys: vec![Poly { p: a(0), out: 1, rot: 0 }] });
        s
    };
    let mut s = base();
    s.n_fixed = 1;
    one(out, "probe-unused-fixed", 5, &bare(5, s), &[], "a gate s0 * (a0 - a1) and a fixed column that nothing reads\n");
    let mut s = base();
    s.sels.push(false);
    one(out, "probe-unused-complex-selector", 5, &bare(5, s), &[], "a gate s0 * (a0 - a1) and a complex selector that nothing uses\n");
    one(out, "probe-base", 5, &bare(5, base()), &[], "a gate s0 * (a0 - a1)\n");
    // a product with the constant zero: keygen's selector replacement rebuilds the gate with `*`,
    // which drops it, so the key's degree is lower than the degree its domain was made for (seed 276)
    let mut s = base();
    s.gates[0].polys[0].p = sum(prod(E::C(F::ZERO), prod(a(0), prod(a(0), a(0)))), a(0));
    one(out, "probe-zero-product", 5, &bare(5, s), &[], "a gate s0 * (0 * a0 * a0 * a0 + a0 - a1)\n");
    // advice 0..n: a gate `s * (a0 - a_last)` so that a gate exists; lookups as given
    let shape = |n_adv: usize, lookups: Vec<(Option<usize>, Vec<Vec<E>>)>| {
        let mut s = Shape { adv_phase: vec![0; n_adv], ..Default::default() };
        s.sels.push(true);
        let p = (1..n_adv - 1).fold(a(0), |e, i| sum(e, a(i)));
        s.gates.push(Gate { gating: Gating::Mul(0), polys: vec![Poly { p, out: n_adv - 1, rot: 0 }] });
        for (sel, inputs) in lookups {
            let sel = sel.map(|_| { s.sels.push(false); s.sels.len() - 1 });
            let tables = inputs.iter().map(|_| { s.n_fixed += 1; s.n_fixed - 1 }).collect();
            s.lookups.push(Lookup { sel, tables, inputs });
        }
        s
    };
    let p = |x: usize, y: usize| prod(a(x), a(y));
    let i2 = sum(neg(p(7, 3)), prod(E::C(F::from(11u64)), a(0)));
    let l1 = prod(E::X(0, 0), sum(a(1), prod(E::C(F::from(8u64)), a(0))));
    let two = |x: Vec<Vec<E>>, y: Vec<Vec<E>>| shape(8, vec![(None, x), (None, y)]);
    compile_check("as reduced (tables are f0..f2 here)", 6, two(vec![vec![p(4, 1)], vec![i2.clone()]], vec![vec![l1.clone()]]), 3);
    compile_check("second lookup a cell", 6, two(vec![vec![p(4, 1)], vec![i2.clone()]], vec![vec![a(1)]]), 3);
    compile_check("first lookup two products", 6, two(vec![vec![p(4, 1)], vec![p(7, 3)]], vec![vec![l1.clone()]]), 3);
    compile_check("first lookup two products, second a cell", 6, two(vec![vec![p(4, 1)], vec![p(7, 3)]], vec![vec![a(1)]]), 3);
    compile_check("first lookup two cells", 6, two(vec![vec![a(1)], vec![a(3)]], vec![vec![l1.clone()]]), 3);
    compile_check("first lookup two cells, second a cell", 6, two(vec![vec![a(1)], vec![a(3)]], vec![vec![a(2)]]), 3);
    compile_check("three lookups of one cell", 6, shape(8, vec![(None, vec![vec![a(1)]]), (None, vec![vec![a(2)]]), (None, vec![vec![a(3)]])]), 3);
    compile_check("as reduced, 1 public input", 6, two(vec![vec![p(4, 1)], vec![i2.clone()]], vec![vec![l1.clone()]]), 1);
    compile_check("as reduced, 3 advice columns", 6, {
        let mut s = two(vec![vec![p(1, 0)], vec![sum(neg(p(2, 1)), prod(E::C(F::from(11u64)), a(0)))]], vec![vec![l1.clone()]]);
        s.adv_phase.truncate(3); s.gates[0].polys[0] = Poly { p: sum(a(0), a(1)), out: 2, rot: 0 }; s
    }, 3);
}

/// Advice columns that nothing reads are added, at the current row, to the first polynomial whose
/// output is in their phase or later (a key with an unread advice column makes the Rust generator
/// panic); so are fixed columns that nothing reads (with one, the Rust verifier reads one evaluation
/// more than the prover writes, finding A5). Selectors that nothing uses are removed.
fn read_all(s: &mut Shape) {
    let mut used: Vec<usize> = s.gates.iter().filter_map(|g| match g.gating { Gating::Mul(x) | Gating::Add(x) => Some(x), _ => None })
        .chain(s.lookups.iter().filter_map(|l| l.sel)).collect();
    used.sort(); used.dedup();
    let new_index = |x: usize| used.iter().position(|y| *y == x).unwrap();
    for g in s.gates.iter_mut() {
        g.gating = match g.gating { Gating::Mul(x) => Gating::Mul(new_index(x)), Gating::Add(x) => Gating::Add(new_index(x)), f => f };
    }
    for l in s.lookups.iter_mut() { l.sel = l.sel.map(new_index) }
    s.sels = used.iter().map(|x| s.sels[*x]).collect();
    let mut fixed = BTreeSet::new();
    let markx = |e: &E, fixed: &mut BTreeSet<usize>| e.walk(&mut |x| if let E::X(i, _) = x { fixed.insert(*i); });
    for g in &s.gates { if let Gating::Factor(f, _) = g.gating { fixed.insert(f); } for p in &g.polys { markx(&p.p, &mut fixed) } }
    for l in &s.lookups { fixed.extend(l.tables.iter().copied()); for e in l.inputs.iter().flatten() { markx(e, &mut fixed) } }
    for e in &s.equality { if let Col::X(i) = e { fixed.insert(*i); } }
    for i in 0..s.n_fixed {
        if !fixed.contains(&i) { if let Some(p) = s.gates.iter_mut().flat_map(|g| g.polys.iter_mut()).next() { p.p = sum(p.p.clone(), E::X(i, 0)) } }
    }
    let mut read = BTreeSet::new();
    let mark = |e: &E, read: &mut BTreeSet<usize>| e.walk(&mut |x| if let E::A(i, _) = x { read.insert(*i); });
    for g in &s.gates { for p in &g.polys { mark(&p.p, &mut read); read.insert(p.out); } }
    for l in &s.lookups { for ins in &l.inputs { for e in ins { mark(e, &mut read) } } }
    for e in &s.equality { if let Col::A(i) = e { read.insert(*i); } }
    for i in 0..s.adv_phase.len() {
        if read.contains(&i) { continue }
        let ph = s.adv_phase[i];
        let phases = s.adv_phase.clone();
        if let Some(p) = s.gates.iter_mut().flat_map(|g| g.polys.iter_mut()).find(|p| phases[p.out] >= ph) {
            p.p = sum(p.p.clone(), a(i));
        } else { s.equality.push(Col::A(i)) }
    }
}

fn children(e: &E) -> Vec<E> {
    match e {
        E::Neg(x) | E::Sc(x, _) => vec![(**x).clone()],
        E::Sum(x, y) | E::Prod(x, y) => vec![(**x).clone(), (**y).clone()],
        _ => vec![],
    }
}

/// Smaller shapes than `s`, each by one change.
fn smaller(s: &Shape) -> Vec<(String, Shape)> {
    let mut out = vec![];
    let mut push = |what: String, mut t: Shape| { read_all(&mut t); out.push((what, t)) };
    for i in 0..s.lookups.len() { let mut t = s.clone(); t.lookups.remove(i); push(format!("drop lookup {i}"), t) }
    if s.gates.len() > 1 { for i in 0..s.gates.len() { let mut t = s.clone(); t.gates.remove(i); push(format!("drop gate {i}"), t) } }
    for (gi, g) in s.gates.iter().enumerate() {
        if g.polys.len() > 1 { for pi in 0..g.polys.len() { let mut t = s.clone(); t.gates[gi].polys.remove(pi); push(format!("drop poly {gi}.{pi}"), t) } }
        for (pi, p) in g.polys.iter().enumerate() {
            for c in children(&p.p) { let mut t = s.clone(); t.gates[gi].polys[pi].p = c; push(format!("shrink poly {gi}.{pi}"), t) }
            if !matches!(p.p, E::A(..)) { let mut t = s.clone(); t.gates[gi].polys[pi].p = E::C(F::ONE); push(format!("poly {gi}.{pi} to 1"), t) }
            if p.rot != 0 { let mut t = s.clone(); t.gates[gi].polys[pi].rot = 0; push(format!("poly {gi}.{pi} out at 0"), t) }
        }
        if !matches!(g.gating, Gating::Mul(0)) && !s.sels.is_empty() && s.sels[0] {
            let mut t = s.clone(); t.gates[gi].gating = Gating::Mul(0); push(format!("gate {gi} by simple selector 0"), t)
        }
    }
    for (li, l) in s.lookups.iter().enumerate() {
        if l.inputs.len() > 1 { for w in 0..l.inputs.len() { let mut t = s.clone(); t.lookups[li].inputs.remove(w); t.lookups[li].tables.remove(w); push(format!("lookup {li} without column {w}"), t) } }
        if l.inputs[0].len() > 1 { for j in 0..l.inputs[0].len() { let mut t = s.clone(); for ins in t.lookups[li].inputs.iter_mut() { ins.remove(j); } push(format!("lookup {li} without parallel {j}"), t) } }
        for (w, ins) in l.inputs.iter().enumerate() { for (j, e) in ins.iter().enumerate() {
            for c in children(e) { if c.degree() >= 1 { let mut t = s.clone(); t.lookups[li].inputs[w][j] = c; push(format!("shrink lookup {li} input {w}.{j}"), t) } }
        }}
        if l.sel.is_some() { let mut t = s.clone(); t.lookups[li].sel = None; push(format!("lookup {li} without selector"), t) }
    }
    if !s.equality.is_empty() { let mut t = s.clone(); t.equality.clear(); push("no permutation".into(), t) }
    out
}

/// The size of a shape: its expression nodes, polynomials, gates, lookups, columns and copies.
fn weight(s: &Shape) -> usize {
    let n = |e: &E| { let mut c = 0; e.walk(&mut |_| c += 1); c };
    s.gates.iter().map(|g| 1 + g.polys.iter().map(|p| 1 + n(&p.p)).sum::<usize>()).sum::<usize>()
        + s.lookups.iter().map(|l| 1 + l.sel.is_some() as usize + l.inputs.iter().flatten().map(n).sum::<usize>()).sum::<usize>()
        + s.equality.len() + s.adv_phase.len() + s.n_fixed
}

/// Whether the interpreter's verifier of a shape fails to compile.
fn vm_fails(k: u32, s: &Shape, ni: usize) -> Option<bool> {
    let r = catch_unwind(AssertUnwindSafe(|| {
        let c = bare(k, s.clone());
        let p = srs(k);
        let vk = kvk(&p, &c, k);
        let g = SolidityGenerator::try_new(&p, &vk, GeneratorConfig::new(ni, 1)).ok()?;
        let r = g.render(RenderOptions { vk: RenderVk::Separate, ..Default::default() }).ok()?;
        Some(catch_unwind(AssertUnwindSafe(|| compile_solidity(&r.verifier))).is_err())
    }));
    r.ok().flatten()
}

/// Reduces the design of `seed` while its interpreter's verifier still fails to compile; writes the
/// smallest shape found, with both outputs, to `OUT`.
pub fn reduce(out: &Path, seed: u64) {
    let d = design(seed);
    let (k, ni) = (d.k, d.circuit.w.public.len());
    let mut s = d.circuit.shape.clone();
    assert_eq!(vm_fails(k, &s, ni), Some(true), "the design compiles");
    'outer: loop {
        for (what, t) in smaller(&s) {
            if weight(&t) >= weight(&s) { continue }
            if vm_fails(k, &t, ni) == Some(true) { println!("REDUCE {what}: still fails"); s = t; continue 'outer }
        }
        break;
    }
    let mut cs = ConstraintSystem::<F>::default();
    let _ = GenCircuit::configure_with_params(&mut cs, s.clone());
    let mut t = format!("reduced from seed {seed}; k {k}; {ni} public inputs; cs degree {}\nadvice phases {:?}\nselectors {:?}\nequality {:?}\n", cs.degree(), s.adv_phase, s.sels, s.equality);
    for (i, g) in s.gates.iter().enumerate() { t += &format!("gate {i}: {:?}\n", g.gating); for p in &g.polys { t += &format!("  out {} at {}: {}\n", p.out, p.rot, show(&p.p)) } }
    for (i, l) in s.lookups.iter().enumerate() { t += &format!("lookup {i}: selector {:?}, tables {:?}\n", l.sel, l.tables); for ins in &l.inputs { t += &format!("  {}\n", ins.iter().map(show).collect::<Vec<_>>().join(" | ")) } }
    println!("{t}");
    let c = bare(k, s);
    let p = srs(k);
    let vk = kvk(&p, &c, k);
    let _ = BOTH.set(());
    let name = format!("reduced-{seed:03}");
    put(&out.join("design"), &format!("{name}.txt"), &t);
    emit(out, &name, &p, k, &vk, GeneratorConfig::new(ni, 1), BASE, true);
    // the zero witness satisfies the reduced shape (tables of zeros): a proof, its calls and their
    // verdicts, under the name `reduced-SSS-proved` and without public inputs
    one(out, &format!("{name}-proved"), k, &c, &[], &t);
}
