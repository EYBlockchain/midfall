//! Test only. Runs functions of the verifier on random inputs and writes, for each run, one line:
//! the name, the input, `=>`, and the result. The Lean port is run on the same lines by
//! `formal/test/functions`. This file is a child of `plonk/circuit.rs`, so that it can build the
//! types whose fields are private there. It calls the real functions and defines none of its own.
#![allow(missing_docs, missing_debug_implementations, clippy::all)]

use std::{cell::RefCell, collections::HashMap, fmt::Write, panic};

use ff::{BatchInvert, Field, PrimeField};
use group::Group;
use midnight_curves::{Bls12, Fq, G1Projective as G1};

use super::*;
use crate::{
    plonk::{linearization, logup, permutation, trash, VerifyingKey},
    poly::{
        kzg::{utils::construct_intermediate_sets, KZGCommitmentScheme},
        query::{CommitmentReference, VerifierQuery},
        CommitmentLabel, EvaluationDomain,
    },
    utils::arithmetic::*,
};

type CS = KZGCommitmentScheme<Bls12>;

// ---------------------------------------------------------------- numbers

/// A small generator of pseudo-random numbers (splitmix64), so that a seed gives the same file.
pub struct Rng(pub u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    /// A number below `n`.
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    /// True in `p` of 100 cases.
    fn chance(&mut self, p: usize) -> bool {
        self.below(100) < p
    }
    /// A field element: often small, so that equal and zero values are frequent.
    fn fe(&mut self) -> Fq {
        match self.below(10) {
            0..=5 => Fq::from(self.below(8) as u64),
            6 => -Fq::from(self.below(8) as u64),
            _ => {
                let mut x = Fq::ZERO;
                for _ in 0..4 {
                    x = x * Fq::from(u64::MAX) + Fq::from(self.next());
                }
                x
            }
        }
    }
    fn fes(&mut self, n: usize) -> Vec<Fq> {
        (0..n).map(|_| self.fe()).collect()
    }
}

// ---------------------------------------------------------------- the text of a run

/// The tokens of a line: hexadecimal numbers and one-letter tags, with one space between them.
#[derive(Default)]
struct Out(String);
impl Out {
    fn s(&mut self, t: &str) {
        self.0.push_str(t);
        self.0.push(' ');
    }
    fn n(&mut self, n: usize) {
        write!(self.0, "{n:x} ").unwrap();
    }
    fn i(&mut self, i: i32) {
        let sign = if i < 0 { "-" } else { "" };
        write!(self.0, "{sign}{:x} ", i.unsigned_abs()).unwrap();
    }
    fn f(&mut self, f: &Fq) {
        let mut b = f.to_repr().as_ref().to_vec();
        b.reverse();
        let h: String = b.iter().map(|b| format!("{b:02x}")).collect();
        let h = h.trim_start_matches('0');
        self.s(if h.is_empty() { "0" } else { h });
    }
    fn list<T>(&mut self, l: &[T], g: impl Fn(&mut Self, &T)) {
        self.n(l.len());
        l.iter().for_each(|x| g(self, x));
    }
    fn fs(&mut self, l: &[Fq]) {
        self.list(l, |o, f| o.f(f));
    }
    fn ns(&mut self, l: &[usize]) {
        self.list(l, |o, n| o.n(*n));
    }
    fn opt(&mut self, x: Option<usize>) {
        match x {
            None => self.s("-"),
            Some(n) => self.n(n),
        }
    }
    fn expr(&mut self, e: &Expression<Fq>) {
        match e {
            Expression::Constant(c) => { self.s("C"); self.f(c) }
            Expression::Selector(s) => { self.s("S"); self.n(s.0); self.n(s.1 as usize) }
            Expression::Fixed(q) => { self.s("F"); self.opt(q.index); self.n(q.column_index); self.i(q.rotation.0) }
            Expression::Advice(q) => {
                self.s("A"); self.opt(q.index); self.n(q.column_index); self.i(q.rotation.0); self.n(q.phase.0 as usize)
            }
            Expression::Instance(q) => { self.s("I"); self.opt(q.index); self.n(q.column_index); self.i(q.rotation.0) }
            Expression::Challenge(c) => { self.s("H"); self.n(c.index); self.n(c.phase.0 as usize) }
            Expression::Negated(a) => { self.s("N"); self.expr(a) }
            Expression::Sum(a, b) => { self.s("P"); self.expr(a); self.expr(b) }
            Expression::Product(a, b) => { self.s("M"); self.expr(a); self.expr(b) }
            Expression::Scaled(a, c) => { self.s("X"); self.expr(a); self.f(c) }
        }
    }
    fn exprs(&mut self, l: &[Expression<Fq>]) {
        self.list(l, |o, e| o.expr(e));
    }
    fn any(&mut self, c: &Any) {
        match c {
            Any::Advice(a) => { self.s("a"); self.n(a.phase.0 as usize) }
            Any::Fixed => self.s("f"),
            Any::Instance => self.s("i"),
        }
    }
    fn batched(&mut self, b: &logup::BatchedArgument<Fq>) {
        self.expr(&b.selector);
        self.list(&b.input_expressions, |o, l| o.exprs(l));
        self.exprs(&b.table_expressions);
    }
    fn trash(&mut self, t: &trash::Argument<Fq>) {
        self.expr(t.selector());
        self.exprs(t.constraint_expressions());
    }
    fn cs(&mut self, c: &ConstraintSystem<Fq>) {
        self.n(c.num_fixed_columns);
        self.list(&c.selector_flags, |o, f| { o.n(f.0 as usize); o.opt(f.1) });
        self.list(&c.advice_column_phase, |o, p| o.n(p.0 as usize));
        self.list(&c.gates, |o, g| {
            o.list(&g.queried_selectors, |o, s| { o.n(s.0); o.n(s.1 as usize) });
            o.exprs(&g.polys);
        });
        self.list(&c.advice_queries, |o, q| { o.n(q.0.index); o.n(q.0.column_type.phase.0 as usize); o.i(q.1 .0) });
        self.ns(&c.num_advice_queries);
        self.list(&c.instance_queries, |o, q| { o.n(q.0.index); o.i(q.1 .0) });
        self.list(&c.fixed_queries, |o, q| { o.n(q.0.index); o.i(q.1 .0) });
        self.list(&c.permutation.columns, |o, k| { o.any(&k.column_type); o.n(k.index) });
        self.list(&c.lookups, |o, l| o.batched(l));
        self.list(&c.trashcans, |o, t| o.trash(t));
        self.opt(c.minimum_degree);
    }
    fn domain(&mut self, d: &EvaluationDomain<Fq>) {
        self.f(&d.get_omega());
        self.f(&d.get_omega_inv());
        self.f(&d.barycentric_weight);
    }
    fn label(&mut self, l: &CommitmentLabel) {
        match l {
            CommitmentLabel::NoLabel => self.s("n"),
            CommitmentLabel::Advice(i) => { self.s("a"); self.n(*i) }
            CommitmentLabel::Instance(i) => { self.s("i"); self.n(*i) }
            CommitmentLabel::Fixed(i) => { self.s("f"); self.n(*i) }
            CommitmentLabel::Permutation(i) => { self.s("p"); self.n(*i) }
            CommitmentLabel::Custom(s) => { self.s("c"); self.s(s) }
        }
    }
    fn sets(&mut self, l: &[permutation::Evaluated<Fq>]) {
        self.list(l, |o, s| {
            o.f(&s.permutation_product_eval);
            o.f(&s.permutation_product_next_eval);
            match &s.permutation_product_last_eval {
                None => o.s("-"),
                Some(e) => { o.s("s"); o.f(e) }
            }
        });
    }
    fn lookup_evals(&mut self, e: &logup::Evaluated<Fq>) {
        self.f(&e.multiplicities_eval);
        self.fs(&e.helper_evals);
        self.f(&e.accumulator_eval);
        self.f(&e.accumulator_next_eval);
    }
}

// ---------------------------------------------------------------- random structures

/// The sizes that the leaves of an expression point into. In a `wild` run some point outside, or
/// are virtual selectors, or have no index: Rust panics on them.
#[derive(Clone, Copy)]
struct Sizes { fixed: usize, advice: usize, inst: usize, chal: usize, wild: bool }

impl Rng {
    fn sizes(&mut self) -> Sizes {
        Sizes { fixed: self.below(5), advice: self.below(6), inst: self.below(3), chal: self.below(3), wild: self.chance(20) }
    }
    fn rot(&mut self) -> Rotation {
        Rotation([0, 0, 0, 1, -1, 2, -3][self.below(7)])
    }
    fn index(&mut self, n: usize, wild: bool) -> Option<usize> {
        if wild && self.chance(8) { return if self.chance(50) { None } else { Some(n + self.below(2)) } }
        Some(self.below(n))
    }
    fn leaf(&mut self, z: Sizes) -> Expression<Fq> {
        let phase = sealed::Phase(self.below(3) as u8);
        if z.wild && self.chance(4) { return Expression::Selector(Selector(self.below(4), self.chance(50))) }
        match self.below(9) {
            0..=1 if z.fixed > 0 => Expression::Fixed(FixedQuery { index: self.index(z.fixed, z.wild), column_index: self.below(9), rotation: self.rot() }),
            2..=4 if z.advice > 0 => Expression::Advice(AdviceQuery { index: self.index(z.advice, z.wild), column_index: self.below(9), rotation: self.rot(), phase }),
            5 if z.inst > 0 => Expression::Instance(InstanceQuery { index: self.index(z.inst, z.wild), column_index: self.below(9), rotation: self.rot() }),
            6 if z.chal > 0 => Expression::Challenge(Challenge { index: self.index(z.chal, z.wild).unwrap_or(z.chal), phase }),
            _ => Expression::Constant(self.fe()),
        }
    }
    fn expr(&mut self, z: Sizes, depth: usize) -> Expression<Fq> {
        if depth == 0 || self.chance(25) { return self.leaf(z) }
        let a = Box::new(self.expr(z, depth - 1));
        match self.below(8) {
            0 => Expression::Negated(a),
            1..=2 => Expression::Sum(a, Box::new(self.expr(z, depth - 1))),
            3..=6 => Expression::Product(a, Box::new(self.expr(z, depth - 1))),
            _ => Expression::Scaled(a, self.fe()),
        }
    }
    fn exprs(&mut self, z: Sizes, depth: usize, max: usize) -> Vec<Expression<Fq>> {
        (0..self.below(max + 1)).map(|_| self.expr(z, depth)).collect()
    }
    fn batched(&mut self, z: Sizes) -> logup::BatchedArgument<Fq> {
        let width = 1 + self.below(3);
        // sometimes only the inputs have a degree, and a high one
        let high = self.chance(12);
        let depth = if high { 5 } else { self.below(3) };
        let constants = Sizes { fixed: 0, advice: 0, inst: 0, chal: 0, wild: false };
        let rest = if high { constants } else { z };
        logup::BatchedArgument {
            name: String::new(),
            selector: self.expr(rest, 1),
            input_expressions: (0..self.below(6)).map(|_| (0..width).map(|_| self.expr(z, depth)).collect()).collect(),
            table_expressions: self.exprs(rest, 1, width),
        }
    }
    fn trash(&mut self, z: Sizes) -> trash::Argument<Fq> {
        trash::Argument::new(String::new(), self.expr(z, 1), self.exprs(z, 3, 4))
    }
    fn any(&mut self) -> Any {
        match self.below(4) {
            0..=1 => Any::Advice(Advice { phase: sealed::Phase(self.below(2) as u8) }),
            2 => Any::Fixed,
            _ => Any::Instance,
        }
    }
    /// A constraint system. Unless the run is `wild`, each column of the permutation argument is
    /// queried at the current row, as key generation makes sure.
    fn cs(&mut self, z: Sizes) -> ConstraintSystem<Fq> {
        let mut c = ConstraintSystem::<Fq>::default();
        c.num_fixed_columns = z.fixed;
        c.selector_flags = (0..self.below(5))
            .map(|_| SelectorFlag(self.chance(50), if self.chance(80) { Some(self.below(z.fixed + 1)) } else { None }))
            .collect();
        c.advice_column_phase = (0..self.below(4)).map(|_| sealed::Phase(self.below(3) as u8)).collect();
        c.gates = (0..self.below(4)).map(|_| Gate {
            name: String::new(),
            constraint_names: vec![],
            polys: self.exprs(z, 3, 3),
            queried_selectors: (0..self.below(4)).map(|_| Selector(self.below(5), self.chance(50))).collect(),
            queried_cells: vec![],
        }).collect();
        c.num_advice_queries = (0..self.below(5)).map(|_| self.below(9)).collect();
        let k = self.below(7);
        c.permutation.columns = (0..k).map(|_| Column { index: self.below(4), column_type: self.any() }).collect();
        let mut a: Vec<(Column<Advice>, Rotation)> = vec![];
        let (mut f, mut i): (Vec<(Column<Fixed>, Rotation)>, Vec<(Column<Instance>, Rotation)>) = (vec![], vec![]);
        for col in c.permutation.columns.clone() {
            if z.wild && self.chance(15) { continue }
            match col.column_type {
                Any::Advice(t) => {
                    if self.chance(40) { let q = (Column { index: col.index, column_type: t }, self.rot()); if !a.contains(&q) { a.push(q) } }
                    let q = (Column { index: col.index, column_type: t }, Rotation(0)); if !a.contains(&q) { a.push(q) }
                }
                Any::Fixed => {
                    if self.chance(40) { let q = (Column { index: self.below(4), column_type: Fixed }, self.rot()); if !f.contains(&q) { f.push(q) } }
                    let q = (Column { index: col.index, column_type: Fixed }, Rotation(0)); if !f.contains(&q) { f.push(q) }
                }
                Any::Instance => { let q = (Column { index: col.index, column_type: Instance }, Rotation(0)); if !i.contains(&q) { i.push(q) } }
            }
        }
        (c.advice_queries, c.fixed_queries, c.instance_queries) = (a, f, i);
        c.lookups = (0..self.below(3)).map(|_| self.batched(z)).collect();
        c.trashcans = (0..self.below(3)).map(|_| self.trash(z)).collect();
        c.minimum_degree = if self.chance(30) { Some(self.below(14)) } else { None };
        c
    }
    fn sets(&mut self, n: usize) -> Vec<permutation::Evaluated<Fq>> {
        (0..n).map(|i| permutation::Evaluated {
            permutation_product_eval: self.fe(),
            permutation_product_next_eval: self.fe(),
            permutation_product_last_eval: if i + 1 == n || self.chance(2) { None } else { Some(self.fe()) },
        }).collect()
    }
    fn lookup_evals(&mut self, chunks: usize) -> logup::Evaluated<Fq> {
        let n = if self.chance(90) { chunks } else { self.below(4) };
        logup::Evaluated { multiplicities_eval: self.fe(), helper_evals: self.fes(n), accumulator_eval: self.fe(), accumulator_next_eval: self.fe() }
    }
    /// Mostly `n`; sometimes another length.
    fn about(&mut self, n: usize) -> usize {
        if self.chance(92) { n } else { self.below(n + 3) }
    }
    fn i32(&mut self) -> i32 {
        match self.below(12) { 0 => i32::MIN, 1 => i32::MAX, 2..=3 => self.next() as i32, _ => self.below(41) as i32 - 20 }
    }
    fn label(&mut self) -> CommitmentLabel {
        let i = self.below(5);
        match self.below(6) {
            0 => CommitmentLabel::Advice(i),
            1 => CommitmentLabel::Instance(i),
            2 => CommitmentLabel::Fixed(i),
            3 => CommitmentLabel::Permutation(i),
            4 => CommitmentLabel::Custom("text".into()),
            _ => CommitmentLabel::NoLabel,
        }
    }
}

fn key(cs: ConstraintSystem<Fq>, cs_degree: usize, k: u32, fixed: Vec<G1>) -> VerifyingKey<Fq, CS> {
    VerifyingKey {
        domain: EvaluationDomain::new(3, k),
        fixed_commitments: fixed,
        permutation: permutation::VerifyingKey { commitments: vec![] },
        cs,
        cs_degree,
        transcript_repr: Fq::ZERO,
    }
}

// ---------------------------------------------------------------- the runs

thread_local!(static SITE: RefCell<String> = RefCell::new(String::new()));

/// The place of a panic is kept for the line, and not printed.
pub fn catch_places() {
    panic::set_hook(Box::new(|i| {
        let l = i.location().unwrap();
        // a panic of this file or of a library has no place in the crate: `?`
        let own = l.file().starts_with("proofs/") && !l.file().ends_with("function_runs.rs");
        SITE.with(|s| *s.borrow_mut() = if own { format!("{}:{}", l.file(), l.line()) } else { "?".into() });
    }));
}

/// `ok` and the result, or `panic` and its place.
fn run(o: &mut Out, f: impl FnOnce(&mut Out)) {
    let mut r = Out::default();
    match panic::catch_unwind(panic::AssertUnwindSafe(|| { f(&mut r); r })) {
        Ok(r) => { o.s("ok"); o.0.push_str(&r.0) }
        Err(_) => { o.s("panic"); o.s(&SITE.with(|s| s.borrow().clone())) }
    }
}

/// The names of the runs, in the order of the file.
pub const NAMES: [&str; 19] = [
    "lagrange_interpolate", "compute_inner_product", "evals_inner_product", "inner_product",
    "eval_polynomial", "truncated_powers", "batch_invert", "rotate_omega", "l_i_range",
    "expression", "lookup_chunks", "constraint_system", "query_index", "permutation_expressions",
    "lookup_expressions", "trash_expressions", "partially_evaluate_identities",
    "compute_linearization_commitment", "construct_intermediate_sets",
];

/// One run of one function on a random input, as a line of text.
pub fn line(name: &str, r: &mut Rng) -> String {
    let mut o = Out::default();
    o.s(name);
    macro_rules! end { ($f:expr) => {{ o.s("=>"); run(&mut o, $f) }} }
    match name {
        "lagrange_interpolate" => {
            let n = r.below(7);
            let mut p: Vec<Fq> = r.fes(n);
            if r.chance(80) { let mut q: Vec<Fq> = vec![]; for x in p { if !q.contains(&x) { q.push(x) } } p = q }
            let m = r.about(p.len());
            let e = r.fes(m);
            o.fs(&p); o.fs(&e);
            end!(|o| o.fs(&lagrange_interpolate(&p, &e)))
        }
        "compute_inner_product" => {
            let n = r.below(7); let m = r.about(n);
            let (a, b) = (r.fes(n), r.fes(m));
            o.fs(&a); o.fs(&b);
            end!(|o| o.f(&compute_inner_product(&a, &b)))
        }
        "evals_inner_product" => {
            let (n, w) = (r.below(5), r.below(5));
            let e: Vec<Vec<Fq>> = (0..n).map(|_| { let w = r.about(w); r.fes(w) }).collect();
            let m = r.about(n);
            let s = r.fes(m);
            o.list(&e, |o, l| o.fs(l)); o.fs(&s);
            end!(|o| o.fs(&evals_inner_product(&e, &s)))
        }
        "inner_product" => {
            let n = r.below(6); let m = r.about(n);
            let (a, b) = (r.fes(n), r.fes(m));
            o.fs(&a); o.fs(&b);
            end!(|o| o.f(&inner_product::<Fq, Fq>(&a, b.clone().into_iter())))
        }
        "eval_polynomial" => {
            let max = if r.chance(80) { 9 } else { 60 };
            let n = r.below(max);
            let (p, x) = (r.fes(n), r.fe());
            o.n(rayon::current_num_threads()); o.fs(&p); o.f(&x);
            end!(|o| o.f(&eval_polynomial(&p, x)))
        }
        "truncated_powers" => {
            let (b, n) = (r.fe(), r.below(9));
            o.f(&b); o.n(n);
            end!(|o| { o.fs(&powers(b).take(n).collect::<Vec<_>>()); o.fs(&truncated_powers(b).take(n).collect::<Vec<_>>()); o.f(&truncate(b)) })
        }
        "batch_invert" => {
            let n = r.below(7);
            let mut v = r.fes(n);
            o.fs(&v);
            end!(|o| { let all = v.iter_mut().batch_invert(); o.fs(&v); o.f(&all) })
        }
        "rotate_omega" => {
            let d = EvaluationDomain::<Fq>::new(3, 1 + r.below(20) as u32);
            let (v, i) = (r.fe(), r.i32());
            o.domain(&d); o.f(&v); o.i(i);
            end!(|o| o.f(&d.rotate_omega(v, Rotation(i))))
        }
        "l_i_range" => {
            let k = 1 + r.below(4) as u32;
            let d = EvaluationDomain::<Fq>::new(3, k);
            // sometimes a point of the domain, where the denominators can be 0
            let x = if r.chance(30) { d.get_omega().pow_vartime([r.below(1 << k) as u64]) } else { r.fe() };
            let xn = if r.chance(80) { x.pow_vartime([1u64 << k]) } else { r.fe() };
            let n = r.below(7);
            let l: Vec<i32> = if r.chance(60) { (-(n as i32)..=0).collect() } else { (0..n).map(|_| r.i32()).collect() };
            o.domain(&d); o.f(&x); o.f(&xn); o.list(&l, |o, i| o.i(*i));
            end!(|o| o.fs(&d.l_i_range(x, xn, l.clone())))
        }
        "expression" => {
            let z = r.sizes();
            let e = r.expr(z, 5);
            let (f, a, i, c) = (r.fes(z.fixed), r.fes(z.advice), r.fes(z.inst), r.fes(z.chal));
            o.expr(&e); o.fs(&f); o.fs(&a); o.fs(&i); o.fs(&c);
            o.s("=>"); o.n(e.degree()); o.n(e.contains_simple_selector() as usize);
            run(&mut o, |o| o.f(&e.evaluate(&|s| s, &|_| panic!(), &|q| f[q.index.unwrap()], &|q| a[q.index.unwrap()],
                &|q| i[q.index.unwrap()], &|h| c[h.index()], &|a| -a, &|a, b| a + b, &|a, b| a * b, &|a, s| a * s)))
        }
        "lookup_chunks" => {
            let z = r.sizes();
            let (b, d) = (r.batched(z), 1 + r.below(18));
            o.batched(&b); o.n(d);
            o.s("=>");
            run(&mut o, |o| o.n(b.nb_parallel_lookups_per_chunk(d)));
            run(&mut o, |o| o.n(b.degree_batched_argument(d)));
            run(&mut o, |o| o.n(b.num_chunks(d)));
            run(&mut o, |o| {
                let c = b.chunk_by_degree(d);
                o.n(c.num_chunks());
                o.list(c.input_expression_chunks(), |o, l| o.list(l, |o, l| o.exprs(l)));
                o.expr(&c.selector); o.exprs(&c.table_expressions)
            })
        }
        "constraint_system" => {
            let z = r.sizes();
            let mut c = r.cs(z);
            // near the number at which Rust refuses
            if r.chance(12) { c.num_advice_queries.push((1 << 31) - 3 - c.trashcans.len() - r.below(4)) }
            o.cs(&c);
            o.s("=>");
            o.n(c.permutation.required_degree());
            o.list(&c.trashcans, |o, t| o.n(t.required_degree()));
            o.n(c.num_simple_selectors());
            o.ns(&(0..8).map(|i| c.has_simple_selector_col(i) as usize).collect::<Vec<_>>());
            o.list(&c.phases().collect::<Vec<_>>(), |o, p| o.n(p.0 as usize));
            run(&mut o, |o| o.n(c.degree()));
            run(&mut o, |o| o.n(c.blinding_factors()))
        }
        "query_index" => {
            let z = r.sizes();
            let c = r.cs(z);
            let k = Column { index: r.below(4), column_type: r.any() };
            let k = if r.chance(60) && !c.permutation.columns.is_empty() { c.permutation.columns[r.below(c.permutation.columns.len())] } else { k };
            let t = if r.chance(70) { Rotation(0) } else { r.rot() };
            o.cs(&c); o.any(&k.column_type); o.n(k.index); o.i(t.0);
            end!(|o| o.n(c.get_any_query_index(k, t)))
        }
        "permutation_expressions" => {
            let z = r.sizes();
            let c = r.cs(z);
            let d = if r.chance(70) { 3 + r.below(5) } else { 2 + r.below(8) };
            let chunks = c.permutation.columns.len().div_ceil((d - 2).max(1));
            let (n, mut m) = (r.about(chunks), r.about(c.permutation.columns.len()));
            let (mut a, mut f, mut i) = (r.about(c.advice_queries.len()), r.about(c.fixed_queries.len()), r.about(c.instance_queries.len()));
            // several lists too short at once: then the second of the two products is the one that panics
            if r.chance(20) {
                (m, a, f, i) = (m.min(1), a / 2, f / 2, i / 2);
            }
            let (s, p) = (r.sets(n), r.fes(m));
            let (a, f, i, l) = (r.fes(a), r.fes(f), r.fes(i), r.fes(6));
            o.cs(&c); o.n(d); o.sets(&s); o.fs(&p); o.fs(&a); o.fs(&f); o.fs(&i); o.fs(&l);
            let vk = key(c, d, 2, vec![]);
            let common = permutation::verifier::CommonEvaluated { permutation_evals: p };
            end!(|o| o.fs(&permutation::expressions(&s, &vk, &vk.cs.permutation, &common, &a, &f, &i, l[0], l[1], l[2], l[3], l[4], l[5]).collect::<Vec<_>>()))
        }
        "lookup_expressions" => {
            let z = r.sizes();
            let mut b = r.batched(z);
            // chunking needs an input of degree at least 1
            b.input_expressions.push(vec![Expression::Product(Box::new(r.expr(z, 1)), Box::new(Expression::Instance(InstanceQuery { index: Some(0), column_index: 0, rotation: Rotation(0) })))]);
            // and a degree that leaves room for one input
            let most = b.input_expressions.iter().flatten().map(|e| e.degree()).max().unwrap();
            let c = b.chunk_by_degree(most + 2 + r.below(6));
            let e = r.lookup_evals(c.num_chunks());
            let (f, a, i, h, l) = (r.fes(z.fixed), r.fes(z.advice), r.fes(z.inst.max(1)), r.fes(z.chal), r.fes(5));
            o.expr(&c.selector); o.list(c.input_expression_chunks(), |o, l| o.list(l, |o, l| o.exprs(l))); o.exprs(&c.table_expressions);
            o.lookup_evals(&e); o.fs(&l); o.fs(&a); o.fs(&f); o.fs(&i); o.fs(&h);
            end!(|o| o.fs(&e.expressions(l[0], l[1], l[2], &c, l[3], l[4], &a, &f, &i, &h).collect::<Vec<_>>()))
        }
        "trash_expressions" => {
            let z = r.sizes();
            let t = r.trash(z);
            let e = trash::Evaluated { trash_eval: r.fe() };
            let (f, a, i, h, x) = (r.fes(z.fixed), r.fes(z.advice), r.fes(z.inst), r.fes(z.chal), r.fe());
            o.trash(&t); o.f(&e.trash_eval); o.f(&x); o.fs(&a); o.fs(&f); o.fs(&i); o.fs(&h);
            end!(|o| o.fs(&e.expressions(&t, x, &a, &f, &i, &h).collect::<Vec<_>>()))
        }
        "partially_evaluate_identities" => {
            let z = r.sizes();
            let mut c = r.cs(z);
            // one list of evaluations serves the gates and the permutation argument
            let (na, nf, ni) = (z.advice.max(c.advice_queries.len()), z.fixed.max(c.fixed_queries.len()), z.inst.max(c.instance_queries.len()));
            c.lookups.retain(|l| l.input_expressions.iter().flatten().any(|e| e.degree() > 0));
            let d = c.degree();
            let k = 1 + r.below(5) as u32;
            let proofs = if r.chance(85) { 1 } else { 2 };
            let columns = c.permutation.columns.len();
            let (f, h) = (r.fes(nf), r.fes(z.chal));
            let common = permutation::verifier::CommonEvaluated { permutation_evals: r.fes(columns) };
            let mut l = r.fes(7);
            if r.chance(20) { l[0] = Fq::ONE }
            o.cs(&c); o.n(d);
            let vk = key(c, d, k, vec![]);
            let (mut a, mut i, mut p, mut lo, mut tr) = (vec![], vec![], vec![], vec![], vec![]);
            for _ in 0..proofs {
                a.push(r.fes(na)); i.push(r.fes(ni));
                p.push(r.sets(columns.div_ceil(d - 2)));
                // an input of a high degree does not fit into a chunk: then Rust panics in the run below
                lo.push(vk.cs.lookups.iter().map(|b| r.lookup_evals(if b.nb_parallel_lookups_per_chunk(d) == 0 { 1 } else { b.num_chunks(d) })).collect::<Vec<_>>());
                tr.push(vk.cs.trashcans.iter().map(|_| trash::Evaluated { trash_eval: r.fe() }).collect::<Vec<_>>());
            }
            o.domain(&vk.domain); o.fs(&f); o.list(&i, |o, l| o.fs(l)); o.list(&a, |o, l| o.fs(l));
            o.list(&p, |o, s| o.sets(s)); o.list(&lo, |o, l| o.list(l, |o, e| o.lookup_evals(e)));
            o.list(&tr, |o, l| o.list(l, |o, e| o.f(&e.trash_eval)));
            o.fs(&common.permutation_evals); o.fs(&l); o.fs(&h);
            end!(|o| {
                let e = super::super::partially_evaluate_identities(&vk, &f, &i, &a, p.iter(), lo.iter().map(|l| l.iter()),
                    tr.iter().map(|l| l.iter()), &common, l[0], l[1], l[2], l[3], l[4], l[5], &h);
                o.list(&e, |o, (s, e)| { o.opt(*s); o.f(e) })
            })
        }
        "compute_linearization_commitment" => {
            // the points are small multiples of the generator; the line has the factors
            let n = r.below(5);
            let ids: Vec<usize> = (0..n).map(|_| r.below(4)).collect();
            let limbs: Vec<usize> = (0..r.below(4)).map(|_| r.below(4)).collect();
            let g = |l: &[usize]| l.iter().map(|i| G1::generator() * Fq::from(*i as u64)).collect::<Vec<_>>();
            let e: Vec<(Option<usize>, Fq)> = (0..r.below(8)).map(|_| (if n > 0 && r.chance(60) { Some(r.below(n)) } else if r.chance(2) { Some(n) } else { None }, r.fe())).collect();
            let l = r.fes(4);
            o.ns(&ids); o.ns(&limbs); o.list(&e, |o, (s, e)| { o.opt(*s); o.f(e) }); o.fs(&l);
            let vk = key(ConstraintSystem::default(), 3, 1, g(&ids));
            let limbs = g(&limbs);
            let names: HashMap<Vec<u8>, usize> = (0..4).map(|i| (group::GroupEncoding::to_bytes(&g(&[i])[0]).as_ref().to_vec(), i)).collect();
            end!(|o| {
                let q = linearization::verifier::compute_linearization_commitment(e.clone(), &vk, l[0], &l[1], &l[2], &l[3], &limbs);
                let CommitmentReference::Linear(p, s, b) = &q.commitment else { panic!("not linear") };
                o.f(&q.point); o.label(&q.commitment_label);
                o.list(p, |o, p| o.n(names[group::GroupEncoding::to_bytes(*p).as_ref()]));
                o.fs(s); o.list(b, |o, l| o.label(l)); o.f(&q.eval)
            })
        }
        "construct_intermediate_sets" => {
            // five places in memory; two of them hold the same point
            let store: Vec<G1> = [1u64, 2, 2, 3, 0].iter().map(|i| G1::generator() * Fq::from(*i)).collect();
            let value = [1usize, 2, 2, 3, 0];
            let points: Vec<Fq> = { let n = 1 + r.below(4); r.fes(n) };
            let mut q: Vec<VerifierQuery<Fq, CS>> = vec![];
            // most often no commitment is queried twice at one point, which is Rust's only error
            let mut seen: Vec<(Fq, usize)> = vec![];
            let n = r.below(10);
            o.n(n);
            for _ in 0..n {
                let (mut p, mut i) = (points[r.below(points.len())], r.below(5));
                for _ in 0..r.below(12) {
                    if seen.contains(&(p, i)) { (p, i) = (points[r.below(points.len())], r.below(5)) }
                }
                let (l, e) = (r.label(), r.fe());
                o.f(&p); o.label(&l); o.f(&e);
                if r.chance(85) {
                    seen.push((p, i));
                    o.s("o"); o.n(i); o.n(value[i]);
                    q.push(VerifierQuery::new(p, l, &store[i], e));
                } else {
                    let k = r.below(3);
                    let (i, s): (Vec<usize>, Vec<Fq>) = ((0..k).map(|_| r.below(5)).collect(), (0..k).map(|_| Fq::from(r.below(2) as u64)).collect());
                    let b: Vec<CommitmentLabel> = (0..k).map(|_| r.label()).collect();
                    o.s("l"); o.ns(&i.iter().map(|i| value[*i]).collect::<Vec<_>>()); o.fs(&s); o.list(&b, |o, l| o.label(l));
                    q.push(VerifierQuery::new_linear(p, l, i.iter().map(|i| &store[*i]).collect(), s, b, e));
                }
            }
            o.s("=>");
            let mut err = false;
            let mut res = Out::default();
            run(&mut res, |o| match construct_intermediate_sets(&q) {
                Err(_) => err = true,
                Ok((c, p)) => {
                    o.list(&c, |o, c| {
                        o.label(&c.commitment_label);
                        match &c.commitment {
                            CommitmentReference::OnePiece(p) => { o.s("o"); o.n(store.iter().position(|s| std::ptr::eq(s, *p)).unwrap()) }
                            CommitmentReference::Linear(p, s, _) => {
                                o.s("l"); o.list(p, |o, p| o.n(value[store.iter().position(|s| s == *p).unwrap()])); o.fs(s)
                            }
                        }
                        o.n(c.set_index); o.ns(&c.point_indices); o.fs(&c.evals)
                    });
                    o.list(&p, |o, l| o.fs(l))
                }
            });
            if err { o.s("err") } else { o.0.push_str(&res.0) }
        }
        _ => panic!("no such run: {name}"),
    }
    o.0.pop();
    o.0
}
