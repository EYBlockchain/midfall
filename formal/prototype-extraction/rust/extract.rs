//! Scratch file of the prototype: wrappers of unchanged functions, and rewritten forms.
#![allow(missing_docs, dead_code, missing_debug_implementations, clippy::all)]

use std::io;

use ff::{Field, PrimeField, WithSmallOrderMulGroup};

use crate::{
    plonk::{ConstraintSystem, Expression},
    poly::{query::Query, CommitmentLabel, EvaluationDomain, Rotation},
    transcript::{Hashable, Transcript},
};

// ---- wrappers: the function itself is the real one ----
pub fn rotate_omega_w<F: WithSmallOrderMulGroup<3>>(d: &EvaluationDomain<F>, v: F, r: Rotation) -> F {
    d.rotate_omega(v, r)
}
pub fn l_i_range_w<F: WithSmallOrderMulGroup<3>>(
    d: &EvaluationDomain<F>, x: F, xn: F, r: core::ops::RangeInclusive<i32>,
) -> Vec<F> {
    d.l_i_range(x, xn, r)
}
pub fn degree_w<F: PrimeField>(e: &Expression<F>) -> usize {
    e.degree()
}
/// `Expression::evaluate` with one use of each argument.
pub fn evaluate_w<F: Field>(e: &Expression<F>, fixed: &[F], advice: &[F], inst: &[F], ch: &[F]) -> F {
    e.evaluate(
        &|c| c,
        &|_| panic!(),
        &|q| fixed[q.index.unwrap()],
        &|q| advice[q.index.unwrap()],
        &|q| inst[q.index.unwrap()],
        &|c| ch[c.index()],
        &|a| -a,
        &|a, b| a + b,
        &|a, b| a * b,
        &|a, s| a * s,
    )
}

// ---- rewritten: iterator chain to loop ----
pub fn read_n_loop<C, T>(transcript: &mut T, n: usize) -> io::Result<Vec<C>>
where
    T: Transcript,
    C: Hashable<T::Hash>,
{
    let mut out = Vec::new();
    for _ in 0..n {
        out.push(transcript.read()?);
    }
    Ok(out)
}

pub fn batch_invert_in_place<F: Field>(v: &mut [F]) {
    use ff::BatchInvert;
    v.iter_mut().batch_invert();
}

pub fn l_i_range_loop<F: WithSmallOrderMulGroup<3>>(
    d: &EvaluationDomain<F>, x: F, xn: F, w: F, lo: i32, hi: i32,
) -> Vec<F> {
    let mut results: Vec<F> = Vec::new();
    let mut i = lo;
    while i <= hi {
        let result = x - d.rotate_omega(F::ONE, Rotation(i));
        results.push(result);
        i += 1;
    }
    batch_invert_in_place(&mut results);
    let common = (xn - F::ONE) * w;
    for j in 0..results.len() {
        results[j] = d.rotate_omega(results[j] * common, Rotation(lo + j as i32));
    }
    results
}

// ---- the insertion loop of verifier.rs:408-412 ----
pub fn insert_ones_cs<F: Field>(cs: &ConstraintSystem<F>, fixed_evals: &mut Vec<F>) {
    for (idx, (col, _)) in cs.fixed_queries().iter().enumerate() {
        if cs.has_simple_selector_col(col.index()) {
            fixed_evals.insert(idx, F::ONE)
        }
    }
}
pub fn insert_ones<F: Field>(simple: &[bool], fixed_evals: &mut Vec<F>) {
    for idx in 0..simple.len() {
        if simple[idx] {
            fixed_evals.insert(idx, F::ONE)
        }
    }
}

// ---- construct_intermediate_sets, rewritten: maps to lists of pairs, chains to loops ----
pub struct Map<K, V>(pub Vec<(K, V)>);

pub fn map_get<K: PartialEq, V: Copy>(m: &Map<K, V>, k: &K) -> Option<V> {
    let mut i = 0;
    while i < m.0.len() {
        if m.0[i].0 == *k {
            return Some(m.0[i].1);
        }
        i += 1;
    }
    None
}
pub fn map_entry_or_insert<K: PartialEq, V: Copy>(m: &mut Map<K, V>, k: K, v: V) -> V {
    match map_get(m, &k) {
        Some(w) => w,
        None => {
            m.0.push((k, v));
            v
        }
    }
}
/// `BTreeSet::insert`, on an ascending list.
pub fn set_insert(s: &mut Vec<usize>, x: usize) {
    let mut i = 0;
    while i < s.len() && s[i] < x {
        i += 1;
    }
    if i == s.len() {
        s.push(x);
    } else if s[i] != x {
        s.insert(i, x);
    }
}
pub fn position(v: &[usize], x: usize) -> Option<usize> {
    let mut i = 0;
    while i < v.len() {
        if v[i] == x {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub struct CommitmentDataX<E, C> {
    pub commitment_label: CommitmentLabel,
    pub commitment: C,
    pub set_index: usize,
    pub point_indices: Vec<usize>,
    pub evals: Vec<E>,
}
pub fn position_com<E, C: PartialEq>(m: &[CommitmentDataX<E, C>], c: &C) -> Option<usize> {
    let mut i = 0;
    while i < m.len() {
        if m[i].commitment == *c {
            return Some(i);
        }
        i += 1;
    }
    None
}
pub fn to_set(v: &[usize]) -> Vec<usize> {
    let mut s = Vec::new();
    for i in 0..v.len() {
        set_insert(&mut s, v[i]);
    }
    s
}
pub fn zeros<E: Clone + Default>(n: usize) -> Vec<E> {
    let mut v = Vec::new();
    for _ in 0..n {
        v.push(E::default());
    }
    v
}
pub fn store_eval<E: Clone, C: PartialEq>(
    m: &mut Vec<CommitmentDataX<E, C>>, c: &C, set_index: usize, pos: usize, eval: &E,
) {
    for i in 0..m.len() {
        if *c == m[i].commitment {
            m[i].set_index = set_index;
            m[i].evals[pos] = eval.clone();
        }
    }
}
pub enum GroupError {
    DuplicatedQuery,
}
pub struct QueryX<F, C> {
    pub point: F,
    pub commitment: C,
    pub commitment_label: CommitmentLabel,
    pub eval: F,
}

pub fn construct_intermediate_sets_x<F: Field, C: PartialEq + Clone>(
    queries: &[QueryX<F, C>],
) -> Result<(Vec<CommitmentDataX<F, C>>, Vec<Vec<F>>), GroupError> {
    let mut commitment_map: Vec<CommitmentDataX<F, C>> = Vec::new();
    let mut point_index_map: Map<F, usize> = Map(Vec::new());
    for qi in 0..queries.len() {
        let query = &queries[qi];
        let num_points = point_index_map.0.len();
        let point_idx = map_entry_or_insert(&mut point_index_map, query.point, num_points);
        match position_com(&commitment_map, &query.commitment) {
            Some(pos) => {
                if position(&commitment_map[pos].point_indices, point_idx).is_some() {
                    return Err(GroupError::DuplicatedQuery);
                }
                commitment_map[pos].point_indices.push(point_idx);
            }
            None => {
                let mut point_indices = Vec::new();
                point_indices.push(point_idx);
                commitment_map.push(CommitmentDataX {
                    commitment_label: query.commitment_label.clone(),
                    commitment: query.commitment.clone(),
                    set_index: 0,
                    point_indices,
                    evals: Vec::new(),
                });
            }
        }
    }

    let mut point_idx_sets: Map<Vec<usize>, usize> = Map(Vec::new());
    let mut commitment_sets: Vec<Vec<usize>> = Vec::new();
    for i in 0..commitment_map.len() {
        let set = to_set(&commitment_map[i].point_indices);
        commitment_sets.push(set.clone());
        let num_sets = point_idx_sets.0.len();
        map_entry_or_insert(&mut point_idx_sets, set, num_sets);
    }
    for i in 0..commitment_map.len() {
        let len = commitment_map[i].point_indices.len();
        commitment_map[i].evals = zeros(len);
    }
    for qi in 0..queries.len() {
        let query = &queries[qi];
        let point_index = map_get(&point_index_map, &query.point).unwrap();
        let pos = position_com(&commitment_map, &query.commitment).unwrap();
        let set = &commitment_sets[pos];
        assert!(!set.is_empty());
        let set_index = map_get(&point_idx_sets, set).unwrap();
        let point_index_in_set = position(set, point_index).unwrap();
        store_eval(&mut commitment_map, &query.commitment, set_index, point_index_in_set, &query.eval);
    }
    let mut point_sets: Vec<Vec<F>> = Vec::new();
    for s in 0..point_idx_sets.0.len() {
        // the sets have the numbers 0, 1, 2, … in the order of insertion
        let set = &point_idx_sets.0[s].0;
        point_sets.push(points_of(&point_index_map, set));
    }
    Ok((commitment_map, point_sets))
}
pub fn points_of<F: Field>(points: &Map<F, usize>, set: &[usize]) -> Vec<F> {
    let mut v = Vec::new();
    for j in 0..set.len() {
        // the points have the numbers 0, 1, 2, … in the order of insertion
        v.push(points.0[set[j]].0);
    }
    v
}

/// The real function, reached with a query type of the prototype.
#[derive(Debug, Clone)]
pub struct SlotQuery<F: Field> {
    pub point: F,
    pub slot: usize,
    pub eval: F,
}
impl<F: Field> Query<F> for SlotQuery<F> {
    type Commitment = usize;
    type Eval = F;
    fn get_point(&self) -> F {
        self.point
    }
    fn get_eval(&self) -> F {
        self.eval
    }
    fn get_commitment(&self) -> usize {
        self.slot
    }
    fn get_commitment_label(&self) -> CommitmentLabel {
        CommitmentLabel::NoLabel
    }
}
#[derive(Default, Debug, Clone, PartialEq)]
pub struct Unused;
pub fn copy_sets<F: Field>(
    q: &[SlotQuery<F>],
) -> Option<(Vec<(usize, usize, Vec<usize>, Vec<F>)>, Vec<Vec<F>>)> {
    let q: Vec<QueryX<F, usize>> = q
        .iter()
        .map(|q| QueryX { point: q.point, commitment: q.slot, commitment_label: CommitmentLabel::NoLabel, eval: q.eval })
        .collect();
    construct_intermediate_sets_x(&q).ok().map(|(c, p)| {
        (c.into_iter().map(|c| (c.commitment, c.set_index, c.point_indices, c.evals)).collect(), p)
    })
}
