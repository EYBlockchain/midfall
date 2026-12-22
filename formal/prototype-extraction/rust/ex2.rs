//! Scratch file of the prototype: one wrapper per unchanged function of option C.
#![allow(missing_docs, dead_code, missing_debug_implementations, clippy::all)]
use ff::{Field, PrimeField};
use super::{logup, permutation, trash, ConstraintSystem, Expression, VerifyingKey};
use crate::poly::commitment::PolynomialCommitmentScheme;
pub fn reqdeg(p: &permutation::Argument) -> usize { p.required_degree() }
pub fn nbpar<F: Field>(b: &logup::BatchedArgument<F>, d: usize) -> usize { b.nb_parallel_lookups_per_chunk(d) }
pub fn degbat<F: Field>(b: &logup::BatchedArgument<F>, d: usize) -> usize { b.degree_batched_argument(d) }
pub fn numch<F: Field>(b: &logup::BatchedArgument<F>, d: usize) -> usize { b.num_chunks(d) }
pub fn chunkby<F: Field>(b: &logup::BatchedArgument<F>, d: usize) -> logup::ChunkedArgument<F> { b.chunk_by_degree(d) }
pub fn csdeg<F: Field>(c: &ConstraintSystem<F>) -> usize { c.degree() }
pub fn blind<F: Field>(c: &ConstraintSystem<F>) -> usize { c.blinding_factors() }
pub fn lagr<F: Field + Ord>(p: &[F], e: &[F]) -> Vec<F> { crate::utils::arithmetic::lagrange_interpolate(p, e) }
pub fn evin<F: PrimeField>(p: &[Vec<F>], e: &[F]) -> Vec<F> { crate::utils::arithmetic::evals_inner_product(p, e) }
pub fn trashx<F: PrimeField>(s: &trash::Evaluated<F>, a: &trash::Argument<F>, t: F, ad: &[F], fi: &[F], i: &[F], ch: &[F]) -> Vec<F> { s.expressions(a, t, ad, fi, i, ch).collect() }
pub fn permx<F: PrimeField, CS: PolynomialCommitmentScheme<F>>(sets: &[permutation::Evaluated<F>], vk: &VerifyingKey<F, CS>, p: &permutation::Argument, common: &permutation::verifier::CommonEvaluated<F>, ad: &[F], fi: &[F], i: &[F], l: &[F]) -> Vec<F> {
    permutation::expressions(sets, vk, p, common, ad, fi, i, l[0], l[1], l[2], l[3], l[4], l[5]).collect()
}
pub fn lookx<F: PrimeField>(s: &logup::Evaluated<F>, a: &logup::ChunkedArgument<F>, l: &[F], ad: &[F], fi: &[F], i: &[F], ch: &[F]) -> Vec<F> {
    s.expressions(l[0], l[1], l[2], a, l[3], l[4], ad, fi, i, ch).collect()
}
pub fn qidx<F: Field>(c: &ConstraintSystem<F>, k: super::Column<super::Advice>, at: crate::poly::Rotation) -> usize { c.get_advice_query_index(k, at) }
pub fn hassel<F: Field>(c: &ConstraintSystem<F>, i: usize) -> bool { c.has_simple_selector_col(i) }
