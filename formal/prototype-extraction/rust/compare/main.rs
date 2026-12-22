use midnight_curves::Fq;
use midnight_proofs::{extract::{copy_sets, SlotQuery}, poly::kzg::real_sets};
fn lcg(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 32 }
fn main() {
    let (mut s, mut ok, mut bad, mut seen) = (7u64, 0, 0, 0);
    let n = 200_000;
    for _ in 0..n {
        let k = lcg(&mut s) % 9;
        let q: Vec<_> = (0..k).map(|_| SlotQuery { point: Fq::from(lcg(&mut s) % 4), slot: (lcg(&mut s) % 5) as usize, eval: Fq::from(lcg(&mut s)) }).collect();
        let (a, b) = (real_sets(&q), copy_sets(&q));
        if a.is_some() { ok += 1 }
        if a != b { bad += 1 }
        // control: the copy with two queries exchanged must be noticed
        let mut r = q.clone();
        if r.len() > 1 { r.swap(0, 1); if copy_sets(&r) != a { seen += 1 } }
    }
    println!("{n} inputs, {ok} grouped, {} refused, {bad} differences; control: {seen} inputs show an exchanged query", n - ok);
}
