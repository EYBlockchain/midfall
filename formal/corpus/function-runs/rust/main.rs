//! `function-runs SEED N [NAME...]`: N random runs of each function (of all without a name), one line each.
use std::io::Write;

use midnight_proofs::plonk::function_runs::{catch_places, line, Rng, NAMES};

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let (seed, n): (u64, usize) = (a[0].parse().unwrap(), a[1].parse().unwrap());
    catch_places();
    let mut out = std::io::BufWriter::new(std::io::stdout());
    for (i, name) in NAMES.iter().enumerate() {
        if a.len() > 2 && !a[2..].iter().any(|b| b == name) {
            continue;
        }
        let mut r = Rng(seed.wrapping_mul(1_000_003).wrapping_add(i as u64));
        for _ in 0..n {
            writeln!(out, "{}", line(name, &mut r)).unwrap();
        }
    }
}
