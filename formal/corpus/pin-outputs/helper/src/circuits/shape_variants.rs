//! The seven shapes of `shapes.rs` (copied from the pin's own tests), each with **one parameter
//! changed**: one of its seven switches turned over, the size of the domain one larger, or other
//! constants (the tag and the seed). The circuit is the one of `shapes.rs`, included as it is.
include!("shapes.rs");

/// The switches of `ShapeFuzzSpec`, by the names used in the keys.
const FLAGS: [&str; 7] = ["next-rotation", "second-phase", "permutation", "lookup", "additive-selector", "complex-selector", "fixed-scale"];

fn flip(s: ShapeFuzzSpec, i: usize) -> ShapeFuzzSpec {
    let mut t = s;
    match i {
        0 => t.next_rotation ^= true,
        1 => t.second_phase ^= true,
        2 => t.permutation ^= true,
        3 => t.lookup ^= true,
        4 => t.additive_selector ^= true,
        5 => t.complex_selector ^= true,
        _ => t.fixed_scale ^= true,
    }
    t
}

fn switches(s: &ShapeFuzzSpec) -> [bool; 7] {
    [s.next_rotation, s.second_phase, s.permutation, s.lookup, s.additive_selector, s.complex_selector, s.fixed_scale]
}

/// The seven recorded shapes, to leave out keys equal to theirs.
pub fn recorded() -> Vec<(String, u32, impl Circuit<F> + Clone, F)> {
    supported_shape_evm_cases().iter().map(|c| {
        let circuit = ShapeFuzzCircuit::new(c.spec, c.seed);
        let public = circuit.public_instance();
        (c.name.to_string(), c.k, circuit, public)
    }).collect()
}

/// The changed shapes: name, `k`, circuit, public input, and a description.
pub fn variants() -> Vec<(String, u32, impl Circuit<F> + Clone, F, String)> {
    let cases = supported_shape_evm_cases();
    let known: Vec<[bool; 7]> = cases.iter().map(|c| switches(&c.spec)).collect();
    let mut seen = std::collections::BTreeSet::new();
    let mut out = vec![];
    let mut add = |name: String, k: u32, spec: ShapeFuzzSpec, seed: u64, what: String| {
        let circuit = ShapeFuzzCircuit::new(spec, seed);
        let public = circuit.public_instance();
        out.push((name, k, circuit, public, format!("{what}\nk {k}\nseed {seed}\nspec {spec:?}\n")));
    };
    for (i, c) in cases.iter().enumerate() {
        for f in 0..7 {
            let s = flip(c.spec, f);
            if known.contains(&switches(&s)) || !seen.insert(switches(&s)) { continue }
            add(format!("variant-{}-flip-{}", i + 1, FLAGS[f]), c.k, s, c.seed,
                format!("shape {} ({}) with the switch {} turned over", i + 1, c.name, FLAGS[f]));
        }
        add(format!("variant-{}-k{}", i + 1, c.k + 1), c.k + 1, c.spec, c.seed,
            format!("shape {} ({}) with k one larger", i + 1, c.name));
        let mut s = c.spec;
        s.tag += 100;
        add(format!("variant-{}-tag{}", i + 1, s.tag), c.k, s, c.seed + 1000,
            format!("shape {} ({}) with another tag and seed", i + 1, c.name));
    }
    out
}
