#!/usr/bin/env python3
"""Plants one error at a time in a copy of the Rust workspace, and checks that the runs notice it.

    plant.py <work folder of make.sh> <midfall-function-runs> [parts]

For each entry of ERRORS: change the one place in the copy, build, write the same number of runs as
`runs.txt` with the same seed, and let the Lean port judge them. The port follows the right Rust, so
at least one run must differ. The shortest such run of each error is written to `wrong.txt`, next to
this file, with the change above it. Exit code 0 if every error is noticed; otherwise nothing is written.
CARGO_HOME must have the sources of the crates, as for make.sh.

An error is `(file, old text, new text)`. The old text occurs exactly once in the file.
"""
import concurrent.futures as cf, os, pathlib, shutil, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
A, C, L = "utils/arithmetic.rs", "plonk/circuit.rs", "plonk/logup.rs"
P, T, M = "plonk/permutation.rs", "plonk/trash.rs", "plonk/mod.rs"
V, U, Q, D = "plonk/linearization/verifier.rs", "poly/kzg/utils.rs", "poly/query.rs", "poly/domain.rs"
MAX = ".max()\n            .unwrap_or(1);\n\n"
# only the changed parts are compiled again; about a minute for all errors
ENV = dict(os.environ, CARGO_PROFILE_RELEASE_INCREMENTAL="true", CARGO_BUILD_JOBS="3",
           PATH=os.environ["PATH"] + ":" + str(pathlib.Path.home() / ".cargo/bin"))
ENV.pop("CARGO_TARGET_DIR", None)
ERRORS = [
    (A, "poly.iter().rev().fold(F::ZERO, |acc, coeff| acc * point + coeff)",
        "poly.iter().fold(F::ZERO, |acc, coeff| acc * point + coeff)"),
    (A, "point.pow_vartime([start as u64, 0, 0, 0])", "point.pow_vartime([chunk_idx as u64, 0, 0, 0])"),
    (A, "acc += (*a) * (*b);", "acc -= (*a) * (*b);"),
    (A, "assert_eq!(a.len(), b.len());", ""),
    (A, "assert_eq!(points.len(), evals.len());", ""),
    (A, "assert!(!sorted_points.windows(2).any(|w| w[0] == w[1]));", ""),
    (A, "if points.len() == 1 {", "if points.len() <= 1 {"),
    (A, "*a * (-denom * x_k) + *b * denom", "*a * (denom * x_k) + *b * denom"),
    (A, "denom.push(*x_j - x_k);", "denom.push(*x_k - x_j);"),
    (A, "F::NUM_BITS.div_ceil(8).div_ceil(2) as usize", "F::NUM_BITS.div_ceil(8).div_ceil(2) as usize - 1"),
    (A, "std::iter::successors(Some(F::ONE),", "std::iter::successors(Some(base),"),
    (A, "        .iter()\n        .zip(scalars)\n", "        .iter()\n        .rev()\n        .zip(scalars)\n"),
    (A, "vec![F::ZERO; evals_set[0].len()]", "vec![F::ZERO; evals_set.last().unwrap().len()]"),
    (A, "res[i] += poly_evals[i] * s;", "res[i] = res[i] * s + poly_evals[i];"),
    (D, "self.get_omega_inv().pow_vartime", "self.get_omega().pow_vartime"),
    (D, "(xn - F::ONE) * self.barycentric_weight", "(F::ONE - xn) * self.barycentric_weight"),
    (D, "*result = self.rotate_omega(*result * common, rotation);", "*result = *result * common; let _ = rotation;"),
    (C, "Expression::Challenge(_) => 0,\n            Expression::Negated(poly) => poly.degree(),",
        "Expression::Challenge(_) => 1,\n            Expression::Negated(poly) => poly.degree(),"),
    (C, "Expression::Sum(a, b) => max(a.degree(), b.degree()),", "Expression::Sum(a, _) => a.degree(),"),
    (C, "Expression::Product(a, b) => a.degree() + b.degree(),", "Expression::Product(a, b) => max(a.degree(), b.degree()),"),
    (C, "&|selector| selector.is_simple(),\n            &|_| false,\n            &|_| false,\n            &|_| false,\n            &|_| false,\n            &|a| a,",
        "&|_| true,\n            &|_| false,\n            &|_| false,\n            &|_| false,\n            &|_| false,\n            &|a| a,"),
    (C, "f.is_simple() && f.col_idx() == Some(col_idx)", "f.col_idx() == Some(col_idx)"),
    (C, "self.selector_flags.iter().filter(|f| f.is_simple()).count()", "self.selector_flags.len()"),
    (C, "(0..=max_phase).map(sealed::Phase)", "(0..max_phase).map(sealed::Phase)"),
    (C, "            self.minimum_degree,\n        ]", "        ]"),
    (C, "            self.trashcans.iter().map(|l| l.required_degree()).max(),\n", ""),
    (C, "*[degree_without_lookup, degree].iter().max().unwrap()", "degree"),
    (C, "std::cmp::max(3, factors)", "std::cmp::max(2, factors)"),
    (C, "let factors = factors + self.trashcans.len();", ""),
    (C, "l.num_chunks(self.degree())", "l.input_expressions.len()"),
    (C, "let factors = factors + 1;\n\n        // Add an additional blinding factor as a security margin", "// Add an additional blinding factor as a security margin"),
    (C, "if factors > i32::MAX as usize {", "if factors >= i32::MAX as usize {"),
    (C, "get_advice_query_index(&self, column: Column<Advice>, at: Rotation) -> usize {\n        for (index, advice_query) in self.advice_queries.iter().enumerate() {\n            if advice_query == &(column, at)",
        "get_advice_query_index(&self, column: Column<Advice>, at: Rotation) -> usize {\n        for (index, advice_query) in self.advice_queries.iter().enumerate() {\n            if advice_query.0 == column && at.0 < 9"),
    (C, "get_fixed_query_index(&self, column: Column<Fixed>, at: Rotation) -> usize {\n        for (index, fixed_query) in self.fixed_queries.iter().enumerate() {\n            if fixed_query == &(column, at)",
        "get_fixed_query_index(&self, column: Column<Fixed>, at: Rotation) -> usize {\n        for (index, fixed_query) in self.fixed_queries.iter().enumerate() {\n            if fixed_query.0 == column && at.0 < 9"),
    (C, "get_instance_query_index(&self, column: Column<Instance>, at: Rotation) -> usize {\n        for (index, instance_query) in self.instance_queries.iter().enumerate() {\n            if instance_query == &(column, at)",
        "get_instance_query_index(&self, column: Column<Instance>, at: Rotation) -> usize {\n        for (index, instance_query) in self.instance_queries.iter().enumerate() {\n            if instance_query.1 == at && column.index < 99"),
    (L, "let max_degree = (cs_degree - 1).next_power_of_two() + 1;", "let max_degree = cs_degree;"),
    (L, MAX + "        // The dominating", MAX.replace("(1)", "(2)") + "        // The dominating"),
    (L, "let accumulator_constraint_degree = 2 +", "let accumulator_constraint_degree = 1 +"),
    (L, "            .next_power_of_two()\n            + 1", "            + 1"),
    (L, "self.table_expressions.iter().map(|e| e.degree()).max()", "self.table_expressions.iter().map(|e| e.degree()).min()"),
    (L, "let active_rows = F::ONE - (l_last + l_blind);", "let active_rows = F::ONE - (l_last + l_blind + l_0);"),
    (L, "|acc, eval| acc * theta + eval", "|acc, eval| acc * beta + eval"),
    (L, "let boundary = (l_0 + l_last) *", "let boundary = l_0 *"),
    (L, "helper_eval * product - sum", "helper_eval * product + sum"),
    (L, "product * f.invert().unwrap()", "product * f.invert().unwrap_or(F::ZERO)"),
    (L, "- selector * sum_helpers", "- sum_helpers"),
    (L, "* (compressed_table + beta)", "* compressed_table"),
    (L, "+ self.multiplicities_eval;", "- self.multiplicities_eval;"),
    (P, "        3\n", "        4\n"),
    (P, "let chunk_len = vk.cs_degree - 2;", "let chunk_len = vk.cs_degree - 1;"),
    (P, "sets.first()", "sets.last()"),
    (P, "                * &l_last\n", "                * &l_0\n"),
    (P, "                .skip(1)\n", ""),
    (P, "([(chunk_index * chunk_len) as u64])", "([chunk_index as u64])"),
    (P, "current_delta *= &F::DELTA;", "current_delta = current_delta;"),
    (P, "F::ONE - &(l_last + &l_blind)", "F::ONE - &l_last"),
    (P, "let mut left = set.permutation_product_next_eval;", "let mut left = set.permutation_product_eval;"),
    (P, "(eval + &(beta * permutation_eval) + &gamma)", "(eval + &(gamma * permutation_eval) + &beta)"),
    (T, "max(2, degrees.max().unwrap_or(0))", "max(3, degrees.max().unwrap_or(0))"),
    (T, "acc * &trash_challenge + &eval", "acc + eval * &trash_challenge"),
    (T, "(F::ONE - q) * self.trash_eval", "q * self.trash_eval"),
    (M, "let l_0 = l_evals[1 + blinding_factors];", "let l_0 = l_evals[blinding_factors];"),
    (M, "l_evals[1..(1 + blinding_factors)]", "l_evals[0..(1 + blinding_factors)]"),
    (M, "                                    .filter(|s| s.is_simple())\n", ""),
    (M, "                                    .next(),\n", "                                    .last(),\n"),
    (V, "let mut splitting_pow = F::ONE - *xn;", "let mut splitting_pow = *xn - F::ONE;"),
    (V, "splitting_pow *= splitting_factor;", "splitting_pow = splitting_pow + splitting_factor;"),
    (V, "expressions.iter().rev().for_each", "expressions.iter().for_each"),
    (V, "expected_eval -= eval;", "expected_eval += eval;"),
    (V, "identities_labels.push(CommitmentLabel::Fixed(col_idx));", "identities_labels.push(CommitmentLabel::NoLabel);"),
    (U, "return Err(Error::DuplicatedQuery);", ""),
    (U, "point_index_set.iter().position(|i| i == point_index)", "point_index_set.iter().rev().position(|i| i == point_index)"),
    (U, "or_insert(num_sets);", "or_insert(0);"),
    (U, "for &point_idx in point_idx_set {", "for &point_idx in point_idx_set.iter().rev() {"),
    (Q, ") => std::ptr::eq(self_com, other_com),", ") => self_com == other_com,"),
    (Q, "(self_points == other_points) && (self_scalars == other_scalars)", "self_points == other_points"),
]


def part(i, parts, work, judge, seed, n):
    """The errors i, i + parts, …, in a copy of the work folder of their own."""
    w = work / f"part{i}"
    shutil.rmtree(w, ignore_errors=True)
    # `-c`: the copy shares its blocks with the original (macOS); a plain copy elsewhere
    flags = ["-cpR"] if sys.platform == "darwin" else ["-a"]
    w.mkdir()
    for d in ("rust", "target"): subprocess.run(["cp", *flags, str(work / d), str(w / d)], check=True)
    out = []
    for k in range(i, len(ERRORS), parts):
        name, old, new = ERRORS[k]
        f = w / "rust/proofs/src" / name
        text = f.read_text()
        if text.count(old) != 1:
            out.append((k, f"the old text occurs {text.count(old)} times", None)); continue
        f.write_text(text.replace(old, new))
        b = subprocess.run(["cargo", "build", "--offline", "--release", "-p", "function-runs", "--target-dir",
                            str(w / "target")], cwd=w / "rust", env=ENV, text=True, capture_output=True)
        if b.returncode:
            out.append((k, "it does not compile: " + b.stderr[-400:], None))
        else:
            r = subprocess.run([str(w / "target/release/function-runs"), seed, n], text=True, capture_output=True)
            (w / "runs.txt").write_text(r.stdout)
            d = subprocess.run([judge, "--list", str(w / "runs.txt")], text=True, capture_output=True).stdout
            lines = d.splitlines()
            out.append((k, None, lines))
        f.write_text(text)
    shutil.rmtree(w)
    return out


def main():
    work, judge = pathlib.Path(sys.argv[1]).resolve(), str(pathlib.Path(sys.argv[2]).resolve())
    parts = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    seed, n = (HERE / "runs.args").read_text().split()
    with cf.ThreadPoolExecutor(parts) as pool:
        jobs = [pool.submit(part, i, parts, work, judge, seed, n) for i in range(parts)]
        found = sorted(x for j in jobs for x in j.result())
    bad, text = 0, []
    for k, problem, lines in found:
        name, old, new = ERRORS[k]
        short = lambda s: " ".join(s.split()) or "(nothing)"
        what = f"{name}: `{short(old)}` -> `{short(new)}`"
        if problem or not lines:
            bad += 1
            print(f"FAIL {k} {what}: {problem or 'no run differs'}")
            continue
        print(f"ok   {k} {what}: {len(lines)} runs differ")
        text += [f"# {what}", min(lines, key=len)]
    print(f"{len(found) - bad} of {len(ERRORS)} errors are noticed")
    if bad or len(found) != len(ERRORS):
        print("wrong.txt is not written")
        return 1
    (HERE / "wrong.txt").write_text("\n".join(text) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
