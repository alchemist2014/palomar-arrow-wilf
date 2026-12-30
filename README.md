# The arrow patterns (12;3->3) and (23;1->1) are arrow-Wilf-equivalent

A Lean 4 proof that the counts |S_n(12;3->3)| and |S_n(23;1->1)| agree for every n >= 1.
Zhou and Yu (arXiv:2609.29392) give the two counts as different double sums (Theorems 3.1
and 5.5) and leave the equality open. Here `A n` and `B n` are the two right-hand sides.

- `arrow_wilf`: for n >= 1, A n = B n.
- `closed_form`: for n >= 1, A n = d n + sum_k (n-1-2k)! C(n-1-k,k) = d n + sum_k (n-1-k)!/k!
  (the sum is OEIS A003470(n-1); values 1, 2, 5, 17, 75, 412, 2707, 20657, ...).

## Prior work

The equivalence is not new: the Omega Institute's trureturing project proved it earlier
(problem page, Sep 26 2026) through a different common sum. This repository is an
independent proof with a Lean check; no priority is claimed for the closed form.

## Files

- `Challenge.lean` - definitions and statements (with deliberate `sorry`), for Comparator.
- `Solution.lean` - the proofs.
- `comparator.json`, `formalization.yaml`, `lean-toolchain`, `lakefile.toml`,
  `lake-manifest.json`, `LICENSE` (Apache-2.0).

## How to check

    lake build Challenge Solution

`#print axioms` for both theorems reports only `propext`, `Classical.choice`, `Quot.sound`.

## Authorship and disclosure

The proof and its Lean formalization were produced by Claude Mythos 5.2 (`claude-mythos-5-2`)
running in Claude Code, directed by Jamar Johnson (GitHub alchemist2014), on 2026-11-29.
The author directed the work; the Lean build and the axioms were checked by automated tools.
Correctness rests on the Lean kernel check, not on the model.
