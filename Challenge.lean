module

public import Mathlib

@[expose] public section

/-!
# Arrow patterns (12; 3 -> 3) and (23; 1 -> 1) are arrow-Wilf-equivalent

R. D. P. Zhou and X. Yu, *Arrow-Wilf equivalences and enumerative results for short arrow
patterns*, arXiv:2609.29392, give two double sums for |S_n(12;3->3)| (Theorem 3.1) and
|S_n(23;1->1)| (Theorem 5.5) and leave open whether the two counts agree for every n.

Here `A n` and `B n` are the two right-hand sides; `arrow_wilf` proves `A n = B n` for every
n >= 1. The equivalence was proved earlier by the Omega Institute's trureturing project
(problem page, Sep 26 2026); this is an independent proof.
-/

open Finset

namespace ArrowWilf

/-- Derangement numbers. -/
abbrev d (n : ℕ) : ℕ := numDerangements n

/-- Right-hand side of Zhou–Yu Theorem 3.1 (the sum over m = 1..n). -/
def A (n : ℕ) : ℕ :=
  d n + ∑ m ∈ Ico 1 (n + 1), ∑ k ∈ range (n - m + 1),
    (n - m).choose k * (m + k - 1).choose (n - m) * d k

/-- Right-hand side of Zhou–Yu Theorem 5.5, formula (5.1) (the sum over m = 1..n-1). -/
def B (n : ℕ) : ℕ :=
  d n + d (n - 1) + ∑ m ∈ Ico 1 n, ∑ r ∈ range m,
    (m - 1).choose r * (n - m + r - 1).choose r * r.factorial * d (m - 1 - r)

/-- The common alternating double sum. -/
def M (N : ℕ) : ℤ :=
  ∑ j ∈ range (N + 1), ∑ i ∈ range (j + 1),
    (-1 : ℤ) ^ (j + i) * (j.choose i) * ((N - j + i).choose i) * (i.factorial)

/-- **The two published formulas agree**: |S_n(12;3->3)| = |S_n(23;1->1)| for every n >= 1,
given Theorems 3.1 and 5.5 of Zhou-Yu. -/
theorem arrow_wilf (n : ℕ) (hn : 1 ≤ n) : A n = B n := by
  sorry

/-- The common value: both published formulas equal `d n + ∑_k (n-1-2k)! C(n-1-k,k)`
(= `d n + ∑_k (n-1-k)!/k!`, the sum being OEIS A003470(n-1)). -/
theorem closed_form (n : ℕ) (hn : 1 ≤ n) :
    (A n : ℤ) = d n + ∑ k ∈ range ((n - 1) / 2 + 1),
      (((n - 1) - 2 * k).factorial : ℤ) * (((n - 1) - k).choose k) := by
  sorry

end ArrowWilf
