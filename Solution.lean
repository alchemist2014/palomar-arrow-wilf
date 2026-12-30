module

public import Mathlib

@[expose] public section

/-!
# Arrow patterns (12; 3 → 3) and (23; 1 → 1) are arrow-Wilf-equivalent

R. D. P. Zhou and X. Yu, *Arrow-Wilf equivalences and enumerative results for short arrow patterns*,
arXiv:2609.29392, prove (with `d n` the derangement numbers)

* Theorem 3.1:  |S_n(12;3→3)| = d n + ∑_{m=1}^{n} ∑_{k=0}^{n-m} C(n-m,k) C(m+k-1,n-m) d k,
* Theorem 5.5:  |S_n(23;1→1)| = d n + d (n-1) + ∑_{m=1}^{n-1} ∑_{r=0}^{m-1} C(m-1,r) C(n-m+r-1,r) r! d (m-1-r),

and leave open whether the two counts agree for every n ("we have not been able to establish the
equivalence by a direct bijection or by any other method").

Here `A n` and `B n` are the two right-hand sides. We prove `A n = B n` for every `n ≥ 1`
(`arrow_wilf`), by reducing both to the same alternating double sum `M`.

Author: Claude Mythos 5.2 (claude-mythos-5-2), directed by GitHub user alchemist2014, 2026-11-29.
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

lemma sgn {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℤ) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two (n := a), neg_one_pow_eq_pow_mod_two (n := b), h]

lemma reindexA (f : ℕ → ℕ) (N : ℕ) :
    ∑ m ∈ Ico 1 (N + 1 + 1), f m = ∑ j ∈ range (N + 1), f (N + 1 - j) := by
  rw [sum_Ico_eq_sum_range, show N + 1 + 1 - 1 = N + 1 by omega, ← sum_range_reflect _ (N + 1)]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  congr 1
  omega

lemma reindexB (f : ℕ → ℕ) (N : ℕ) :
    ∑ m ∈ Ico 1 (N + 1), f m = ∑ p ∈ range N, f (p + 1) := by
  rw [sum_Ico_eq_sum_range, show N + 1 - 1 = N by omega]
  refine sum_congr rfl fun p _ => ?_
  rw [add_comm]

/-- Derangement numbers as an alternating sum. -/
lemma d_eq (k : ℕ) :
    (d k : ℤ) = ∑ i ∈ range (k + 1), (-1 : ℤ) ^ (k + i) * (k.choose i) * (i.factorial) := by
  induction k with
  | zero => simp [d]
  | succ k ih =>
    have h := numDerangements_succ k
    change (d (k + 1) : ℤ) = (k + 1) * (d k : ℤ) - (-1) ^ k at h
    have this : ∀ i ∈ range (k + 1),
        ((k : ℤ) + 1) * ((-1 : ℤ) ^ (k + i) * (k.choose i) * (i.factorial)) =
        (-1 : ℤ) ^ (k + 1 + (i + 1)) * ((k + 1).choose (i + 1)) * ((i + 1).factorial) := by
      intro i _
      have e : ((k + 1).choose (i + 1) : ℤ) * ((i : ℤ) + 1) = ((k : ℤ) + 1) * (k.choose i) := by
        have h2 : ((k + 1).choose (i + 1) * (i + 1) : ℕ) = (k + 1) * k.choose i :=
          (Nat.add_one_mul_choose_eq k i).symm
        exact_mod_cast h2
      rw [Nat.factorial_succ, sgn (show (k + 1 + (i + 1)) % 2 = (k + i) % 2 by omega)]
      push_cast
      linear_combination (-1 : ℤ) ^ (k + i) * (i.factorial : ℤ) * (-e)
    rw [h, ih, sum_range_succ' (fun i => (-1 : ℤ) ^ (k + 1 + i) * ((k + 1).choose i) * (i.factorial)) (k + 1),
      mul_sum, sum_congr rfl this]
    simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, mul_one, add_zero]
    rw [pow_succ]
    ring

/-- A finite-difference identity. -/
lemma fd (m : ℕ) : ∀ c j : ℕ, m ≤ j →
    ∑ l ∈ range (m + 1), (-1 : ℤ) ^ l * (m.choose l) * ((c + l).choose j) =
      (-1 : ℤ) ^ m * (c.choose (j - m)) := by
  induction m with
  | zero => intro c j _; simp
  | succ m ih =>
    intro c j hj
    have step : ∑ l ∈ range (m + 1 + 1), (-1 : ℤ) ^ l * ((m + 1).choose l) * ((c + l).choose j) =
        ∑ l ∈ range (m + 1), (-1 : ℤ) ^ l * (m.choose l) * ((c + l).choose j) -
        ∑ l ∈ range (m + 1), (-1 : ℤ) ^ l * (m.choose l) * ((c + 1 + l).choose j) := by
      rw [sum_range_succ' _ (m + 1)]
      have h1 : ∑ l ∈ range (m + 1),
          (-1 : ℤ) ^ (l + 1) * ((m + 1).choose (l + 1)) * ((c + (l + 1)).choose j) =
          ∑ l ∈ range (m + 1), (-1 : ℤ) ^ (l + 1) * (m.choose (l + 1)) * ((c + (l + 1)).choose j) -
          ∑ l ∈ range (m + 1), (-1 : ℤ) ^ l * (m.choose l) * ((c + 1 + l).choose j) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [Nat.choose_succ_succ, show c + (l + 1) = c + 1 + l by ring]
        push_cast
        ring
      have h2 : ∑ l ∈ range (m + 1), (-1 : ℤ) ^ l * (m.choose l) * ((c + l).choose j) =
          ∑ l ∈ range (m + 1), (-1 : ℤ) ^ (l + 1) * (m.choose (l + 1)) * ((c + (l + 1)).choose j) +
          (-1 : ℤ) ^ 0 * (m.choose 0) * ((c + 0).choose j) := by
        rw [← sum_range_succ' (fun l => (-1 : ℤ) ^ l * (m.choose l) * ((c + l).choose j)) (m + 1),
          sum_range_succ _ (m + 1)]
        simp
      rw [h1, h2]
      simp
      ring
    rw [step, ih c j (by omega), ih (c + 1) j (by omega)]
    obtain ⟨r, hr⟩ : ∃ r, j - m = r + 1 := ⟨j - m - 1, by omega⟩
    rw [hr, show j - (m + 1) = r by omega, Nat.choose_succ_succ, pow_succ]
    push_cast
    ring

/-- The inner sum of Theorem 3.1 after expanding the derangement numbers. -/
lemma inner_A (N j : ℕ) (_hj : j ≤ N) :
    ((∑ k ∈ range (j + 1), j.choose k * (N - j + k).choose j * d k : ℕ) : ℤ) =
      ∑ i ∈ range (j + 1),
        (-1 : ℤ) ^ (j + i) * (j.choose i) * ((N - j + i).choose i) * (i.factorial) := by
  push_cast
  have e1 : ∀ k ∈ range (j + 1),
      (j.choose k : ℤ) * ((N - j + k).choose j) * (d k : ℤ) =
      ∑ i ∈ range (j + 1), (j.choose k : ℤ) * ((N - j + k).choose j) *
        ((-1 : ℤ) ^ (k + i) * (k.choose i) * (i.factorial)) := by
    intro k hk
    rw [d_eq, mul_sum]
    have hk' : k + 1 ≤ j + 1 := by have := mem_range.mp hk; omega
    rw [← sum_range_add_sum_Ico _ hk']
    have z : ∑ i ∈ Ico (k + 1) (j + 1), (j.choose k : ℤ) * ((N - j + k).choose j) *
        ((-1 : ℤ) ^ (k + i) * (k.choose i) * (i.factorial)) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have : k < i := by have := (mem_Ico.mp hi).1; omega
      rw [Nat.choose_eq_zero_of_lt this]; simp
    rw [z, add_zero]
  rw [sum_congr rfl e1, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := by have := mem_range.mp hi; omega
  -- split k < i (zero terms) and k = i + l
  have split : ∑ k ∈ range (j + 1), (j.choose k : ℤ) * ((N - j + k).choose j) *
        ((-1 : ℤ) ^ (k + i) * (k.choose i) * (i.factorial)) =
      ∑ l ∈ range (j - i + 1), (j.choose (i + l) : ℤ) * ((N - j + (i + l)).choose j) *
        ((-1 : ℤ) ^ (i + l + i) * ((i + l).choose i) * (i.factorial)) := by
    rw [show j + 1 = i + (j - i + 1) by omega, sum_range_add]
    have z : ∑ k ∈ range i, (j.choose k : ℤ) * ((N - j + k).choose j) *
        ((-1 : ℤ) ^ (k + i) * (k.choose i) * (i.factorial)) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]; simp
    rw [z, zero_add]
  rw [split]
  have e2 : ∀ l ∈ range (j - i + 1),
      (j.choose (i + l) : ℤ) * ((N - j + (i + l)).choose j) *
        ((-1 : ℤ) ^ (i + l + i) * ((i + l).choose i) * (i.factorial)) =
      (j.choose i : ℤ) * (i.factorial) *
        ((-1 : ℤ) ^ l * ((j - i).choose l) * ((N - j + i + l).choose j)) := by
    intro l hl
    have hl' : i + l ≤ j := by have := mem_range.mp hl; omega
    have cm : (j.choose (i + l) * (i + l).choose i : ℕ) = j.choose i * (j - i).choose l := by
      have := Nat.choose_mul (n := j) (k := i + l) (s := i) (Nat.le_add_right i l)
      rw [this, Nat.add_sub_cancel_left]
    have cm' : (j.choose (i + l) : ℤ) * ((i + l).choose i) = (j.choose i : ℤ) * ((j - i).choose l) := by
      exact_mod_cast cm
    rw [sgn (show (i + l + i) % 2 = l % 2 by omega), show N - j + (i + l) = N - j + i + l by ring]
    linear_combination (-1 : ℤ) ^ l * ((N - j + i + l).choose j : ℤ) * (i.factorial : ℤ) * cm'
  rw [sum_congr rfl e2, ← mul_sum, fd (j - i) (N - j + i) j (by omega),
    show j - (j - i) = i by omega]
  rw [sgn (show (j - i) % 2 = (j + i) % 2 by omega)]
  ring

/-- Hockey-stick identity in the form needed. -/
lemma hockey (c i : ℕ) : ∑ r ∈ range (i + 1), (c + r).choose r = (c + 1 + i).choose i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ih, show c + 1 + (i + 1) = (c + 1 + i) + 1 by ring, Nat.choose_succ_succ,
      show c + (i + 1) = c + 1 + i by ring, add_comm]

/-- The inner sum of Theorem 5.5 after expanding the derangement numbers (here c + 1 = N - p). -/
lemma inner_B (p c : ℕ) :
    ((∑ r ∈ range (p + 1), p.choose r * (c + r).choose r * r.factorial * d (p - r) : ℕ) : ℤ) =
      ∑ i ∈ range (p + 1),
        (-1 : ℤ) ^ (p + i) * (p.choose i) * ((c + 1 + i).choose i) * (i.factorial) := by
  push_cast
  have e1 : ∀ r ∈ range (p + 1),
      (p.choose r : ℤ) * ((c + r).choose r) * (r.factorial) * (d (p - r) : ℤ) =
      ∑ s ∈ range (p + 1 - r), (p.choose r : ℤ) * ((c + r).choose r) * (r.factorial) *
        ((-1 : ℤ) ^ (p - r + s) * ((p - r).choose s) * (s.factorial)) := by
    intro r hr
    have : r ≤ p := by have := mem_range.mp hr; omega
    rw [d_eq, mul_sum, show p + 1 - r = p - r + 1 by omega]
  rw [sum_congr rfl e1,
    ← sum_range_diag_flip (p + 1) (fun r s => (p.choose r : ℤ) * ((c + r).choose r) * (r.factorial) *
        ((-1 : ℤ) ^ (p - r + s) * ((p - r).choose s) * (s.factorial)))]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ p := by have := mem_range.mp hi; omega
  have e2 : ∀ r ∈ range (i + 1),
      (p.choose r : ℤ) * ((c + r).choose r) * (r.factorial) *
        ((-1 : ℤ) ^ (p - r + (i - r)) * ((p - r).choose (i - r)) * ((i - r).factorial)) =
      (-1 : ℤ) ^ (p + i) * (p.choose i) * (i.factorial) * ((c + r).choose r) := by
    intro r hr
    have hr' : r ≤ i := by have := mem_range.mp hr; omega
    have cm : (p.choose i * i.choose r : ℕ) = p.choose r * (p - r).choose (i - r) :=
      Nat.choose_mul (n := p) (k := i) (s := r) hr'
    have cf : (i.choose r * r.factorial * (i - r).factorial : ℕ) = i.factorial :=
      Nat.choose_mul_factorial_mul_factorial hr'
    have cm' : (p.choose i : ℤ) * (i.choose r) = (p.choose r : ℤ) * ((p - r).choose (i - r)) := by
      exact_mod_cast cm
    have cf' : (i.choose r : ℤ) * (r.factorial) * ((i - r).factorial) = (i.factorial : ℤ) := by
      exact_mod_cast cf
    rw [sgn (show (p - r + (i - r)) % 2 = (p + i) % 2 by omega)]
    linear_combination
      (-1 : ℤ) ^ (p + i) * ((c + r).choose r : ℤ) * (r.factorial : ℤ) * ((i - r).factorial : ℤ) * (-cm')
        + (-1 : ℤ) ^ (p + i) * ((c + r).choose r : ℤ) * (p.choose i : ℤ) * cf'
  rw [sum_congr rfl e2, ← mul_sum]
  have h := hockey c i
  have h' : (∑ r ∈ range (i + 1), ((c + r).choose r : ℤ)) = ((c + 1 + i).choose i : ℤ) := by
    exact_mod_cast h
  rw [h']
  ring

/-- Theorem 3.1's double sum equals `M`. -/
lemma A_core (N : ℕ) :
    ((∑ m ∈ Ico 1 (N + 1 + 1), ∑ k ∈ range (N + 1 - m + 1),
        (N + 1 - m).choose k * (m + k - 1).choose (N + 1 - m) * d k : ℕ) : ℤ) = M N := by
  have key : ∀ j ∈ range (N + 1),
      (∑ k ∈ range (N + 1 - (N + 1 - j) + 1),
        (N + 1 - (N + 1 - j)).choose k * (N + 1 - j + k - 1).choose (N + 1 - (N + 1 - j)) * d k) =
      ∑ k ∈ range (j + 1), j.choose k * (N - j + k).choose j * d k := by
    intro j hj
    have hj' := mem_range.mp hj
    have e : N + 1 - (N + 1 - j) = j := by omega
    rw [e]
    refine sum_congr rfl fun k _ => ?_
    rw [show N + 1 - j + k - 1 = N - j + k by omega]
  have h1 : (∑ m ∈ Ico 1 (N + 1 + 1), ∑ k ∈ range (N + 1 - m + 1),
        (N + 1 - m).choose k * (m + k - 1).choose (N + 1 - m) * d k) =
      ∑ j ∈ range (N + 1), ∑ k ∈ range (j + 1), j.choose k * (N - j + k).choose j * d k := by
    rw [reindexA]
    exact sum_congr rfl key
  rw [h1, Nat.cast_sum]
  exact sum_congr rfl fun j hj => inner_A N j (by have := mem_range.mp hj; omega)

/-- Theorem 5.5's sum, together with the term `d (n-1)`, equals `M`. -/
lemma B_core (N : ℕ) :
    ((d N + ∑ m ∈ Ico 1 (N + 1), ∑ r ∈ range m,
        (m - 1).choose r * (N + 1 - m + r - 1).choose r * r.factorial * d (m - 1 - r) : ℕ) : ℤ)
      = M N := by
  have key : ∀ p ∈ range N,
      (∑ r ∈ range (p + 1),
        (p + 1 - 1).choose r * (N + 1 - (p + 1) + r - 1).choose r * r.factorial * d (p + 1 - 1 - r)) =
      ∑ r ∈ range (p + 1), p.choose r * (N - p - 1 + r).choose r * r.factorial * d (p - r) := by
    intro p hp
    have hp' := mem_range.mp hp
    refine sum_congr rfl fun r _ => ?_
    rw [show p + 1 - 1 = p by omega, show N + 1 - (p + 1) + r - 1 = N - p - 1 + r by omega]
  have h1 : (∑ m ∈ Ico 1 (N + 1), ∑ r ∈ range m,
        (m - 1).choose r * (N + 1 - m + r - 1).choose r * r.factorial * d (m - 1 - r)) =
      ∑ p ∈ range N, ∑ r ∈ range (p + 1),
        p.choose r * (N - p - 1 + r).choose r * r.factorial * d (p - r) := by
    rw [reindexB]
    exact sum_congr rfl key
  rw [h1, Nat.cast_add, Nat.cast_sum]
  unfold M
  rw [sum_range_succ (fun j => ∑ i ∈ range (j + 1),
    (-1 : ℤ) ^ (j + i) * (j.choose i) * ((N - j + i).choose i) * (i.factorial)) N, add_comm]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    have hp' := mem_range.mp hp
    rw [inner_B p (N - p - 1)]
    refine sum_congr rfl fun i _ => ?_
    rw [show N - p - 1 + 1 + i = N - p + i by omega]
  · rw [d_eq]
    refine sum_congr rfl fun i _ => ?_
    simp

/-! ### Closed form of `M` -/

section closed
open PowerSeries

/-- Coefficients of `(1 - X)^-(i+1)`. -/
noncomputable def F (i : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun t => ((i + t).choose i : ℤ)
/-- Coefficients of `(1 + X)^-(i+1)`. -/
noncomputable def G (i : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun t => (-1 : ℤ) ^ t * ((i + t).choose i)
/-- Coefficients of `(1 - X^2)^-(i+1)`. -/
noncomputable def R (i : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if n % 2 = 0 then ((i + n / 2).choose i : ℤ) else 0

lemma F_step (i : ℕ) : (1 - X) * F (i + 1) = F i := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [F]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [F, coeff_mk]
    rw [show i + 1 + (n + 1) = (i + n + 1) + 1 by ring, Nat.choose_succ_succ,
      show i + 1 + n = i + n + 1 by ring, show i + (n + 1) = i + n + 1 by ring]
    push_cast
    ring

lemma G_step (i : ℕ) : (1 + X) * G (i + 1) = G i := by
  ext n
  rw [add_mul, one_mul, map_add]
  cases n with
  | zero => simp [G]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [G, coeff_mk]
    rw [show i + 1 + (n + 1) = (i + n + 1) + 1 by ring, Nat.choose_succ_succ,
      show i + 1 + n = i + n + 1 by ring, show i + (n + 1) = i + n + 1 by ring, pow_succ]
    push_cast
    ring

lemma R_step (i : ℕ) : (1 - X ^ 2) * R (i + 1) = R i := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  simp only [R, coeff_mk]
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · have e1 : 2 * q % 2 = 0 := by omega
    have e2 : 2 * q / 2 = q := by omega
    rw [if_pos e1, if_pos e1, e2]
    rcases q with _ | q
    · simp
    · have e3 : 2 ≤ 2 * (q + 1) := by omega
      have e4 : (2 * (q + 1) - 2) % 2 = 0 := by omega
      have e5 : (2 * (q + 1) - 2) / 2 = q := by omega
      rw [if_pos e3, if_pos e4, e5, show i + 1 + (q + 1) = (i + q + 1) + 1 by ring,
        Nat.choose_succ_succ, show i + 1 + q = i + q + 1 by ring, show i + (q + 1) = i + q + 1 by ring]
      push_cast
      ring
  · have e1 : ¬ (2 * q + 1) % 2 = 0 := by omega
    rw [if_neg e1, if_neg e1]
    split_ifs with h1 h2
    · omega
    · simp
    · simp

lemma F_inv (i : ℕ) : (1 - X) ^ (i + 1) * F i = 1 := by
  induction i with
  | zero =>
    ext n
    rw [pow_one, sub_mul, one_mul, map_sub]
    cases n with
    | zero => simp [F]
    | succ n => rw [coeff_succ_X_mul]; simp [F]
  | succ i ih => rw [pow_succ, mul_assoc, F_step, ih]

lemma G_inv (i : ℕ) : (1 + X) ^ (i + 1) * G i = 1 := by
  induction i with
  | zero =>
    ext n
    rw [pow_one, add_mul, one_mul, map_add]
    cases n with
    | zero => simp [G]
    | succ n => rw [coeff_succ_X_mul]; simp [G, pow_succ]
  | succ i ih => rw [pow_succ, mul_assoc, G_step, ih]

lemma R_inv (i : ℕ) : (1 - X ^ 2) ^ (i + 1) * R i = 1 := by
  induction i with
  | zero =>
    ext n
    rw [pow_one, sub_mul, one_mul, map_sub, coeff_X_pow_mul']
    simp only [R, coeff_mk]
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · rcases q with _ | q
      · simp
      · have e3 : 2 ≤ 2 * (q + 1) := by omega
        have e4 : (2 * (q + 1) - 2) % 2 = 0 := by omega
        have e1 : 2 * (q + 1) % 2 = 0 := by omega
        rw [if_pos e1, if_pos e3, if_pos e4]
        simp
    · have e1 : ¬ (2 * q + 1) % 2 = 0 := by omega
      rw [if_neg e1]
      split_ifs with h1 h2
      · omega
      · simp
      · simp
  | succ i ih => rw [pow_succ, mul_assoc, R_step, ih]

lemma GF_eq_R (i : ℕ) : G i * F i = R i := by
  have h1 : (1 - X ^ 2 : ℤ⟦X⟧) ^ (i + 1) * (G i * F i) = 1 := by
    have : (1 - X ^ 2 : ℤ⟦X⟧) = (1 + X) * (1 - X) := by ring
    rw [this, mul_pow]
    calc (1 + X) ^ (i + 1) * (1 - X) ^ (i + 1) * (G i * F i)
        = ((1 + X) ^ (i + 1) * G i) * ((1 - X) ^ (i + 1) * F i) := by ring
      _ = 1 := by rw [G_inv, F_inv, one_mul]
  have h2 := R_inv i
  calc G i * F i = (G i * F i) * ((1 - X ^ 2) ^ (i + 1) * R i) := by rw [h2, mul_one]
    _ = ((1 - X ^ 2) ^ (i + 1) * (G i * F i)) * R i := by ring
    _ = R i := by rw [h1, one_mul]

end closed

/-- Inner alternating convolution. -/
def H (i n : ℕ) : ℤ :=
  ∑ t ∈ range (n + 1), (-1 : ℤ) ^ t * ((i + t).choose i) * ((i + (n - t)).choose i)

lemma H_eq (i n : ℕ) : H i n = if n % 2 = 0 then ((i + n / 2).choose i : ℤ) else 0 := by
  have h := congrArg (PowerSeries.coeff n) (GF_eq_R i)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [G, F, R, PowerSeries.coeff_mk] at h
  exact h

lemma M_eq_sum_H (N : ℕ) : M N = ∑ i ∈ range (N + 1), (i.factorial : ℤ) * H i (N - i) := by
  unfold M
  have h := sum_range_diag_flip (N + 1) (fun i t : ℕ =>
    (-1 : ℤ) ^ t * ((i + t).choose i) * ((N - t).choose i) * (i.factorial))
  have e1 : ∑ j ∈ range (N + 1), ∑ i ∈ range (j + 1),
      (-1 : ℤ) ^ (j + i) * (j.choose i) * ((N - j + i).choose i) * (i.factorial) =
      ∑ j ∈ range (N + 1), ∑ i ∈ range (j + 1),
        (-1 : ℤ) ^ (j - i) * ((i + (j - i)).choose i) * ((N - (j - i)).choose i) * (i.factorial) := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    have hj' := mem_range.mp hj
    have hi' := mem_range.mp hi
    rw [sgn (show (j + i) % 2 = (j - i) % 2 by omega), show i + (j - i) = j by omega,
      show N - (j - i) = N - j + i by omega]
  rw [e1, h]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  unfold H
  rw [mul_sum, show N + 1 - i = N - i + 1 by omega]
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.mp ht
  rw [show i + (N - i - t) = N - t by omega]
  ring

lemma sum_even (a : ℕ → ℤ) (n : ℕ) :
    ∑ e ∈ range (n + 1), (if e % 2 = 0 then a (e / 2) else 0) = ∑ k ∈ range (n / 2 + 1), a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · have e1 : ¬ (2 * q + 1) % 2 = 0 := by omega
      rw [if_neg e1, add_zero, show (2 * q + 1) / 2 = 2 * q / 2 by omega]
    · have e1 : (2 * q + 1 + 1) % 2 = 0 := by omega
      rw [if_pos e1, show (2 * q + 1 + 1) / 2 = (2 * q + 1) / 2 + 1 by omega]
      exact (sum_range_succ _ _).symm

/-- `M N = ∑_k (N-2k)! C(N-k,k) = ∑_k (N-k)!/k!`. -/
theorem M_closed (N : ℕ) :
    M N = ∑ k ∈ range (N / 2 + 1), ((N - 2 * k).factorial : ℤ) * ((N - k).choose k) := by
  rw [M_eq_sum_H, ← sum_range_reflect _ (N + 1),
    ← sum_even (fun k => ((N - 2 * k).factorial : ℤ) * ((N - k).choose k)) N]
  refine sum_congr rfl fun e he => ?_
  have he' := mem_range.mp he
  rw [H_eq, show N - (N + 1 - 1 - e) = e by omega]
  split_ifs with h
  · rw [show N + 1 - 1 - e = N - 2 * (e / 2) by omega]
    congr 2
    rw [show N - 2 * (e / 2) + e / 2 = N - e / 2 by omega,
      show N - 2 * (e / 2) = (N - e / 2) - e / 2 by omega]
    exact Nat.choose_symm (by omega)
  · simp

/-- The common value: both published formulas equal `d n + ∑_k (n-1-2k)! C(n-1-k,k)`
(= `d n + ∑_k (n-1-k)!/k!`, the sum being OEIS A003470(n-1)). -/
theorem closed_form (n : ℕ) (hn : 1 ≤ n) :
    (A n : ℤ) = d n + ∑ k ∈ range ((n - 1) / 2 + 1),
      (((n - 1) - 2 * k).factorial : ℤ) * (((n - 1) - k).choose k) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hA := A_core N
  unfold A
  rw [Nat.cast_add, hA, M_closed, show N + 1 - 1 = N by omega]

lemma factorial_form (N k : ℕ) (hk : 2 * k ≤ N) :
    (N - 2 * k).factorial * (N - k).choose k = (N - k).factorial / k.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ N - k by omega)
  rw [show N - k - k = N - 2 * k by omega] at h
  rw [← h]
  rw [show (N - k).choose k * k.factorial * (N - 2 * k).factorial =
    ((N - 2 * k).factorial * (N - k).choose k) * k.factorial by ring,
    Nat.mul_div_cancel _ (Nat.factorial_pos k)]

/-- **The two published formulas agree**: |S_n(12;3→3)| = |S_n(23;1→1)| for every n ≥ 1,
given Theorems 3.1 and 5.5 of Zhou–Yu. -/
theorem arrow_wilf (n : ℕ) (hn : 1 ≤ n) : A n = B n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hA := A_core N
  have hB := B_core N
  have h : ((A (N + 1) : ℕ) : ℤ) = ((B (N + 1) : ℕ) : ℤ) := by
    unfold A B
    rw [show N + 1 - 1 = N by omega, Nat.cast_add, hA, add_assoc, Nat.cast_add, hB]
  exact_mod_cast h

end ArrowWilf

#print axioms ArrowWilf.arrow_wilf
#print axioms ArrowWilf.closed_form
#print axioms ArrowWilf.factorial_form
