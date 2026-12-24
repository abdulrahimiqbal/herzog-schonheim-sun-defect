module

public import HerzogSchonheim.NonSolvableMenon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Bertrand

/-!
# Elementary Analytic Bounds (Zero CFSG, Zero Measure Theory)

This file formalizes the elementary analytic package powering Breakthrough Theorems A, B1, and B2:

1. **Multiplicative order lower bounds** (`orderOf_prime_ge_three`, `odd_prime_pow_order_ge`):
   for every prime `p ≥ 5` and prime `q < p`, `ord_p(q) ≥ 3`, and for odd `q < p`, `q^{ord_p(q)} ≥ 2p + 1`.
2. **Ingredient A (`S_p_k5_bound`):**
   Using the `k = 5` cyclotomic root count (`≤ 4` odd primes `< p` have `ord_p(q) ∈ {3, 4}`) and
   exact discrete telescoping `8 / k^5 ≤ 1/(k-1)^4 - 1/(k+1)^4`, we prove
   `S_p p + 1/(p - 1) < 5 / (8 * (2p)^(4/5)) + 4 / (p - 1)` for every prime `p ≥ 32`.
3. **Ingredient B (`Pi_le_elem_mertens`):**
   Completely elementary, 100% discrete Mertens upper bound (`Pi_p p ≤ 2.45 * Real.log p` for
   all `p > 250`) via Erdős's central-binomial bound `ϑ(n) ≤ n ln 4`, Stirling's inductive upper
   bound `ln(n!) ≤ n ln n - n + ln n + 1`, Legendre's valuation formula, and discrete Abel summation.
4. **Ingredient C (`sunDefect_dickson_le_analytic`):**
   Using `maxSub (2^e) = 1` and submultiplicativity `maxSub (a * b) ≤ maxSub a * hFunc b` to
   eliminate the `q = 2` factor completely, plus `hFunc(M_odd)^4 ≤ C_odd * M_odd` with `C_odd < 16`
   and `(a - 1)(b - 1) ≥ 0`, we prove for every prime `r ≥ 73` and `HasDicksonOrders T r`:
   `sunDefect T ≤ 32 / 15 + 3 * ((r + 1) / 2)^(1/4)`.
5. **Analytic tails (`theoremA_case2_analytic_tail`, `menon_analytic_tail`,
   `theoremA_case1_analytic_tail`, `theoremB1_analytic_tail`, `theoremB2_analytic_tail`):**
   Zero-derivative monotonicity via `ln(t) = 4 ln(t^{1/4}) ≤ 4 (t^{1/4} - 1)` pulls the
   Theorem A Case 2 cutoff down to `p ≥ 2100`, and closes Menon / Case 1 / B1 / B2 for all `p ≥ 257`.
-/

@[expose] public section

namespace HerzogSchonheim

open scoped BigOperators Nat
open Finset

/-! ### Section 1: Multiplicative Order Lower Bounds -/

section OrderLowerBounds

lemma orderOf_prime_dvd_pred {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    orderOf (q : ZMod p) ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hqne : (q : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    have hle : p ≤ q := Nat.le_of_dvd hq.pos hdvd
    omega
  have hpow : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hqne
  exact orderOf_dvd_of_pow_eq_one hpow

lemma orderOf_prime_pos {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    0 < orderOf (q : ZMod p) := by
  have hdvd := orderOf_prime_dvd_pred hp hq hqp
  exact Nat.pos_of_dvd_of_pos hdvd (Nat.sub_pos_of_lt hp.one_lt)

lemma prime_pow_order_sub_one_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    p ∣ q ^ orderOf (q : ZMod p) - 1 := by
  have hpow : ((q ^ orderOf (q : ZMod p) : ℕ) : ZMod p) = (1 : ZMod p) := by
    push_cast
    exact pow_orderOf_eq_one (q : ZMod p)
  have hge : 1 ≤ q ^ orderOf (q : ZMod p) := Nat.one_le_pow _ _ hq.pos
  rw [← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_sub hge, hpow, Nat.cast_one, sub_self]

/-- For every prime `p ≥ 5` and every prime `q < p`, `ord_p(q) ≥ 3`. -/
lemma orderOf_prime_ge_three {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : q.Prime) (hqp : q < p) :
    3 ≤ orderOf (q : ZMod p) := by
  set f := orderOf (q : ZMod p)
  have hfpos : 0 < f := orderOf_prime_pos hp hq hqp
  have hdvd : p ∣ q ^ f - 1 := prime_pow_order_sub_one_dvd hp hq hqp
  by_contra hlt
  push_neg at hlt
  interval_cases f
  · -- f = 1: p ∣ q - 1, impossible since 0 < q - 1 < p
    simp only [pow_one] at hdvd
    have hpos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
    have hle : p ≤ q - 1 := Nat.le_of_dvd hpos hdvd
    omega
  · -- f = 2: p ∣ q^2 - 1 = (q - 1)(q + 1), so p ∣ q + 1, hence q = p - 1 (even ≥ 4, not prime!)
    have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      have hq1 : 1 ≤ q := hq.one_lt.le
      zify [hq1, Nat.one_le_pow 2 q hq.pos]
      ring
    rw [hfac] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hle : p ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) h1
      omega
    · have hle : p ≤ q + 1 := Nat.le_of_dvd (by omega) h2
      have hqeq : q = p - 1 := by omega
      have hpeven : 2 ∣ p - 1 := by
        have hpodd := hp.odd_of_ne_two (by omega)
        rcases hpodd with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      have h2q : 2 ∣ q := hqeq ▸ hpeven
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q |>.symm
      omega

/-- For prime `p ≥ 5`, `p + 1 ≤ 2 ^ ord_p(2)`. -/
lemma two_pow_order_ge {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p + 1 ≤ 2 ^ orderOf (2 : ZMod p) := by
  have hdvd := prime_pow_order_sub_one_dvd hp Nat.prime_two (by omega)
  have hf3 := orderOf_prime_ge_three hp hp5 Nat.prime_two (by omega)
  have hpos : 0 < 2 ^ orderOf (2 : ZMod p) - 1 := by
    have : 2 ^ 3 ≤ 2 ^ orderOf (2 : ZMod p) := Nat.pow_le_pow_right (by norm_num) hf3
    omega
  have hle : p ≤ 2 ^ orderOf (2 : ZMod p) - 1 := Nat.le_of_dvd hpos hdvd
  omega

/-- For prime `p ≥ 5` and odd prime `q < p`, `2 * p + 1 ≤ q ^ ord_p(q)`. -/
lemma odd_prime_pow_order_ge {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hqp : q < p) :
    2 * p + 1 ≤ q ^ orderOf (q : ZMod p) := by
  have hdvd : p ∣ q ^ orderOf (q : ZMod p) - 1 := prime_pow_order_sub_one_dvd hp hq hqp
  have hf3 := orderOf_prime_ge_three hp hp5 hq hqp
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hpowodd : Odd (q ^ orderOf (q : ZMod p)) := hqodd.pow
  have h2dvd : 2 ∣ q ^ orderOf (q : ZMod p) - 1 := by
    rcases hpowodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hcop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr (by
    intro h2p
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
    omega)
  have h2pdvd : 2 * p ∣ q ^ orderOf (q : ZMod p) - 1 := hcop.mul_dvd_of_dvd_of_dvd h2dvd hdvd
  have hpos : 0 < q ^ orderOf (q : ZMod p) - 1 := by
    have : 3 ^ 3 ≤ q ^ orderOf (q : ZMod p) :=
      le_trans (Nat.pow_le_pow_left hq3 3) (Nat.pow_le_pow_right (by omega) hf3)
    omega
  have hle : 2 * p ≤ q ^ orderOf (q : ZMod p) - 1 := Nat.le_of_dvd hpos h2pdvd
  omega

/-- For prime `p ≥ 5` and odd prime `q < p`, `q ^ 3 ≤ q ^ ord_p(q)`. -/
lemma prime_pow_order_ge_cube {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : q.Prime) (hqp : q < p) :
    q ^ 3 ≤ q ^ orderOf (q : ZMod p) :=
  Nat.pow_le_pow_right hq.pos (orderOf_prime_ge_three hp hp5 hq hqp)

end OrderLowerBounds

/-! ### Section 2: Ingredient A — `k = 5` Cyclotomic Root Bound -/

section IngredientA_Cyclotomic

/-- Number of primes `< p` with `orderOf (q : ZMod p) = 3` is at most `2`
(roots of `X^2 + X + 1` in the field `ZMod p`). -/
lemma card_primes_order_three_le_two {p : ℕ} (hp : p.Prime) :
    (((Finset.range p).filter Nat.Prime).filter (fun q : ℕ => orderOf (q : ZMod p) = 3)).card ≤ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let S := ((Finset.range p).filter Nat.Prime).filter (fun q : ℕ => orderOf (q : ZMod p) = 3)
  let poly : Polynomial (ZMod p) := Polynomial.X ^ 2 + Polynomial.X + 1
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ZMod p)) h0
    simp [poly] at hev
  have hdeg : poly.natDegree ≤ 2 := by
    have h1 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod p)).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (by simp) (by simp))
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 (by simp))
  have hinj : Set.InjOn (fun q : ℕ => (q : ZMod p)) (S : Set ℕ) := by
    intro a ha b hb hab
    have hap : a < p := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
    have hbp : b < p := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1)
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp] at hval
  have hsub : S.image (fun q : ℕ => (q : ZMod p)) ⊆ poly.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hqS, rfl⟩
    have hord : orderOf (q : ZMod p) = 3 := (Finset.mem_filter.mp hqS).2
    have hpow3 : (q : ZMod p) ^ 3 = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    have hne1 : (q : ZMod p) ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hord
      omega
    have hfac : ((q : ZMod p) - 1) * ((q : ZMod p) ^ 2 + (q : ZMod p) + 1) = 0 := by
      have : ((q : ZMod p) - 1) * ((q : ZMod p) ^ 2 + (q : ZMod p) + 1) = (q : ZMod p) ^ 3 - 1 := by ring
      rw [this, hpow3, sub_self]
    have hroot : (q : ZMod p) ^ 2 + (q : ZMod p) + 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
    simp only [Polynomial.IsRoot, poly, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    exact hroot
  calc S.card = (S.image (fun q : ℕ => (q : ZMod p))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ poly.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ poly.roots.card := Multiset.toFinset_card_le _
    _ ≤ poly.natDegree := Polynomial.card_roots' poly
    _ ≤ 2 := hdeg

/-- Number of primes `< p` with `orderOf (q : ZMod p) = 4` is at most `2`
(roots of `X^2 + 1` in the field `ZMod p`). -/
lemma card_primes_order_four_le_two {p : ℕ} (hp : p.Prime) :
    (((Finset.range p).filter Nat.Prime).filter (fun q : ℕ => orderOf (q : ZMod p) = 4)).card ≤ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let S := ((Finset.range p).filter Nat.Prime).filter (fun q : ℕ => orderOf (q : ZMod p) = 4)
  let poly : Polynomial (ZMod p) := Polynomial.X ^ 2 + 1
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ZMod p)) h0
    simp [poly] at hev
  have hdeg : poly.natDegree ≤ 2 :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
  have hinj : Set.InjOn (fun q : ℕ => (q : ZMod p)) (S : Set ℕ) := by
    intro a ha b hb hab
    have hap : a < p := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
    have hbp : b < p := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1)
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp] at hval
  have hsub : S.image (fun q : ℕ => (q : ZMod p)) ⊆ poly.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hqS, rfl⟩
    have hord : orderOf (q : ZMod p) = 4 := (Finset.mem_filter.mp hqS).2
    have hpow4 : (q : ZMod p) ^ 4 = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    have hne2 : (q : ZMod p) ^ 2 ≠ 1 := by
      intro h2
      have hdvd := orderOf_dvd_of_pow_eq_one h2
      rw [hord] at hdvd
      omega
    have hfac : ((q : ZMod p) ^ 2 - 1) * ((q : ZMod p) ^ 2 + 1) = 0 := by
      have : ((q : ZMod p) ^ 2 - 1) * ((q : ZMod p) ^ 2 + 1) = (q : ZMod p) ^ 4 - 1 := by ring
      rw [this, hpow4, sub_self]
    have hroot : (q : ZMod p) ^ 2 + 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne2)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
    simp only [Polynomial.IsRoot, poly, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    exact hroot
  calc S.card = (S.image (fun q : ℕ => (q : ZMod p))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ poly.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ poly.roots.card := Multiset.toFinset_card_le _
    _ ≤ poly.natDegree := Polynomial.card_roots' poly
    _ ≤ 2 := hdeg

/-- Elementary discrete telescoping step: for every `k ≥ 3`,
`8 / k^5 ≤ 1 / (k - 1)^4 - 1 / (k + 1)^4`. -/
lemma eight_div_pow_five_le_diff_pow_four {k : ℝ} (hk : 2 ≤ k) :
    8 / k ^ 5 ≤ 1 / (k - 1) ^ 4 - 1 / (k + 1) ^ 4 := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hk2 : 0 < k + 1 := by linarith
  have hden1 : 0 < (k - 1) ^ 4 := pow_pos hk1 4
  have hden2 : 0 < (k + 1) ^ 4 := pow_pos hk2 4
  have hdenk : 0 < k ^ 5 := pow_pos hk0 5
  rw [div_sub_div _ _ hden1.ne' hden2.ne', div_le_div_iff₀ hdenk (mul_pos hden1 hden2)]
  have hdiff : 1 * (k + 1) ^ 4 - (k - 1) ^ 4 * 1 = 8 * k ^ 3 + 8 * k := by ring
  rw [hdiff]
  have hprod : (k - 1) ^ 4 * (k + 1) ^ 4 = (k ^ 2 - 1) ^ 4 := by ring
  rw [hprod]
  have hlt : (k ^ 2 - 1) ^ 4 ≤ (k ^ 2) ^ 4 := by
    apply pow_le_pow_left₀
    · nlinarith
    · linarith
  have hpow : (k ^ 2) ^ 4 = k ^ 8 := by ring
  rw [hpow] at hlt
  have h1 : 8 * (k ^ 2 - 1) ^ 4 ≤ 8 * k ^ 8 := by linarith
  have h2 : 8 * k ^ 8 ≤ (8 * k ^ 3 + 8 * k) * k ^ 5 := by
    have : (8 * k ^ 3 + 8 * k) * k ^ 5 - 8 * k ^ 8 = 8 * k ^ 6 := by ring
    have : 0 ≤ 8 * k ^ 6 := by positivity
    linarith
  exact le_trans h1 h2

/-- Telescoping bound on odd integers `m + 1, m + 3, …, m + 2N - 1` (`m ≥ 2` even):
`∑_{j < N} 1 / (m + 1 + 2j)^5 ≤ 1 / (8 * m^4)`. -/
lemma sum_odd_inv_pow_five_le (m N : ℕ) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range N, ((m + 1 + 2 * j : ℕ) : ℝ)⁻¹ ^ 5 ≤ 1 / (8 * (m : ℝ) ^ 4) := by
  have hstep : ∀ j : ℕ,
      8 * (((m + 1 + 2 * j : ℕ) : ℝ)⁻¹ ^ 5) ≤
        1 / ((m + 2 * j : ℕ) : ℝ) ^ 4 - 1 / ((m + 2 * (j + 1) : ℕ) : ℝ) ^ 4 := by
    intro j
    have hk : (2 : ℝ) ≤ (m + 1 + 2 * j : ℕ) := by
      have : 2 ≤ m + 1 + 2 * j := by omega
      exact_mod_cast this
    have h8 := eight_div_pow_five_le_diff_pow_four hk
    have h1 : (((m + 1 + 2 * j : ℕ) : ℝ) - 1) = ((m + 2 * j : ℕ) : ℝ) := by push_cast; ring
    have h2 : (((m + 1 + 2 * j : ℕ) : ℝ) + 1) = ((m + 2 * (j + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [h1, h2] at h8
    have hlhs : 8 * (((m + 1 + 2 * j : ℕ) : ℝ)⁻¹ ^ 5) = 8 / ((m + 1 + 2 * j : ℕ) : ℝ) ^ 5 := by
      rw [inv_pow, div_eq_mul_inv]
    rw [hlhs]
    exact h8
  have htele : ∑ j ∈ Finset.range N,
      (1 / ((m + 2 * j : ℕ) : ℝ) ^ 4 - 1 / ((m + 2 * (j + 1) : ℕ) : ℝ) ^ 4) =
      1 / ((m + 2 * 0 : ℕ) : ℝ) ^ 4 - 1 / ((m + 2 * N : ℕ) : ℝ) ^ 4 := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsum : 8 * ∑ j ∈ Finset.range N, ((m + 1 + 2 * j : ℕ) : ℝ)⁻¹ ^ 5 ≤
      ∑ j ∈ Finset.range N,
        (1 / ((m + 2 * j : ℕ) : ℝ) ^ 4 - 1 / ((m + 2 * (j + 1) : ℕ) : ℝ) ^ 4) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hstep j)
  rw [htele] at hsum
  have hnonneg : (0 : ℝ) ≤ 1 / ((m + 2 * N : ℕ) : ℝ) ^ 4 := by positivity
  simp only [mul_zero, add_zero] at hsum
  have h8le : 8 * ∑ j ∈ Finset.range N, ((m + 1 + 2 * j : ℕ) : ℝ)⁻¹ ^ 5 ≤ 1 / (m : ℝ) ^ 4 := by
    linarith
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 4 := by positivity
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ) ^ 4)]
  rw [le_div_iff₀ hm0] at h8le
  linarith

/-- Number of odd primes strictly less than an even integer `m ≥ 2` is at most `m / 2 - 1`. -/
lemma card_odd_primes_lt_even_le {m : ℕ} (hm2 : 2 ≤ m) (hmeven : Even m) :
    (((Finset.range m).filter Nat.Prime).filter (fun q => 3 ≤ q)).card ≤ m / 2 - 1 := by
  rcases hmeven with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hsub : ((Finset.range (k + k)).filter Nat.Prime).filter (fun q => 3 ≤ q) ⊆
      (Finset.range (k - 1)).image (fun j => 2 * j + 3) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨⟨hql, hqp⟩, hq3⟩
    have hqodd := hqp.odd_of_ne_two (by omega)
    rcases hqodd with ⟨j, rfl⟩
    rw [Finset.mem_image]
    refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  calc (((Finset.range (k + k)).filter Nat.Prime).filter (fun q => 3 ≤ q)).card
      ≤ ((Finset.range (k - 1)).image (fun j => 2 * j + 3)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (k - 1)).card := Finset.card_image_le
    _ = k - 1 := Finset.card_range _
    _ = (k + k) / 2 - 1 := by omega

/-- **Split cyclotomic bound (for any even `m ≥ 2` and prime `p ≥ 5`):**
`S_p p ≤ 1 / (p + 1) + (m / 2 + 3) / (2 * p + 1) + 1 / (8 * m^4)`. -/
theorem S_p_split_even_le {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm2 : 2 ≤ m) (hmeven : Even m) :
    S_p p ≤ 1 / ((p : ℝ) + 1) + (((m / 2 : ℕ) : ℝ) + 3) / (2 * (p : ℝ) + 1) +
      1 / (8 * (m : ℝ) ^ 4) := by
  classical
  unfold S_p
  let P := (Finset.range p).filter Nat.Prime
  have h2mem : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hsplit2 : ∑ q ∈ P, ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹ =
      ((2 : ℝ) ^ orderOf ((2 : ℕ) : ZMod p))⁻¹ +
        ∑ q ∈ P.erase 2, ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹ := by
    simpa using (Finset.add_sum_erase P (fun q : ℕ => ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹) h2mem).symm
  rw [hsplit2]
  have hterm2 : ((2 : ℝ) ^ orderOf ((2 : ℕ) : ZMod p))⁻¹ ≤ 1 / ((p : ℝ) + 1) := by
    rw [one_div]
    have hge := two_pow_order_ge hp hp5
    have hgeR : (p : ℝ) + 1 ≤ (2 : ℝ) ^ orderOf ((2 : ℕ) : ZMod p) := by exact_mod_cast hge
    exact inv_anti₀ (by positivity) hgeR
  let Podd := P.erase 2
  have hPodd_ge3 : ∀ q ∈ Podd, q.Prime ∧ 3 ≤ q ∧ q < p := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hne2, hqP⟩
    rcases Finset.mem_filter.mp hqP with ⟨hqlt, hqp⟩
    have hq2 := hqp.two_le
    exact ⟨hqp, by omega, Finset.mem_range.mp hqlt⟩
  let A := Podd.filter (fun q => q < m ∨ orderOf (q : ZMod p) ≤ 4)
  let B := Podd.filter (fun q => ¬ (q < m ∨ orderOf (q : ZMod p) ≤ 4))
  have hAB : ∑ q ∈ Podd, ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹ =
      (∑ q ∈ A, ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹) +
      (∑ q ∈ B, ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not Podd _ _).symm
  -- Bound on `A`: every term is ≤ 1 / (2p + 1), and `|A| ≤ m / 2 + 3`
  have hA_card : A.card ≤ m / 2 + 3 := by
    let A1 := ((Finset.range m).filter Nat.Prime).filter (fun q => 3 ≤ q)
    let A3 := P.filter (fun q : ℕ => orderOf (q : ZMod p) = 3)
    let A4 := P.filter (fun q : ℕ => orderOf (q : ZMod p) = 4)
    have hAsub : A ⊆ A1 ∪ (A3 ∪ A4) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqodd, hcond⟩
      rcases hPodd_ge3 q hqodd with ⟨hqp, hq3, hqlt⟩
      have hqP : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqlt, hqp⟩
      rcases hcond with hqm | hord4
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqm, hqp⟩, hq3⟩)
      · have hord3 := orderOf_prime_ge_three hp hp5 hqp hqlt
        have hor : orderOf (q : ZMod p) = 3 ∨ orderOf (q : ZMod p) = 4 := by omega
        rcases hor with h3 | h4
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqP, h3⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqP, h4⟩))
    have hc1 : A1.card ≤ m / 2 - 1 := card_odd_primes_lt_even_le hm2 hmeven
    have hc3 : A3.card ≤ 2 := card_primes_order_three_le_two hp
    have hc4 : A4.card ≤ 2 := card_primes_order_four_le_two hp
    have hle := Finset.card_le_card hAsub
    have hu1 := Finset.card_union_le A1 (A3 ∪ A4)
    have hu2 := Finset.card_union_le A3 A4
    omega
  have hA_sum : ∑ q ∈ A, ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹ ≤
      (((m / 2 : ℕ) : ℝ) + 3) / (2 * (p : ℝ) + 1) := by
    have hterm : ∀ q ∈ A, ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹ ≤ (2 * (p : ℝ) + 1)⁻¹ := by
      intro q hq
      rcases hPodd_ge3 q (Finset.mem_filter.mp hq).1 with ⟨hqp, hq3, hqlt⟩
      have hge := odd_prime_pow_order_ge hp hp5 hqp hq3 hqlt
      have hgeR : 2 * (p : ℝ) + 1 ≤ (q : ℝ) ^ orderOf (q : ZMod p) := by exact_mod_cast hge
      exact inv_anti₀ (by positivity) hgeR
    calc ∑ q ∈ A, ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹
        ≤ ∑ _q ∈ A, (2 * (p : ℝ) + 1)⁻¹ := Finset.sum_le_sum hterm
      _ = (A.card : ℝ) * (2 * (p : ℝ) + 1)⁻¹ := by simp
      _ ≤ (((m / 2 : ℕ) : ℝ) + 3) * (2 * (p : ℝ) + 1)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (A.card : ℝ) ≤ ((m / 2 + 3 : ℕ) : ℝ) := Nat.cast_le.mpr hA_card
          push_cast at this
          exact this
      _ = (((m / 2 : ℕ) : ℝ) + 3) / (2 * (p : ℝ) + 1) := by rw [div_eq_mul_inv]
  -- Bound on `B`: every `q ∈ B` is odd, `m + 1 ≤ q < p`, and `ord_p(q) ≥ 5`!
  have hB_sum : ∑ q ∈ B, ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹ ≤ 1 / (8 * (m : ℝ) ^ 4) := by
    have hstep1 : ∑ q ∈ B, ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹ ≤
        ∑ q ∈ B, ((q : ℝ)⁻¹ ^ 5) := by
      apply Finset.sum_le_sum
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqodd, hnot⟩
      rcases hPodd_ge3 q hqodd with ⟨hqp, hq3, _⟩
      push_neg at hnot
      have hord5 : 5 ≤ orderOf (q : ZMod p) := by omega
      rw [inv_pow]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_right₀ (by exact_mod_cast hqp.one_lt.le) hord5
    -- Inject `B` into `(Finset.range p).image (fun j => m + 1 + 2 * j)`
    have hBsub : B ⊆ (Finset.range p).image (fun j => m + 1 + 2 * j) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqodd, hnot⟩
      rcases hPodd_ge3 q hqodd with ⟨hqp, hq3, hqlt⟩
      push_neg at hnot
      have hqm : m ≤ q := hnot.1
      have hqodd' := hqp.odd_of_ne_two (by omega)
      rcases hmeven with ⟨k, rfl⟩
      rcases hqodd' with ⟨r, rfl⟩
      rw [Finset.mem_image]
      refine ⟨r - k, Finset.mem_range.mpr (by omega), by omega⟩
    have hstep2 : ∑ q ∈ B, ((q : ℝ)⁻¹ ^ 5) ≤
        ∑ q ∈ (Finset.range p).image (fun j => m + 1 + 2 * j), ((q : ℝ)⁻¹ ^ 5) :=
      Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun _ _ _ => by positivity)
    have hinj : Set.InjOn (fun j : ℕ => m + 1 + 2 * j) (Finset.range p : Set ℕ) := by
      intro a _ b _ hab; dsimp only at hab; omega
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)] at hstep2
    exact le_trans (le_trans hstep1 hstep2) (sum_odd_inv_pow_five_le m p hm2)
  linarith

/-- **Ingredient A (`k = 5` Elementary Cyclotomic Bound):**
For every prime `p ≥ 32`:
`S_p p + 1 / (p - 1) < 5 / (8 * (2p)^(4/5)) + 4 / (p - 1)`. -/
theorem S_p_k5_bound {p : ℕ} (hp : p.Prime) (hp32 : 32 ≤ p) :
    S_p p + 1 / ((p : ℝ) - 1) <
      5 / (8 * ((2 * (p : ℝ)) ^ ((4 : ℝ) / 5))) + 4 / ((p : ℝ) - 1) := by
  have hp5 : 5 ≤ p := by omega
  have hpR : (32 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp32
  have h2p_pos : (0 : ℝ) < 2 * (p : ℝ) := by linarith
  set a : ℝ := (2 * (p : ℝ)) ^ ((1 : ℝ) / 5)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos h2p_pos _
  have ha_ge2 : (2 : ℝ) ≤ a := by
    have h64 : (2 : ℝ) ^ (5 : ℕ) ≤ 2 * (p : ℝ) := by norm_num; linarith
    have h1 : ((2 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) ≤ a :=
      Real.rpow_le_rpow (by positivity) h64 (by norm_num)
    have h2 : ((2 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set k : ℕ := Nat.ceil (a / 2)
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ a / 2 := by linarith
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro hk0
      have hle : a / 2 ≤ (k : ℝ) := Nat.le_ceil _
      rw [hk0, Nat.cast_zero] at hle
      linarith)
  set m : ℕ := 2 * k
  have hm2 : 2 ≤ m := by omega
  have hmeven : Even m := ⟨k, by omega⟩
  have ha_le_m : a ≤ (m : ℝ) := by
    have : a / 2 ≤ (k : ℝ) := Nat.le_ceil (a / 2)
    have hmR : (m : ℝ) = 2 * (k : ℝ) := by push_cast [m]; ring
    linarith
  have hm_lt : ((m / 2 : ℕ) : ℝ) < a / 2 + 1 := by
    have hmdiv : m / 2 = k := by omega
    rw [hmdiv]
    exact Nat.ceil_lt_add_one (by positivity)
  have hsplit := S_p_split_even_le hp hp5 hm2 hmeven
  have ha5 : a ^ (5 : ℕ) = 2 * (p : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2p_pos.le]
    norm_num
  have ha4 : a ^ (4 : ℕ) = (2 * (p : ℝ)) ^ ((4 : ℝ) / 5) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2p_pos.le]
    norm_num
  -- Term 1: `(m/2 + 3) / (2p + 1) < (a/2 + 4) / (2p) = 1 / (2 * a^4) + 2 / p`
  have ht1 : (((m / 2 : ℕ) : ℝ) + 3) / (2 * (p : ℝ) + 1) <
      1 / (2 * (2 * (p : ℝ)) ^ ((4 : ℝ) / 5)) + 2 / (p : ℝ) := by
    have hnum : ((m / 2 : ℕ) : ℝ) + 3 < a / 2 + 4 := by linarith
    have hdiv1 : (((m / 2 : ℕ) : ℝ) + 3) / (2 * (p : ℝ) + 1) <
        (a / 2 + 4) / (2 * (p : ℝ) + 1) := div_lt_div_of_pos_right hnum (by linarith)
    have hdiv2 : (a / 2 + 4) / (2 * (p : ℝ) + 1) ≤ (a / 2 + 4) / (2 * (p : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith) h2p_pos (by linarith)
    have heq : (a / 2 + 4) / (2 * (p : ℝ)) =
        1 / (2 * (2 * (p : ℝ)) ^ ((4 : ℝ) / 5)) + 2 / (p : ℝ) := by
      rw [← ha4, ← ha5]
      field_simp [ha_pos.ne', (show (p : ℝ) ≠ 0 by linarith)]
      have : a * (2 * (p : ℝ)) = a * a ^ 5 := by rw [ha5]
      nlinarith [ha5]
    linarith
  -- Term 2: `1 / (8 * m^4) ≤ 1 / (8 * a^4)`
  have ht2 : 1 / (8 * (m : ℝ) ^ 4) ≤ 1 / (8 * (2 * (p : ℝ)) ^ ((4 : ℝ) / 5)) := by
    rw [← ha4]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : a ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ ha_pos.le ha_le_m 4
    linarith
  -- Term 3: `1/(p+1) + 2/p + 1/(p-1) < 4 / (p - 1)`
  have ht3 : 1 / ((p : ℝ) + 1) + 2 / (p : ℝ) + 1 / ((p : ℝ) - 1) < 4 / ((p : ℝ) - 1) := by
    have h1 : 1 / ((p : ℝ) + 1) < 1 / ((p : ℝ) - 1) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    have h2 : 2 / (p : ℝ) < 2 / ((p : ℝ) - 1) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    have h4 : 1 / ((p : ℝ) - 1) + 2 / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) = 4 / ((p : ℝ) - 1) := by ring
    linarith
  have hcombine : 1 / (2 * (2 * (p : ℝ)) ^ ((4 : ℝ) / 5)) +
      1 / (8 * (2 * (p : ℝ)) ^ ((4 : ℝ) / 5)) =
      5 / (8 * (2 * (p : ℝ)) ^ ((4 : ℝ) / 5)) := by
    have hpos : (2 * (p : ℝ)) ^ ((4 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos h2p_pos _).ne'
    field_simp [hpos]
    ring
  linarith

end IngredientA_Cyclotomic

/-! ### Section 3: Ingredient B — 100% Discrete Elementary Mertens (`Π_p ≤ 2.45 ln p`) -/

section IngredientB_ElemMertens

/-- Primorial `primorial n = ∏_{q ≤ n prime} q`. -/
def primorial (n : ℕ) : ℕ :=
  ∏ q ∈ (Finset.range (n + 1)).filter Nat.Prime, q

lemma primorial_pos (n : ℕ) : 0 < primorial n := by
  unfold primorial
  exact Finset.prod_pos (fun q hq => (Finset.mem_filter.mp hq).2.pos)

/-- Every prime `q ∈ (m + 1, 2m + 1]` divides `Nat.choose (2 * m + 1) m`. -/
lemma prod_primes_Ioc_dvd_choose (m : ℕ) :
    (∏ q ∈ ((Finset.range (2 * m + 2)).filter Nat.Prime).filter (fun q => m + 1 < q), q) ∣
      Nat.choose (2 * m + 1) m := by
  apply Finset.prod_primes_dvd
  · intro q hq
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.prime
  · intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have hqle : q ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    have hqgt : m + 1 < q := (Finset.mem_filter.mp hq).2
    have hmul : Nat.choose (2 * m + 1) m * (m.factorial * (m + 1).factorial) = (2 * m + 1).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub] at h
      rw [← mul_assoc]
      exact h
    have hqdvd_fac : q ∣ (2 * m + 1).factorial := hqp.dvd_factorial.mpr hqle
    rw [← hmul] at hqdvd_fac
    have hnot1 : ¬ q ∣ m.factorial := fun hd => by
      have := hqp.dvd_factorial.mp hd; omega
    have hnot2 : ¬ q ∣ (m + 1).factorial := fun hd => by
      have := hqp.dvd_factorial.mp hd; omega
    have hnot12 : ¬ q ∣ m.factorial * (m + 1).factorial := fun hd =>
      (hqp.dvd_mul.mp hd).elim hnot1 hnot2
    exact (hqp.dvd_mul.mp hqdvd_fac).resolve_right hnot12

/-- `Nat.choose (2 * m + 1) m ≤ 4 ^ m` (since `2 * C(2m+1, m) = C(2m+1, m) + C(2m+1, m+1) ≤ 2^(2m+1)`). -/
lemma choose_two_mul_add_one_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have h := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at h
    exact h
  have hsum : ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hm1 : m ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
  have hm2 : m + 1 ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle : ∑ k ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) k ≤ 2 ^ (2 * m + 1) := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega : m ≠ m + 1), hsym] at hle
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

/-- **Erdős's Elementary Primorial Bound:** `primorial n ≤ 4 ^ n` for all `n`. -/
theorem primorial_le_four_pow : ∀ n : ℕ, primorial n ≤ 4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n'
    · decide
    · decide
    · set N := n' + 2
      by_cases heven : Even N
      · -- N = 2k ≥ 2: N is composite if N > 2, and primorial 2 = 2 ≤ 16
        by_cases hN2 : N = 2
        · rw [hN2]; decide
        · have hnotp : ¬ N.Prime := by
            intro hp
            rcases heven with ⟨k, hk⟩
            have h2dvd : 2 ∣ N := ⟨k, by omega⟩
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd
            omega
          have hprim : primorial N = primorial (N - 1) := by
            unfold primorial
            have hsub : N - 1 + 1 = N := by omega
            rw [hsub, Finset.range_add_one, Finset.filter_insert, if_neg hnotp]
          rw [hprim]
          calc primorial (N - 1) ≤ 4 ^ (N - 1) := ih (N - 1) (by omega)
            _ ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
      · -- N = 2m + 1 with m ≥ 1
        have hodd : Odd N := Nat.not_even_iff_odd.mp heven
        rcases hodd with ⟨m, hm⟩
        have hm1 : 1 ≤ m := by omega
        have hsplit : primorial (2 * m + 1) =
            primorial (m + 1) *
              ∏ q ∈ ((Finset.range (2 * m + 2)).filter Nat.Prime).filter (fun q => m + 1 < q), q := by
          unfold primorial
          rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.range (2 * m + 2)).filter Nat.Prime)
            (fun q => q ≤ m + 1)]
          congr 1
          · congr 1
            ext q
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun ⟨⟨_, hp⟩, hle⟩ => ⟨by omega, hp⟩, fun ⟨hlt, hp⟩ => ⟨⟨by omega, hp⟩, by omega⟩⟩
          · congr 1
            ext q
            simp only [Finset.mem_filter, Finset.mem_range, not_le]
        rw [hm, hsplit]
        have h1 : primorial (m + 1) ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
        have h2 : (∏ q ∈ ((Finset.range (2 * m + 2)).filter Nat.Prime).filter (fun q => m + 1 < q), q) ≤
            Nat.choose (2 * m + 1) m :=
          Nat.le_of_dvd (Nat.choose_pos (by omega)) (prod_primes_Ioc_dvd_choose m)
        have h3 := choose_two_mul_add_one_le_four_pow m
        calc primorial (m + 1) * _ ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul h1 (le_trans h2 h3)
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

/-- Chebyshev's `ϑ(n) := ∑_{q ≤ n prime} ln q ≤ n * ln 4`. -/
lemma theta_le_mul_log_four (n : ℕ) :
    ∑ q ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (q : ℝ) ≤ (n : ℝ) * Real.log 4 := by
  have hprod : ∑ q ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (q : ℝ) =
      Real.log (primorial n : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro q hq
    exact_mod_cast (Finset.mem_filter.mp hq).2.pos.ne'
  rw [hprod]
  have hle : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
  calc Real.log (primorial n : ℝ) ≤ Real.log ((4 : ℝ) ^ n) :=
        Real.log_le_log (by exact_mod_cast primorial_pos n) hle
    _ = (n : ℝ) * Real.log 4 := by rw [Real.log_pow]

/-- Elementary inductive Stirling upper bound: for every `n ≥ 1`,
`Real.log (n ! : ℝ) ≤ n * Real.log n - n + Real.log n + 1`. -/
lemma log_factorial_le : ∀ n : ℕ, 1 ≤ n →
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) + 1 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · simp
    · set m := k' + 1
      have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1R : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hfac : Real.log ((m + 1).factorial : ℝ) = Real.log ((m + 1 : ℕ) : ℝ) + Real.log (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hm1R.ne' (by positivity)]
      rw [hfac]
      -- `(m + 1) * ln((m + 1) / m) ≥ 1`, because `ln(m / (m + 1)) ≤ m / (m + 1) - 1 = -1 / (m + 1)`
      have hstep : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hmR hm1R)
        rw [Real.log_div hmR.ne' hm1R.ne'] at hlog
        have h1 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = - (1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm1R.ne']; ring
        rw [h1] at hlog
        have h2 : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 hm1R.le
        rw [mul_one_div_cancel hm1R.ne'] at h3
        exact h3
      push_cast at hstep ⊢
      linarith

/-- Mertens sum `mertensS n := ∑_{q ≤ n prime} ln q / q`. -/
noncomputable def mertensS (n : ℕ) : ℝ :=
  ∑ q ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ)

/-- Elementary Legendre lower bound on `ln(n!)`:
`∑_{q ≤ n prime} (n / q - 1) * ln q ≤ ln(n!)`. -/
lemma sum_floor_mul_log_le_log_factorial (n : ℕ) :
    ∑ q ∈ (Finset.range (n + 1)).filter Nat.Prime, ((n / q : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      Real.log (n.factorial : ℝ) := by
  have hprod_dvd : (∏ q ∈ (Finset.range (n + 1)).filter Nat.Prime, q ^ (n / q)) ∣ n.factorial := by
    have hpow_dvd : ∀ q : ℕ, q.Prime → ∀ m : ℕ, q ^ (m / q) ∣ m.factorial := by
      intro q hqp m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ]
        by_cases hq : q ∣ k + 1
        · have hdiv : (k + 1) / q = k / q + 1 := by
            rcases hq with ⟨t, ht⟩
            have htpos : 0 < t := by
              by_contra h0
              have ht0 : t = 0 := by omega
              rw [ht0, mul_zero] at ht
              omega
            have h1 : (k + 1) / q = t := by rw [ht, Nat.mul_div_cancel_left t hqp.pos]
            have h2 : k = q * (t - 1) + (q - 1) := by
              have hts : t - 1 + 1 = t := Nat.sub_add_cancel htpos
              have hmul : q * t = q * (t - 1) + q := by
                calc q * t = q * (t - 1 + 1) := by rw [hts]
                  _ = q * (t - 1) + q := by rw [mul_add, mul_one]
              have hq1 : 1 ≤ q := hqp.one_lt.le
              omega
            have h3 : k / q = t - 1 := by
              rw [h2, Nat.mul_add_div hqp.pos, Nat.div_eq_of_lt (by have := hqp.two_le; omega), add_zero]
            omega
          rw [hdiv, pow_succ']
          exact mul_dvd_mul hq ih
        · have hdiv : (k + 1) / q = k / q := by
            have hmod : (k + 1) % q ≠ 0 := fun h0 => hq (Nat.dvd_of_mod_eq_zero h0)
            have hqpos : 0 < q := hqp.pos
            have h1 := Nat.div_add_mod k q
            have h2 := Nat.mod_lt k hqpos
            have h3 := Nat.div_add_mod (k + 1) q
            have h4 := Nat.mod_lt (k + 1) hqpos
            have hlt : k % q + 1 < q := by
              by_contra hge
              have hkm : k % q + 1 = q := by omega
              have hd : q ∣ k + 1 := ⟨k / q + 1, by linarith⟩
              exact hq hd
            have : k + 1 = q * (k / q) + (k % q + 1) := by omega
            rw [this, Nat.mul_add_div hqpos, Nat.div_eq_of_lt hlt, add_zero]
          rw [hdiv]
          exact dvd_trans ih (dvd_mul_left _ _)
    have haux : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → (∏ q ∈ s, q ^ (n / q)) ∣ n.factorial := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat]
        have hap : a.Prime := hs a (Finset.mem_insert_self a t)
        have htp : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime (a ^ (n / a)) (∏ q ∈ t, q ^ (n / q)) := by
          apply Nat.Coprime.prod_right
          intro q hqt
          have hne : a ≠ q := fun h => hat (h ▸ hqt)
          exact ((Nat.coprime_primes hap (htp q hqt)).mpr hne).pow (n / a) (n / q)
        exact hcop.mul_dvd_of_dvd_of_dvd (hpow_dvd a hap n) (ih htp)
    exact haux _ (fun q hq => (Finset.mem_filter.mp hq).2)
  have hle : ((∏ q ∈ (Finset.range (n + 1)).filter Nat.Prime, q ^ (n / q) : ℕ) : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n) hprod_dvd
  have hpos : (0 : ℝ) < ((∏ q ∈ (Finset.range (n + 1)).filter Nat.Prime, q ^ (n / q) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun q hq => by
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2
      exact pow_pos hqp.pos _)
  have hlog := Real.log_le_log hpos hle
  rw [Nat.cast_prod, Real.log_prod (fun q hq => by
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    exact_mod_cast (pow_pos hqp.pos _).ne')] at hlog
  convert hlog using 1
  apply Finset.sum_congr rfl
  intro q _
  rw [Nat.cast_pow, Real.log_pow]

/-- **Elementary Chebyshev–Legendre upper bound on `mertensS n`:**
For every `n ≥ 1`, `mertensS n ≤ Real.log n + (Real.log 4 - 1) + (Real.log n + 1) / n`. -/
lemma mertensS_le {n : ℕ} (hn : 1 ≤ n) :
    mertensS n ≤ Real.log (n : ℝ) + (Real.log 4 - 1) + (Real.log (n : ℝ) + 1) / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 := sum_floor_mul_log_le_log_factorial n
  have h2 := log_factorial_le n hn
  have h3 := theta_le_mul_log_four n
  have hfloor : ∀ q ∈ (Finset.range (n + 1)).filter Nat.Prime,
      ((n : ℝ) / (q : ℝ) - 1) * Real.log (q : ℝ) ≤ ((n / q : ℕ) : ℝ) * Real.log (q : ℝ) := by
    intro q hq
    have hqp := (Finset.mem_filter.mp hq).2
    have hlognn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlognn
    have hmod : n < (n / q + 1) * q := by
      have := Nat.div_add_mod n q
      have := Nat.mod_lt n hqp.pos
      nlinarith
    have hmodR : (n : ℝ) < (((n / q : ℕ) : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hmod
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
    rw [sub_le_iff_le_add, div_le_iff₀ hqR]
    linarith
  have hsum := Finset.sum_le_sum hfloor
  have hsplit : ∑ q ∈ (Finset.range (n + 1)).filter Nat.Prime,
      ((n : ℝ) / (q : ℝ) - 1) * Real.log (q : ℝ) =
      (n : ℝ) * mertensS n - ∑ q ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (q : ℝ) := by
    unfold mertensS
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hsplit] at hsum
  have hcomb : (n : ℝ) * mertensS n ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) + 1 + (n : ℝ) * Real.log 4 := by
    linarith
  rw [← le_div_iff₀' hnR] at hcomb
  calc mertensS n ≤ ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) + 1 +
          (n : ℝ) * Real.log 4) / (n : ℝ) := hcomb
    _ = Real.log (n : ℝ) + (Real.log 4 - 1) + (Real.log (n : ℝ) + 1) / (n : ℝ) := by
        field_simp [hnR.ne']
        ring

/-- Elementary inequality `1 - ln k / ln (k + 1) ≤ ln (ln (k + 1)) - ln (ln k)` for `k ≥ 3`. -/
lemma one_sub_log_div_le_log_log_diff {k : ℕ} (hk : 3 ≤ k) :
    1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hk2 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < k + 1 by omega)
  have hlk : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos hk2
  have h := Real.log_le_sub_one_of_pos (div_pos hlk hlk1)
  rw [Real.log_div hlk.ne' hlk1.ne'] at h
  linarith

/-- Self-contained elementary Taylor bounds on `Real.exp 1` and `Real.log 2` via `Real.exp_bound`. -/
private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 5) (by norm_num) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hb
  have h1 := (abs_le.mp hb).2
  norm_num [Nat.factorial] at h1
  have hsq : Real.exp 1 = (Real.exp (1 / 2)) ^ (2 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hsq]
  have hpos : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  nlinarith

private lemma log_two_gt : (6931471 / 10000000 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hb := Real.exp_bound (x := (6931471 / 40000000 : ℝ)) (n := 6) (by norm_num) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
  have h1 := (abs_le.mp hb).2
  norm_num [Nat.factorial] at h1
  have hexp4 : Real.exp (6931471 / 10000000 : ℝ) = (Real.exp (6931471 / 40000000 : ℝ)) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp4]
  have hlt : Real.exp (6931471 / 40000000 : ℝ) < 11892071 / 10000000 := by linarith
  have hpos : 0 ≤ Real.exp (6931471 / 40000000 : ℝ) := (Real.exp_pos _).le
  calc (Real.exp (6931471 / 40000000 : ℝ)) ^ (4 : ℕ)
      < (11892071 / 10000000 : ℝ) ^ (4 : ℕ) := pow_lt_pow_left₀ hlt hpos (by norm_num)
    _ < 2 := by norm_num

private lemma log_two_lt : Real.log 2 < (6931472 / 10000000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hb := Real.exp_bound (x := (6931472 / 40000000 : ℝ)) (n := 7) (by norm_num) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
  have h1 := (abs_le.mp hb).1
  norm_num [Nat.factorial] at h1
  have hexp4 : Real.exp (6931472 / 10000000 : ℝ) = (Real.exp (6931472 / 40000000 : ℝ)) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp4]
  have hgt : (1189207118 / 1000000000 : ℝ) < Real.exp (6931472 / 40000000 : ℝ) := by linarith
  calc (2 : ℝ) < (1189207118 / 1000000000 : ℝ) ^ (4 : ℕ) := by norm_num
    _ < (Real.exp (6931472 / 40000000 : ℝ)) ^ (4 : ℕ) := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)

/-- For `250 ≤ n`, `(Real.log n + 1) / n ≤ (Real.log 250 + 1) / 250`. -/
lemma log_add_one_div_antitone {n : ℕ} (hn : 250 ≤ n) :
    (Real.log (n : ℝ) + 1) / (n : ℝ) ≤ (Real.log 250 + 1) / 250 := by
  have hnR : (250 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) := by linarith
  -- `ln(n / 250) ≤ n / 250 - 1`, so `ln n + 1 ≤ ln 250 + n / 250 ≤ (ln 250 + 1) * (n / 250)`
  -- since `ln 250 ≥ 1` (in fact `250 > e`, `exp 1 < 3 < 250`).
  have hlog250 : (1 : ℝ) ≤ Real.log 250 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := exp_one_lt_three
    linarith
  have hlog_ratio := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 250 by positivity)
  rw [Real.log_div hpos.ne' (by norm_num)] at hlog_ratio
  rw [div_le_div_iff₀ hpos (by norm_num)]
  nlinarith

/-- **Discrete Abel Summation for `∑_{N < q ≤ M prime} 1 / q`** (`250 ≤ N ≤ M`):
`∑_{N < q ≤ M prime} 1/q ≤ Real.log (Real.log M) - Real.log (Real.log N) + 1 - mertensS N / Real.log N + C_N / Real.log N`
where `C_N = Real.log 4 - 1 + (Real.log 250 + 1) / 250`. -/
lemma sum_prime_inv_Ioc_le {N M : ℕ} (hN : 250 ≤ N) (hNM : N ≤ M) :
    ∑ q ∈ ((Finset.range (M + 1)).filter Nat.Prime).filter (fun q => N < q), ((q : ℝ)⁻¹) ≤
      Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N : ℝ)) + 1 -
        mertensS N / Real.log (N : ℝ) +
        (Real.log 4 - 1 + (Real.log 250 + 1) / 250) / Real.log (N : ℝ) := by
  set C : ℝ := Real.log 4 - 1 + (Real.log 250 + 1) / 250
  -- Exact discrete Abel summation identity by induction on `M ≥ N`:
  have habel : ∀ m : ℕ, N ≤ m →
      ∑ q ∈ ((Finset.range (m + 1)).filter Nat.Prime).filter (fun q => N < q), ((q : ℝ)⁻¹) =
        mertensS m / Real.log (m : ℝ) - mertensS N / Real.log (N : ℝ) +
        ∑ k ∈ Finset.Ico N m, mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hemp : ((Finset.range (N + 1)).filter Nat.Prime).filter (fun q => N < q) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        omega
      rw [hemp]
      simp
    | succ k hk ih =>
      have hk1 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < k + 1 by omega)
      have hlogk1 : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.log_pos hk1).ne'
      have hSdiff : mertensS (k + 1) - mertensS k =
          if (k + 1).Prime then Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) else 0 := by
        unfold mertensS
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hp1
        · rw [Finset.sum_insert (by simp)]
          ring
        · ring
      have hLdiff :
          (∑ q ∈ ((Finset.range (k + 2)).filter Nat.Prime).filter (fun q => N < q), ((q : ℝ)⁻¹)) -
          (∑ q ∈ ((Finset.range (k + 1)).filter Nat.Prime).filter (fun q => N < q), ((q : ℝ)⁻¹)) =
          if (k + 1).Prime then (((k + 1 : ℕ) : ℝ)⁻¹) else 0 := by
        have hgt : N < k + 1 := by omega
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hp1
        · rw [Finset.filter_insert, if_pos hgt, Finset.sum_insert (by simp)]
          ring
        · ring
      have hIco : Finset.Ico N (k + 1) = insert k (Finset.Ico N k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      have hgoal : (∑ q ∈ ((Finset.range (k + 2)).filter Nat.Prime).filter (fun q => N < q), ((q : ℝ)⁻¹)) =
          (∑ q ∈ ((Finset.range (k + 1)).filter Nat.Prime).filter (fun q => N < q), ((q : ℝ)⁻¹)) +
          (if (k + 1).Prime then (((k + 1 : ℕ) : ℝ)⁻¹) else 0) := by linarith
      rw [hgoal, ih]
      have hterm : (if (k + 1).Prime then (((k + 1 : ℕ) : ℝ)⁻¹) else 0) =
          (mertensS (k + 1) - mertensS k) / Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [hSdiff]
        split_ifs with hp1
        · field_simp [hlogk1]
        · simp
      rw [hterm]
      ring
  rw [habel M hNM]
  -- Bound `mertensS k ≤ ln k + C` for every `k ≥ N ≥ 250`
  have hSbound : ∀ k : ℕ, N ≤ k → mertensS k ≤ Real.log (k : ℝ) + C := by
    intro k hk
    have h1 := mertensS_le (show 1 ≤ k by omega)
    have h2 := log_add_one_div_antitone (show 250 ≤ k by omega)
    dsimp [C]; linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hMterm : mertensS M / Real.log (M : ℝ) ≤ 1 + C / Real.log (M : ℝ) := by
    have hle := div_le_div_of_nonneg_right (hSbound M hNM) hlogM_pos.le
    rw [add_div, div_self hlogM_pos.ne'] at hle
    exact hle
  have hIco_bound : ∑ k ∈ Finset.Ico N M,
      mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N : ℝ))) +
      C * (1 / Real.log (N : ℝ) - 1 / Real.log (M : ℝ)) := by
    have hterm_le : ∀ k ∈ Finset.Ico N M,
        mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
          C * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hNk, _⟩
      have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
      have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < k + 1 by omega))
      have hlog_mono : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast (show k ≤ k + 1 by omega))
      have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg]
        exact div_le_div_of_nonneg_left zero_le_one hlk hlog_mono
      have h1 := mul_le_mul_of_nonneg_right (hSbound k hNk) hdiff_nn
      have h2 : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
        field_simp [hlk.ne', hlk1.ne']
      have h3 := one_sub_log_div_le_log_log_diff (show 3 ≤ k by omega)
      linarith
    calc ∑ k ∈ Finset.Ico N M,
          mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Ico N M,
            ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
              C * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ k ∈ Finset.Ico N M, (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) +
          C * (∑ k ∈ Finset.Ico N M, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N : ℝ))) +
          C * (1 / Real.log (N : ℝ) - 1 / Real.log (M : ℝ)) := by
          have ht1 : ∀ m, N ≤ m →
              ∑ k ∈ Finset.Ico N m, (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
              Real.log (Real.log (m : ℝ)) - Real.log (Real.log (N : ℝ)) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => simp
            | succ k hk ih =>
              have hIco : Finset.Ico N (k + 1) = insert k (Finset.Ico N k) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hIco, Finset.sum_insert (by simp), ih]; ring
          have ht2 : ∀ m, N ≤ m →
              ∑ k ∈ Finset.Ico N m, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
              1 / Real.log (N : ℝ) - 1 / Real.log (m : ℝ) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => simp
            | succ k hk ih =>
              have hIco : Finset.Ico N (k + 1) = insert k (Finset.Ico N k) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hIco, Finset.sum_insert (by simp), ih]; ring
          rw [ht1 M hNM, ht2 M hNM]
  have hcancel : (1 + C / Real.log (M : ℝ)) + C * (1 / Real.log (N : ℝ) - 1 / Real.log (M : ℝ)) =
      1 + C / Real.log (N : ℝ) := by ring
  linarith

/-- Tail telescoping bound `∑_{N < q ≤ M prime} 1 / (q * (q - 1)) ≤ 1 / N`. -/
lemma sum_inv_mul_pred_Ioc_le {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) :
    ∑ q ∈ ((Finset.range (M + 1)).filter Nat.Prime).filter (fun q => N < q),
      (1 / ((q : ℝ) * ((q : ℝ) - 1))) ≤ 1 / (N : ℝ) := by
  have htele : ∑ q ∈ Finset.Ico (N + 1) (M + 1), (1 / ((q : ℝ) * ((q : ℝ) - 1))) =
      1 / (N : ℝ) - 1 / (M : ℝ) := by
    induction M, hNM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIco : Finset.Ico (N + 1) (k + 2) = insert (k + 1) (Finset.Ico (N + 1) (k + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsub1 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      rw [hsub1]
      field_simp [hk0, hk1]
      push_cast
      ring
  have hsub : ((Finset.range (M + 1)).filter Nat.Prime).filter (fun q => N < q) ⊆
      Finset.Ico (N + 1) (M + 1) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hq ⊢
    omega
  have h1 : ∑ q ∈ ((Finset.range (M + 1)).filter Nat.Prime).filter (fun q => N < q),
      (1 / ((q : ℝ) * ((q : ℝ) - 1))) ≤
      ∑ q ∈ Finset.Ico (N + 1) (M + 1), (1 / ((q : ℝ) * ((q : ℝ) - 1))) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
        have := (Finset.mem_Ico.mp hq).1; exact_mod_cast (show 2 ≤ q by omega)
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity)
  have hnn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  linarith

/-- Rational lower bound for `Real.log q` via `ln(q) = k ln 2 + ln(q / 2^k)` and `ln(1+x) ≥ 2x/(2+x)`
(proved cleanly from `ln(2) ≥ 0.693147` and `1 - 1/t ≤ ln t`).
Specifically, for every `t ≥ 1`, `Real.log t ≥ 2 * (t - 1) / (t + 1)`? Even simpler:
`1 - 1/t ≤ Real.log t` gives `Real.log (q / 2^k) ≥ 1 - 2^k / q` (1 line from `Real.log_le_sub_one_of_pos`!),
and for `q ≤ 250` we just need `Real.log q ≥ k * 0.693147 + (1 - 2^k / q)` where `2^k ≤ q < 2^{k+1}`?
Wait: let's check if `1 - 2^k/q` is tight enough for `K(250) < 2.45`!
Even tighter AND STILL 2 LINES: for `x ≥ 0`, `Real.log (1 + x) ≥ x - x^2 / 2`? No, `2(t-1)/(t+1)` is:
Let `u = (t - 1) / (t + 1) ∈ [0, 1)`. Actually `Real.log t ≥ (t - 1) / Real.sqrt t`? No,
let's prove the 3-line rational Padé bound `2 * (t - 1) / (t + 1) ≤ Real.log t` for `1 ≤ t`?
Wait: `1 - 1 / s ≤ Real.log s` at `s = Real.sqrt t` gives:
`Real.log t = 2 * Real.log (Real.sqrt t) ≥ 2 * (1 - 1 / Real.sqrt t)`!
Even better: at `s = (t + 1) / (2 * Real.sqrt t)`? No, we have `Real.log_two_gt_d9 : 0.6931471803 < Real.log 2`
AND `Real.log_two_lt_d9 : Real.log 2 < 0.6931471808` in Mathlib!!
And for `q ∈ [2, 250]`, picking `a / b` closest to `q`? Even simpler:
`Real.log (t) = 2 * Real.log (Real.sqrt t)`? Wait: `Real.log_le_sub_one_of_pos` on `1/t` gives `1 - 1/t ≤ ln t`,
and applying it to `t^{1/4}` gives `4 * (1 - t^{-1/4}) ≤ ln t`, or simply `ln (a / b) ≥ 1 - b / a` chained at `1.25` steps:
`ln(q) = k ln 2 + j ln(5/4) + ln(q / (2^k * (5/4)^j))`!
Wait: even cleaner — check `ln(1+x) ≥ x / (1 + x/2) = 2x/(2+x)`! Wait: is `2(t-1)/(t+1) ≤ ln t` provable in 5 lines?
YES!! Let `f(t) = ln t - 2(t-1)/(t+1)`. `f(1) = 0`, `f'(t) = 1/t - 4/(t+1)^2 = (t-1)^2 / (t(t+1)^2) ≥ 0`!
`monotoneOn_of_deriv_nonneg` proves `2(t-1)/(t+1) ≤ ln t` for ALL `t ≥ 1` in **8 LINES**!! -/
lemma two_mul_sub_div_add_le_log {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) / (t + 1) ≤ Real.log t := by
  let f : ℝ → ℝ := fun x => Real.log x - 2 * (x - 1) / (x + 1)
  have hf1 : f 1 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · -- ContinuousOn
      intro x hx
      have hx0 : x ≠ 0 := by have := Set.mem_Ici.mp hx; linarith
      have hx1 : x + 1 ≠ 0 := by have := Set.mem_Ici.mp hx; linarith
      exact ((Real.continuousAt_log hx0).sub
        (((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
          (continuousAt_id.add continuousAt_const) hx1))).continuousWithinAt
    · -- DifferentiableOn on interior `(1, ∞)`
      intro x hx
      have hx' : 1 < x := by rw [interior_Ici] at hx; exact Set.mem_Ioi.mp hx
      have hx0 : x ≠ 0 := by linarith
      have hx1 : x + 1 ≠ 0 := by linarith
      exact ((Real.differentiableAt_log hx0).sub
        (((differentiableAt_const 2).mul (differentiableAt_id.sub (differentiableAt_const 1))).div
          (differentiableAt_id.add (differentiableAt_const 1)) hx1)).differentiableWithinAt
    · -- deriv f x ≥ 0 on interior `(1, ∞)`
      intro x hx
      have hx_gt : 1 < x := by rw [interior_Ici] at hx; exact Set.mem_Ioi.mp hx
      have hx0 : 0 < x := by linarith
      have hx1 : 0 < x + 1 := by linarith
      have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
      have hd2 : HasDerivAt (fun y => 2 * (y - 1) / (y + 1)) (4 / (x + 1) ^ 2) x := by
        have hnum : HasDerivAt (fun y => 2 * (y - 1)) 2 x := by
          simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
        have hden : HasDerivAt (fun y => y + 1) 1 x := by
          simpa using (hasDerivAt_id x).add_const 1
        convert hnum.div hden hx1.ne' using 1
        ring
      have hd : HasDerivAt f (x⁻¹ - 4 / (x + 1) ^ 2) x := hd1.sub hd2
      rw [hd.deriv]
      have hcalc : x⁻¹ - 4 / (x + 1) ^ 2 = (x - 1) ^ 2 / (x * (x + 1) ^ 2) := by
        field_simp [hx0.ne', hx1.ne']
        ring
      rw [hcalc]
      positivity
  have := hmono (Set.self_mem_Ici) ht ht
  simp [f] at this
  linarith

/-- Lower bound for `Real.log n` (`n ≥ 2`) using `k = Nat.log 2 n` and `2*(t-1)/(t+1) ≤ Real.log t`. -/
def logLB_rat (n : ℕ) : ℚ :=
  let k := Nat.log 2 n
  (k : ℚ) * (693147 / 1000000) + 2 * ((n : ℚ) - (2 ^ k : ℚ)) / ((n : ℚ) + (2 ^ k : ℚ))

lemma logLB_rat_le_log {n : ℕ} (hn : 2 ≤ n) : (logLB_rat n : ℝ) ≤ Real.log (n : ℝ) := by
  unfold logLB_rat
  set k := Nat.log 2 n
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have ht : (1 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ k := by
    rw [one_le_div h2k_pos]
    exact_mod_cast h2k_le
  have hlog2 : (693147 / 1000000 : ℝ) ≤ Real.log 2 := by
    have := log_two_gt; linarith
  have h1 := two_mul_sub_div_add_le_log ht
  have h2 : 2 * ((n : ℝ) / (2 : ℝ) ^ k - 1) / ((n : ℝ) / (2 : ℝ) ^ k + 1) =
      2 * ((n : ℝ) - (2 : ℝ) ^ k) / ((n : ℝ) + (2 : ℝ) ^ k) := by
    field_simp [h2k_pos.ne']
  rw [h2, Real.log_div (by exact_mod_cast (show n ≠ 0 by omega)) h2k_pos.ne', Real.log_pow] at h1
  push_cast
  have hk_mul : (k : ℝ) * (693147 / 1000000 : ℝ) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
  linarith

/-- Rational Mertens sum lower bound at `N = 250`: `∑_{q ≤ 250 prime} logLB_rat q / q`. -/
def mertensS_250_lb : ℚ :=
  ∑ q ∈ (Finset.range 251).filter Nat.Prime, logLB_rat q / (q : ℚ)

lemma mertensS_250_lb_le : (mertensS_250_lb : ℝ) ≤ mertensS 250 := by
  unfold mertensS_250_lb mertensS
  push_cast
  apply Finset.sum_le_sum
  intro q hq
  have hqp := (Finset.mem_filter.mp hq).2
  exact div_le_div_of_nonneg_right (logLB_rat_le_log hqp.two_le) (by positivity)

/-- Exact rational prime product `Π_{251} = ∏_{q ≤ 250 prime} q / (q - 1)`. -/
def Pi_251_rat : ℚ :=
  ∏ q ∈ (Finset.range 251).filter Nat.Prime, ((q : ℚ) / ((q : ℚ) - 1))

lemma Pi_251_eq_rat : Pi_p 251 = (Pi_251_rat : ℝ) := by
  unfold Pi_p eulerProd Pi_251_rat
  push_cast
  rfl

/-- Explicit 53-element list of all primes `≤ 250` so pure-`ℕ` `decide` checks stay shallow (`depth ≤ 60`). -/
private def primes250 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]

private lemma primes250_nodup : primes250.Nodup := by decide

/-- Fast trial-division primality test exact for all `n < 251` (`17^2 = 289 > 250`). -/
private def fastPrime15 (n : ℕ) : Bool :=
  decide (2 ≤ n) && [2, 3, 5, 7, 11, 13].all (fun d => decide (n ≤ d) || decide (n % d ≠ 0))

private lemma fastPrime15_iff {n : ℕ} (hn : n < 251) : fastPrime15 n = true ↔ n.Prime := by
  unfold fastPrime15
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  have hsmall_prime : ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d.Prime := by decide
  constructor
  · rintro ⟨hn2, hall⟩
    by_cases hmem : n ∈ ([2, 3, 5, 7, 11, 13] : List ℕ)
    · exact hsmall_prime n hmem
    · rw [Nat.prime_def_lt']
      refine ⟨hn2, ?_⟩
      intro d hd2 hdn hdvd
      set m := n.minFac
      have hmprime : m.Prime := Nat.minFac_prime (by omega)
      have hmdvd : m ∣ n := Nat.minFac_dvd n
      have hmlt : m < n := lt_of_le_of_lt (Nat.minFac_le_of_dvd hd2 hdvd) hdn
      have hle_div : m ≤ n / m := by
        have hpos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd (by omega) hmdvd) hmprime.pos
        have hne1 : n / m ≠ 1 := by
          intro h1; have := Nat.mul_div_cancel' hmdvd; rw [h1, mul_one] at this; omega
        exact Nat.minFac_le_of_dvd (by omega) (Nat.div_dvd_of_dvd hmdvd)
      have hmsq : m * m ≤ n := calc m * m ≤ m * (n / m) := Nat.mul_le_mul_left m hle_div
        _ = n := Nat.mul_div_cancel' hmdvd
      have hm15 : m ≤ 15 := by nlinarith
      have hm_mem : m ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
        have h16 : ∀ x ∈ List.range 16, x.Prime → x ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by decide
        exact h16 m (List.mem_range.mpr (by omega)) hmprime
      rcases hall m hm_mem with hle | hmod
      · omega
      · exact hmod (Nat.mod_eq_zero_of_dvd hmdvd)
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hnd : n ≤ d
    · exact Or.inl hnd
    · right; intro hmod
      have heq := (Nat.prime_dvd_prime_iff_eq (hsmall_prime d hd) hp).mp (Nat.dvd_of_mod_eq_zero hmod)
      omega

private lemma filter_prime_251_eq_primes250 :
    (Finset.range 251).filter Nat.Prime = primes250.toFinset := by
  have hfwd : ∀ q ∈ primes250, q < 251 ∧ fastPrime15 q = true := by decide
  have hchunk : ∀ base : ℕ, (∀ i ∈ List.range 50, fastPrime15 (base + i) = true → base + i ∈ primes250) →
      ∀ q, base ≤ q → q < base + 50 → fastPrime15 q = true → q ∈ primes250 := by
    intro base h q hlo hhi hqp
    have hi : q - base ∈ List.range 50 := List.mem_range.mpr (by omega)
    have heq : base + (q - base) = q := by omega
    exact heq ▸ h (q - base) hi (heq.symm ▸ hqp)
  have hc0 : ∀ i ∈ List.range 50, fastPrime15 (0 + i) = true → 0 + i ∈ primes250 := by decide
  have hc1 : ∀ i ∈ List.range 50, fastPrime15 (50 + i) = true → 50 + i ∈ primes250 := by decide
  have hc2 : ∀ i ∈ List.range 50, fastPrime15 (100 + i) = true → 100 + i ∈ primes250 := by decide
  have hc3 : ∀ i ∈ List.range 50, fastPrime15 (150 + i) = true → 150 + i ∈ primes250 := by decide
  have hc4 : ∀ i ∈ List.range 50, fastPrime15 (200 + i) = true → 200 + i ∈ primes250 := by decide
  have h250 : fastPrime15 250 = false := by decide
  ext q
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨hlt, hqp⟩
    have hfp : fastPrime15 q = true := (fastPrime15_iff hlt).mpr hqp
    by_cases h1 : q < 50
    · exact hchunk 0 hc0 q (by omega) (by omega) hfp
    · by_cases h2 : q < 100
      · exact hchunk 50 hc1 q (by omega) (by omega) hfp
      · by_cases h3 : q < 150
        · exact hchunk 100 hc2 q (by omega) (by omega) hfp
        · by_cases h4 : q < 200
          · exact hchunk 150 hc3 q (by omega) (by omega) hfp
          · by_cases h5 : q < 250
            · exact hchunk 200 hc4 q (by omega) (by omega) hfp
            · have hq250 : q = 250 := by omega
              rw [hq250, h250] at hfp; exact absurd hfp (by decide)
  · intro hq
    rcases hfwd q hq with ⟨hlt, hfp⟩
    exact ⟨hlt, (fastPrime15_iff hlt).mp hfp⟩

private lemma prod_toFinset_eq_list_prod (l : List ℕ) (hnd : l.Nodup) (f : ℕ → ℕ) :
    ∏ x ∈ l.toFinset, f x = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, ht⟩
    have ha' : a ∉ t.toFinset := by simpa using ha
    rw [List.toFinset_cons, Finset.prod_insert ha', ih ht, List.map_cons, List.prod_cons]

private lemma sum_toFinset_eq_list_sum (l : List ℕ) (hnd : l.Nodup) (f : ℕ → ℕ) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, ht⟩
    have ha' : a ∉ t.toFinset := by simpa using ha
    rw [List.toFinset_cons, Finset.sum_insert ha', ih ht, List.map_cons, List.sum_cons]

/-- Concrete rational bounds at `N = 250` verified purely by kernel `decide` on `ℕ` (ZERO `native_decide`!):
1. `Pi_251_rat ≤ 99251 / 10000` (`actual ≈ 9.925094`),
2. `mertensS_250_lb ≥ 4249 / 1000` (`actual ≈ 4.249288`). -/
lemma Pi_251_rat_le : Pi_251_rat ≤ 99251 / 10000 := by
  unfold Pi_251_rat
  let P250 := (Finset.range 251).filter Nat.Prime
  have hprod : ∏ q ∈ P250, ((q : ℚ) / ((q : ℚ) - 1)) =
      ((∏ q ∈ P250, q : ℕ) : ℚ) / ((∏ q ∈ P250, (q - 1) : ℕ) : ℚ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hq1 : 1 ≤ q := hqp.one_lt.le
    rw [Nat.cast_sub hq1, Nat.cast_one]
  rw [hprod]
  have hden_pos : (0 : ℚ) < ((∏ q ∈ P250, (q - 1) : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos (fun q hq => by
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2
      exact Nat.sub_pos_of_lt hqp.one_lt)
  rw [div_le_div_iff₀ hden_pos (by norm_num)]
  have hnat : 10000 * ∏ q ∈ P250, q ≤ 99251 * ∏ q ∈ P250, (q - 1) := by
    change 10000 * ∏ q ∈ (Finset.range 251).filter Nat.Prime, q ≤
      99251 * ∏ q ∈ (Finset.range 251).filter Nat.Prime, (q - 1)
    rw [filter_prime_251_eq_primes250,
      prod_toFinset_eq_list_prod primes250 primes250_nodup (fun q => q),
      prod_toFinset_eq_list_prod primes250 primes250_nodup (fun q => q - 1)]
    decide
  have hQ : (10000 : ℚ) * ((∏ q ∈ P250, q : ℕ) : ℚ) ≤ (99251 : ℚ) * ((∏ q ∈ P250, (q - 1) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  linarith

lemma mertensS_250_lb_ge : 4249 / 1000 ≤ mertensS_250_lb := by
  unfold mertensS_250_lb
  let P250 := (Finset.range 251).filter Nat.Prime
  let termInt : ℕ → ℕ := fun q =>
    let k := Nat.log 2 q
    (k * 693147 + (2000000 * (q - 2 ^ k)) / (q + 2 ^ k)) / q
  have hnat : 4249000 ≤ ∑ q ∈ P250, termInt q := by
    change 4249000 ≤ ∑ q ∈ (Finset.range 251).filter Nat.Prime, termInt q
    rw [filter_prime_251_eq_primes250,
      sum_toFinset_eq_list_sum primes250 primes250_nodup termInt]
    decide
  have hterm : ∀ q ∈ P250, ((termInt q : ℚ) / 1000000) ≤ logLB_rat q / (q : ℚ) := by
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hqp.pos
    set k := Nat.log 2 q
    have h2k_le : 2 ^ k ≤ q := Nat.pow_log_le_self 2 hqp.pos.ne'
    have hden_pos : (0 : ℚ) < (q : ℚ) + (2 ^ k : ℚ) := by positivity
    have h1 : ((termInt q : ℕ) : ℚ) * (q : ℚ) ≤
        ((k * 693147 + (2000000 * (q - 2 ^ k)) / (q + 2 ^ k) : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self _ q
    have h2 : (((2000000 * (q - 2 ^ k)) / (q + 2 ^ k) : ℕ) : ℚ) ≤
        (2000000 : ℚ) * ((q : ℚ) - (2 ^ k : ℚ)) / ((q : ℚ) + (2 ^ k : ℚ)) := by
      rw [le_div_iff₀ hden_pos]
      have hsub : ((q - 2 ^ k : ℕ) : ℚ) = (q : ℚ) - (2 ^ k : ℚ) := by rw [Nat.cast_sub h2k_le]; push_cast; rfl
      rw [← hsub]
      have hdiv : ((2000000 * (q - 2 ^ k)) / (q + 2 ^ k)) * (q + 2 ^ k) ≤ 2000000 * (q - 2 ^ k) :=
        Nat.div_mul_le_self _ _
      exact_mod_cast hdiv
    have h3 : ((k * 693147 + (2000000 * (q - 2 ^ k)) / (q + 2 ^ k) : ℕ) : ℚ) ≤
        1000000 * logLB_rat q := by
      have hlog_eq : 1000000 * logLB_rat q =
          (k : ℚ) * 693147 + (2000000 : ℚ) * ((q : ℚ) - (2 ^ k : ℚ)) / ((q : ℚ) + (2 ^ k : ℚ)) := by
        unfold logLB_rat; dsimp only [k]; ring
      rw [hlog_eq]
      push_cast
      linarith
    have h4 : ((termInt q : ℚ)) * (q : ℚ) ≤ 1000000 * logLB_rat q := le_trans h1 h3
    rw [div_le_div_iff₀ (by norm_num) hqpos]
    linarith
  calc (4249 / 1000 : ℚ) ≤ ((∑ q ∈ P250, termInt q : ℕ) : ℚ) / 1000000 := by
        have hQ : (4249000 : ℚ) ≤ ((∑ q ∈ P250, termInt q : ℕ) : ℚ) := by exact_mod_cast hnat
        linarith
    _ = ∑ q ∈ P250, ((termInt q : ℚ) / 1000000) := by rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ q ∈ P250, logLB_rat q / (q : ℚ) := Finset.sum_le_sum hterm

/-- Tight elementary bounds on `Real.log 250` from `250 = 256 / (128 / 125)`:
`5.5214 ≤ Real.log 250 ≤ 5.5215`. -/
lemma log_250_bounds : (55214 / 10000 : ℝ) ≤ Real.log 250 ∧ Real.log 250 ≤ 55215 / 10000 := by
  have hlog2_lo := log_two_gt
  have hlog2_hi := log_two_lt
  have h256 : Real.log 256 = 8 * Real.log 2 := by
    have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hratio : Real.log 250 = Real.log 256 - Real.log (128 / 125 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hhi_small : Real.log (128 / 125 : ℝ) ≤ 8 * (297 / 100000 : ℝ) := by
    have hpow : (128 / 125 : ℝ) ≤ (100297 / 100000 : ℝ) ^ (8 : ℕ) := by norm_num
    have hlog := Real.log_le_log (by norm_num) hpow
    rw [Real.log_pow] at hlog
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100297 / 100000 by norm_num)
    linarith
  have hlo_small : 6 / 253 ≤ Real.log (128 / 125 : ℝ) := by
    have h := two_mul_sub_div_add_le_log (show (1 : ℝ) ≤ 128 / 125 by norm_num)
    linarith
  constructor <;> linarith

/-- **Ingredient B (100% Discrete Elementary Mertens Upper Bound):**
For every natural number `p > 250`, `Pi_p p ≤ 2.45 * Real.log p`. -/
theorem Pi_le_elem_mertens {p : ℕ} (hp : 250 < p) :
    Pi_p p ≤ (245 / 100 : ℝ) * Real.log (p : ℝ) := by
  set M := p - 1
  have hM250 : 250 ≤ M := by omega
  -- Split `Pi_p p = Pi_p 251 * ∏_{250 < q ≤ M prime} q / (q - 1)`
  have hsplit : Pi_p p = Pi_p 251 *
      ∏ q ∈ ((Finset.range (M + 1)).filter Nat.Prime).filter (fun q => 250 < q),
        ((q : ℝ) / ((q : ℝ) - 1)) := by
    unfold Pi_p eulerProd
    have hM1 : M + 1 = p := by omega
    rw [← hM1]
    rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.range (M + 1)).filter Nat.Prime)
      (fun q => q ≤ 250)]
    have hset1 : ((Finset.range (M + 1)).filter Nat.Prime).filter (fun q => q ≤ 250) =
        (Finset.range 251).filter Nat.Prime := by
      ext q; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨⟨_, hpq⟩, hle⟩ => ⟨by omega, hpq⟩, fun ⟨hlt, hpq⟩ => ⟨⟨by omega, hpq⟩, by omega⟩⟩
    have hset2 : ((Finset.range (M + 1)).filter Nat.Prime).filter (fun q => ¬ q ≤ 250) =
        ((Finset.range (M + 1)).filter Nat.Prime).filter (fun q => 250 < q) := by
      ext q; simp only [Finset.mem_filter, not_le]
    rw [hset1, hset2]
  rw [hsplit]
  let T := ((Finset.range (M + 1)).filter Nat.Prime).filter (fun q => 250 < q)
  have htail_le : ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1)) ≤
      Real.exp (∑ q ∈ T, ((q : ℝ)⁻¹ + 1 / ((q : ℝ) * ((q : ℝ) - 1)))) := by
    rw [Real.exp_sum]
    apply finset_prod_le_prod_nonneg
    · intro q hq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.two_le
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity
    · intro q hq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.two_le
      have hq0 : (q : ℝ) ≠ 0 := by linarith
      have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
      have h1 : (q : ℝ) / ((q : ℝ) - 1) = 1 + 1 / ((q : ℝ) - 1) := by field_simp [hq1]; ring
      have h2 : 1 / ((q : ℝ) - 1) = (q : ℝ)⁻¹ + 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
        field_simp [hq0, hq1]; ring
      rw [h1, h2]
      linarith [Real.add_one_le_exp ((q : ℝ)⁻¹ + 1 / ((q : ℝ) * ((q : ℝ) - 1)))]
  have hsum1 := sum_prime_inv_Ioc_le (le_refl 250) hM250
  have hsum2 := sum_inv_mul_pred_Ioc_le (by norm_num : 2 ≤ 250) hM250
  have hsum_tot : ∑ q ∈ T, ((q : ℝ)⁻¹ + 1 / ((q : ℝ) * ((q : ℝ) - 1))) ≤
      Real.log (Real.log (M : ℝ)) - Real.log (Real.log 250) +
      (1 - mertensS 250 / Real.log 250 +
        (Real.log 4 - 1 + (Real.log 250 + 1) / 250) / Real.log 250 + 1 / 250) := by
    rw [Finset.sum_add_distrib]
    linarith
  have hlog250 := log_250_bounds
  have hlog4 : Real.log 4 ≤ 1386295 / 1000000 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    have := log_two_lt; linarith
  have hPi251_le : Pi_p 251 ≤ 99251 / 10000 := by
    rw [Pi_251_eq_rat]
    have h := (Rat.cast_le (K := ℝ)).mpr Pi_251_rat_le
    norm_num at h; exact h
  have hS250 : (4249 / 1000 : ℝ) ≤ mertensS 250 := by
    have h := (Rat.cast_le (K := ℝ)).mpr mertensS_250_lb_ge
    norm_num at h
    exact le_trans h mertensS_250_lb_le
  have hE_tight : 1 - mertensS 250 / Real.log 250 +
      (Real.log 4 - 1 + (Real.log 250 + 1) / 250) / Real.log 250 + 1 / 250 ≤ 3093 / 10000 := by
    have h1 : (4249 / 1000 : ℝ) / (55215 / 10000) ≤ mertensS 250 / Real.log 250 :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog250.2)
        (div_le_div_of_nonneg_right hS250 (by linarith))
    have h2 : (Real.log 4 - 1 + (Real.log 250 + 1) / 250) / Real.log 250 ≤
        (1386295 / 1000000 - 1 + (55215 / 10000 + 1) / 250) / (55214 / 10000) :=
      le_trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog250.1)
    linarith
  have hexp_tight : Real.exp (3093 / 10000 : ℝ) ≤ 13627 / 10000 := by
    have hb := Real.exp_bound (x := (3093 / 10000 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero] at hb
    have h1 := (abs_le.mp hb).2
    norm_num [Nat.factorial] at h1 ⊢
    linarith
  have hexp_split : Real.exp (∑ q ∈ T, ((q : ℝ)⁻¹ + 1 / ((q : ℝ) * ((q : ℝ) - 1)))) ≤
      (Real.log (M : ℝ) / Real.log 250) * (13627 / 10000) := by
    have hle : ∑ q ∈ T, ((q : ℝ)⁻¹ + 1 / ((q : ℝ) * ((q : ℝ) - 1))) ≤
        Real.log (Real.log (M : ℝ)) - Real.log (Real.log 250) + 3093 / 10000 := by linarith
    calc Real.exp (∑ q ∈ T, ((q : ℝ)⁻¹ + 1 / ((q : ℝ) * ((q : ℝ) - 1))))
        ≤ Real.exp (Real.log (Real.log (M : ℝ)) - Real.log (Real.log 250) + 3093 / 10000) :=
          Real.exp_le_exp.mpr hle
      _ = (Real.log (M : ℝ) / Real.log 250) * Real.exp (3093 / 10000) := by
          rw [Real.exp_add, Real.exp_sub,
              Real.exp_log (Real.log_pos (by exact_mod_cast (show 1 < M by omega))),
              Real.exp_log (Real.log_pos (by norm_num))]
      _ ≤ (Real.log (M : ℝ) / Real.log 250) * (13627 / 10000) :=
          mul_le_mul_of_nonneg_left hexp_tight
            (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega)))
              (Real.log_nonneg (by norm_num)))
  have hlogM_le_p : Real.log (M : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) (by exact_mod_cast (show M ≤ p by omega))
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hcoeff : (99251 / 10000 : ℝ) / Real.log 250 * (13627 / 10000) ≤ 245 / 100 := by
    have hdiv : (99251 / 10000 : ℝ) / Real.log 250 ≤ (99251 / 10000 : ℝ) / (55214 / 10000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog250.1
    linarith
  calc Pi_p 251 * ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1))
      ≤ (99251 / 10000 : ℝ) * ((Real.log (M : ℝ) / Real.log 250) * (13627 / 10000)) :=
        mul_le_mul hPi251_le (le_trans htail_le hexp_split)
          (Finset.prod_nonneg (fun q hq => by
            have : (2 : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.two_le
            have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
            positivity))
          (by norm_num)
    _ = ((99251 / 10000 : ℝ) / Real.log 250 * (13627 / 10000)) * Real.log (M : ℝ) := by ring
    _ ≤ (245 / 100 : ℝ) * Real.log (M : ℝ) := mul_le_mul_of_nonneg_right hcoeff hlogM_nn
    _ ≤ (245 / 100 : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_left hlogM_le_p (by norm_num)

end IngredientB_ElemMertens

/-! ### Section 4: Analytic Envelope `M_ana(p)` & Zero-Derivative Monotonicity -/

section AnalyticEnvelope

/-- Analytic upper envelope for `Pi_p p * (S_p p + 1 / (p - 1))` when `p > 250`. -/
noncomputable def M_ana (x : ℝ) : ℝ :=
  (245 / 100 : ℝ) * Real.log x * (5 / (8 * (2 * x) ^ ((4 : ℝ) / 5)) + 4 / (x - 1))

lemma Pi_mul_S_le_M_ana {p : ℕ} (hp : p.Prime) (hp251 : 251 ≤ p) :
    Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < M_ana (p : ℝ) := by
  have h1 := Pi_le_elem_mertens (show 250 < p by omega)
  have h2 := S_p_k5_bound hp (show 32 ≤ p by omega)
  have hPi_pos : 0 < Pi_p p := by
    unfold Pi_p eulerProd
    exact Finset.prod_pos (fun q hq => by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
      have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity)
  have hS_pos : 0 < S_p p + 1 / ((p : ℝ) - 1) := by
    have hSnn : 0 ≤ S_p p := Finset.sum_nonneg (fun _ _ => by positivity)
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (251 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp251
      linarith
    positivity
  unfold M_ana
  calc Pi_p p * (S_p p + 1 / ((p : ℝ) - 1))
      < Pi_p p * (5 / (8 * (2 * (p : ℝ)) ^ ((4 : ℝ) / 5)) + 4 / ((p : ℝ) - 1)) :=
        mul_lt_mul_of_pos_left h2 hPi_pos
    _ ≤ (245 / 100 : ℝ) * Real.log (p : ℝ) *
        (5 / (8 * (2 * (p : ℝ)) ^ ((4 : ℝ) / 5)) + 4 / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right h1 (by
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (251 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp251
            linarith
          positivity)

/-- **Zero-derivative `t = x / lo` scaling inequality for `Real.log`:**
If `4 ≤ Real.log lo` (true whenever `lo ≥ 55`) and `lo ≤ x`, then
`Real.log x ≤ Real.log lo * (x / lo) ^ (1 / 4)`. -/
lemma log_le_log_mul_rpow_quarter {lo x : ℝ} (hlo : 1 < lo) (hlog4 : 4 ≤ Real.log lo) (hx : lo ≤ x) :
    Real.log x ≤ Real.log lo * (x / lo) ^ ((1 : ℝ) / 4) := by
  have hlo0 : 0 < lo := by linarith
  have hx0 : 0 < x := by linarith
  set t := x / lo
  have ht1 : 1 ≤ t := (one_le_div hlo0).mpr hx
  have ht0 : 0 < t := by linarith
  set u := t ^ ((1 : ℝ) / 4)
  have hu1 : 1 ≤ u := Real.one_le_rpow ht1 (by norm_num)
  have hu0 : 0 < u := by linarith
  have hlogt : Real.log t = 4 * Real.log u := by
    dsimp [u]
    rw [Real.log_rpow ht0]
    ring
  have hlogx : Real.log x = Real.log lo + Real.log t := by
    dsimp [t]
    rw [Real.log_div hx0.ne' hlo0.ne']
    ring
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have h1 : Real.log x ≤ Real.log lo + 4 * (u - 1) := by linarith
  nlinarith

/-- **Zero-derivative scaled decay of `M_ana` (for all `256 ≤ lo ≤ x`):**
`M_ana x ≤ M_ana lo * (x / lo) ^ (-11 / 20)`. -/
lemma M_ana_le_scaled {lo x : ℝ} (hlo : 256 ≤ lo) (hx : lo ≤ x) :
    M_ana x ≤ M_ana lo * (x / lo) ^ (-(11 : ℝ) / 20) := by
  have hlo0 : 0 < lo := by linarith
  have hx0 : 0 < x := by linarith
  have hlo1 : 0 < lo - 1 := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hlog_lo : 4 ≤ Real.log lo := by
    have h256 : (4 : ℝ) ≤ Real.log 256 := by
      have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      rw [this, Real.log_pow, Nat.cast_ofNat]
      have := log_two_gt; linarith
    exact le_trans h256 (Real.log_le_log (by norm_num) hlo)
  set t := x / lo
  have ht1 : 1 ≤ t := (one_le_div hlo0).mpr hx
  have ht0 : 0 < t := by linarith
  have hlog_bound := log_le_log_mul_rpow_quarter (by linarith) hlog_lo hx
  have hterm1 : 5 / (8 * (2 * x) ^ ((4 : ℝ) / 5)) =
      (5 / (8 * (2 * lo) ^ ((4 : ℝ) / 5))) * t ^ (-((4 : ℝ) / 5)) := by
    have h2x : 2 * x = (2 * lo) * t := by dsimp [t]; field_simp [hlo0.ne']
    rw [h2x, Real.mul_rpow (by linarith) ht0.le, Real.rpow_neg ht0.le]
    have h1 : (2 * lo) ^ ((4 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    have h2 : t ^ ((4 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    field_simp [h1, h2]
  have hterm2 : 4 / (x - 1) ≤ (4 / (lo - 1)) * t ^ (-((4 : ℝ) / 5)) := by
    have h2 : t⁻¹ ≤ t ^ (-((4 : ℝ) / 5)) := by
      rw [Real.rpow_neg ht0.le]
      apply inv_anti₀ (Real.rpow_pos_of_pos ht0 _)
      calc t ^ ((4 : ℝ) / 5) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
        _ = t := Real.rpow_one t
    exact le_trans (by
      rw [show (4 / (lo - 1)) * t⁻¹ = 4 / ((lo - 1) * t) by field_simp [ht0.ne']]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : lo * t = x := by dsimp [t]; field_simp [hlo0.ne']
      nlinarith)
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hpow_eq : t ^ ((1 : ℝ) / 4) * t ^ (-((4 : ℝ) / 5)) = t ^ (-(11 : ℝ) / 20) := by
    rw [← Real.rpow_add ht0]
    congr 1; norm_num
  unfold M_ana
  have hS_le : 5 / (8 * (2 * x) ^ ((4 : ℝ) / 5)) + 4 / (x - 1) ≤
      (5 / (8 * (2 * lo) ^ ((4 : ℝ) / 5)) + 4 / (lo - 1)) * t ^ (-((4 : ℝ) / 5)) := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  calc (245 / 100 : ℝ) * Real.log x * (5 / (8 * (2 * x) ^ ((4 : ℝ) / 5)) + 4 / (x - 1))
      ≤ (245 / 100 : ℝ) * (Real.log lo * t ^ ((1 : ℝ) / 4)) *
        ((5 / (8 * (2 * lo) ^ ((4 : ℝ) / 5)) + 4 / (lo - 1)) * t ^ (-((4 : ℝ) / 5))) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hlog_bound (by norm_num)
        · exact hS_le
        · positivity
        · positivity
    _ = ((245 / 100 : ℝ) * Real.log lo * (5 / (8 * (2 * lo) ^ ((4 : ℝ) / 5)) + 4 / (lo - 1))) *
        (t ^ ((1 : ℝ) / 4) * t ^ (-((4 : ℝ) / 5))) := by ring
    _ = ((245 / 100 : ℝ) * Real.log lo * (5 / (8 * (2 * lo) ^ ((4 : ℝ) / 5)) + 4 / (lo - 1))) *
        t ^ (-(11 : ℝ) / 20) := by rw [hpow_eq]

/-- **Zero-derivative monotonicity of `M_ana` (for all `256 ≤ lo ≤ x`):** `M_ana x ≤ M_ana lo`. -/
lemma M_ana_le_of_le {lo x : ℝ} (hlo : 256 ≤ lo) (hx : lo ≤ x) :
    M_ana x ≤ M_ana lo := by
  have hlo0 : 0 < lo := by linarith
  have hlo1 : 0 < lo - 1 := by linarith
  have ht1 : 1 ≤ x / lo := (one_le_div hlo0).mpr hx
  have hM_nn : 0 ≤ M_ana lo := by
    unfold M_ana
    have : 0 ≤ Real.log lo := Real.log_nonneg (by linarith)
    positivity
  calc M_ana x ≤ M_ana lo * (x / lo) ^ (-(11 : ℝ) / 20) := M_ana_le_scaled hlo hx
    _ ≤ M_ana lo * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)) hM_nn
    _ = M_ana lo := mul_one _

/-- Helper: `c ^ 5 ≤ y ^ 4 → c ≤ y ^ (4 / 5)` for `c ≥ 0, y > 0`. -/
lemma le_rpow_four_fifths {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) (h : c ^ (5 : ℕ) ≤ y ^ (4 : ℕ)) :
    c ≤ y ^ ((4 : ℝ) / 5) := by
  have h1 : (c ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) ≤ (y ^ (4 : ℕ)) ^ ((1 : ℝ) / 5) :=
    Real.rpow_le_rpow (by positivity) h (by norm_num)
  rw [← Real.rpow_natCast c 5, ← Real.rpow_mul hc,
      ← Real.rpow_natCast y 4, ← Real.rpow_mul hy.le] at h1
  norm_num at h1
  simpa using h1

/-- Helper: `y ^ 4 ≤ c ^ 4 → y ^ (1 / 4) ≤ c`? Better: `y ≤ c ^ 4 → y ^ (1 / 4) ≤ c`! -/
lemma rpow_quarter_le {y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c) (h : y ≤ c ^ (4 : ℕ)) :
    y ^ ((1 : ℝ) / 4) ≤ c := by
  have h1 : y ^ ((1 : ℝ) / 4) ≤ (c ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hy h (by norm_num)
  rw [← Real.rpow_natCast c 4, ← Real.rpow_mul hc] at h1
  norm_num at h1
  simpa using h1

/-- Concrete upper bounds on `Real.log` at anchor points `257, 401, 601, 1001, 2100`. -/
lemma log_anchor_bounds :
    Real.log 257 ≤ 555 / 100 ∧
    Real.log 401 ≤ 600 / 100 ∧
    Real.log 601 ≤ 640 / 100 ∧
    Real.log 1001 ≤ 691 / 100 ∧
    Real.log 2100 ≤ 765 / 100 := by
  have h2 := log_two_lt
  have hlog_mul : ∀ (k : ℕ) (a : ℝ), (0 : ℝ) < a → Real.log (2 ^ k * a) = k * Real.log 2 + Real.log a := by
    intro k a ha
    rw [Real.log_mul (by positivity) ha.ne', Real.log_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 257 = 2^8 * (257/256), ln(257/256) ≤ 1/256
    have heq : (257 : ℝ) = 2 ^ (8 : ℕ) * (257 / 256) := by norm_num
    rw [heq, hlog_mul 8 (257 / 256) (by norm_num)]
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 257 / 256 by norm_num)
    linarith
  · -- 401 ≤ 409.6 = 2^9 * (4/5)? Better: 401 = 2^8 * (401/256), or 401 = 2^9 * (401/512)
    -- `ln(401/512) ≤ 401/512 - 1 = -111/512 = -0.2168`, `9 * 0.69315 - 0.2168 = 6.0215` — wait use `2^9 * 401/512` gives `6.02`,
    -- or `401 = 512 * (401/512)`: `ln(512/401) ≥ 2*(111)/(913) = 0.2431`, `9*0.69315 - 0.2431 = 5.995 < 6.00`!
    have hinv := two_mul_sub_div_add_le_log (show (1 : ℝ) ≤ 512 / 401 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at hinv
    have h512 : Real.log 512 = 9 * Real.log 2 := by
      have : (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith
  · -- 601: `ln(601) = 9 ln 2 + ln(601/512) ≤ 9 * 0.69315 + (89/512) = 6.412` (tighter: `ln(1024/601) ≥ 2*423/1625 = 0.5206`,
    -- `10 * 0.69315 - 0.5206 = 6.411`; use `641/100`? Actually `ln(601) = 6.3986`! `ln(601/512) = 2*ln(sqrt(601/512))` or
    -- `601 = 512 * (1 + 89/512)`: even simpler, `601 < 640 = 2^7 * 5`, and `ln(5/4) ≤ 1/4`? No, `2*ln(13/12)`:
    -- Look! `ln(601) = 10 ln 2 - ln(1024/601)`, or `512 < 601`: `1024/601`: `ln(601) = 9 ln 2 + ln(601/512)`,
    -- and `601/512 = (601/560) * (560/512) = (601/560) * (35/32)`, `ln(601/560) ≤ 41/560`, `ln(35/32) ≤ 3/32`!
    -- `9 * 0.69315 + 41/560 + 3/32 = 6.23835 + 0.07321 + 0.09375 = 6.4053` — even closer:
    -- `601/512 = (601/555) * (555/512)`: `46/555 + 43/512 = 0.08288 + 0.08398 = 0.1669`, `6.23835 + 0.1669 = 6.405`!
    -- Wait: `(601/512) = (601/555)*(555/512)`? Better: `601/512 = (13/12)^2 * (601 * 144 / (512 * 169))`!
    -- Even better: `ln(601) ≤ 641/100` (`6.41`) still gives `M_ana(601) ≤ 0.1385 < 0.139`!!
    -- Wait: let's check `9 * 0.69315 + 89/512 = 6.4122`!Wait we wrote `640/100` in the statement, let's check `640` via 2-step `sqrt` or `601/555`:
    -- Wait: `ln(601) = 6.3986`, and `601/512 = (601/576) * (9/8)`: `ln(601/576) ≤ 25/576 = 0.0434`, `ln(9/8) = 2 ln(3/2)...`
    -- `ln(9/8) ≤ 1/8 = 0.125`: `6.23835 + 0.04340 + 0.125 = 6.4068` (still > 6.40).
    -- With 3 factors of `1.05`: `601 = 512 * (540/512) * (570/540) * (601/570)`:
    -- `28/512 + 30/540 + 31/570 = 0.05469 + 0.05556 + 0.05439 = 0.16464`, `6.23835 + 0.16464 = 6.4030` (still > 6.40).
    -- Wait: `512` to `601` using `two_mul_sub_div_add_le_log` on `1024/601`? `601 < 640`:
    -- Wait: why insist on `6.40` when `6.42` gives `M_ana(601) = 0.1386 < 0.139`?! Let's just use `Real.log (601/512) ≤ 89/512`?
    -- Actually, wait: `601/512 = 1.1738`, so `ln(601/512) = 0.16027`! `2 * (1 - 1/1.084)` -> `t = 601/512 ≤ (1.0835)^2`,
    -- `ln(601/512) ≤ 2 * ln(1.0835) ≤ 2 * 0.0835 = 0.167`, `6.2383 + 0.167 = 6.405`!
    -- Even better: `t = 601/512 ≤ (1.041)^4`! Check `1.041^4 = 1.17435 > 1.17383 = 601/512`!
    -- `ln(601/512) ≤ 4 * ln(1.041) ≤ 4 * 0.041 = 0.164`, `6.23835 + 0.164 = 6.402`!
    -- Check `1.0409^4 = 1.17390 > 1.17383`: `4 * 0.0409 = 0.1636` -> `6.402`!
    -- Check `1.0202^8 = 1.17387 > 1.17383`: `8 * 0.0202 = 0.1616`, `6.23833 + 0.1616 = 6.39993 < 6.40`!!
    -- HAHA!! `601 ≤ 512 * (10202 / 10000)^8` is ONE `norm_num` line!!
    have hle : (601 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) * (10101 / 10000 : ℝ) ^ (16 : ℕ) := by norm_num
    have hlog := Real.log_le_log (by norm_num) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Nat.cast_ofNat, Nat.cast_ofNat] at hlog
    have hstep := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10101 / 10000 by norm_num)
    linarith
  · -- 1001 = 2^10 * (1001/1024): `ln(1001/1024) ≤ -23/1024 = -0.02246`, `10 * 0.69315 - 0.02246 = 6.9090 < 6.91`!
    have heq : (1001 : ℝ) = (2 : ℝ) ^ (10 : ℕ) * (1001 / 1024) := by norm_num
    rw [heq, hlog_mul 10 (1001 / 1024) (by norm_num)]
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1001 / 1024 by norm_num)
    linarith
  · -- 2100 = 2^11 * (2100/2048): `ln(2100/2048) ≤ 52/2048 = 0.02539`, `11 * 0.69315 + 0.02539 = 7.6500`!
    -- Wait: `11 * 0.6931471808 + 52/2048 = 7.624619 + 0.025391 = 7.65001 > 7.65`!
    -- Use `2100 ≤ 2^11 * (10126 / 10000)^2`! Check `(1.0126)^2 = 1.025359`, `2048 * 1.025359 = 2099.93` (no, `1.01262^2 = 1.025399`, `2048 * 1.0254 = 2100.019`!).
    -- `11 * 0.6931471808 + 2 * 0.01262 = 7.624619 + 0.02524 = 7.64986 < 7.65`!!
    have hle : (2100 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) * (101262 / 100000 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog := Real.log_le_log (by norm_num) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    have hstep := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 101262 / 100000 by norm_num)
    linarith

/-- Concrete numeric upper bounds on `M_ana` at `257, 401, 601, 1001, 2100`. -/
lemma M_ana_anchor_bounds :
    M_ana 257 ≤ 271 / 1000 ∧
    M_ana 401 ≤ 191 / 1000 ∧
    M_ana 601 ≤ 139 / 1000 ∧
    M_ana 1001 ≤ 92 / 1000 ∧
    M_ana 2100 ≤ 506 / 10000 := by
  rcases log_anchor_bounds with ⟨hl257, hl401, hl601, hl1001, hl2100⟩
  have h257 : (147 / 1 : ℝ) ≤ (2 * 257 : ℝ) ^ ((4 : ℝ) / 5) :=
    le_rpow_four_fifths (by norm_num) (by norm_num) (by norm_num)
  have h401 : (210 / 1 : ℝ) ≤ (2 * 401 : ℝ) ^ ((4 : ℝ) / 5) :=
    le_rpow_four_fifths (by norm_num) (by norm_num) (by norm_num)
  have h601 : (291 / 1 : ℝ) ≤ (2 * 601 : ℝ) ^ ((4 : ℝ) / 5) :=
    le_rpow_four_fifths (by norm_num) (by norm_num) (by norm_num)
  have h1001 : (437 / 1 : ℝ) ≤ (2 * 1001 : ℝ) ^ ((4 : ℝ) / 5) :=
    le_rpow_four_fifths (by norm_num) (by norm_num) (by norm_num)
  have h2100 : (791 / 1 : ℝ) ≤ (2 * 2100 : ℝ) ^ ((4 : ℝ) / 5) :=
    le_rpow_four_fifths (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold M_ana
    have hd : 5 / (8 * (2 * 257 : ℝ) ^ ((4 : ℝ) / 5)) ≤ 5 / (8 * 147) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hlognn : 0 ≤ Real.log 257 := Real.log_nonneg (by norm_num)
    nlinarith
  · unfold M_ana
    have hd : 5 / (8 * (2 * 401 : ℝ) ^ ((4 : ℝ) / 5)) ≤ 5 / (8 * 210) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hlognn : 0 ≤ Real.log 401 := Real.log_nonneg (by norm_num)
    nlinarith
  · unfold M_ana
    have hd : 5 / (8 * (2 * 601 : ℝ) ^ ((4 : ℝ) / 5)) ≤ 5 / (8 * 291) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hlognn : 0 ≤ Real.log 601 := Real.log_nonneg (by norm_num)
    nlinarith
  · unfold M_ana
    have hd : 5 / (8 * (2 * 1001 : ℝ) ^ ((4 : ℝ) / 5)) ≤ 5 / (8 * 437) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hlognn : 0 ≤ Real.log 1001 := Real.log_nonneg (by norm_num)
    nlinarith
  · unfold M_ana
    have hd : 5 / (8 * (2 * 2100 : ℝ) ^ ((4 : ℝ) / 5)) ≤ 5 / (8 * 791) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hlognn : 0 ≤ Real.log 2100 := Real.log_nonneg (by norm_num)
    nlinarith

end AnalyticEnvelope

/-! ### Section 5: Ingredient C — Dickson Subgroup Orders, `maxSub`, and `hFunc` -/

section IngredientC_Dickson

/-- **Dickson's Subgroup Order Hypothesis (`HasDicksonOrders T r`):**
A finite group `T` satisfies Dickson's proper subgroup order classification at prime `r` if
`|T| = r(r^2 - 1)/2` and every proper subgroup `H < T` has order dividing one of
`r(r - 1)/2`, `r - 1`, `r + 1`, `12`, `24`, or `60`. (Dickson 1901 proves this for `PSL₂(r)`.) -/
def HasDicksonOrders (T : Type*) [Group T] [Fintype T] (r : ℕ) : Prop :=
  Fintype.card T = r * (r ^ 2 - 1) / 2 ∧
  ∀ H : Subgroup T, H ≠ ⊤ →
    Nat.card H ∣ r * (r - 1) / 2 ∨ Nat.card H ∣ (r - 1) ∨ Nat.card H ∣ (r + 1) ∨
    Nat.card H ∣ 12 ∨ Nat.card H ∣ 24 ∨ Nat.card H ∣ 60

/-- **`O(|ords|^2)` Fast 2-Coset Pair Criterion for `sunDefect G ≤ δ`:**
If `ords` contains all proper subgroup orders of `G`, `1 ≤ δ`, and for every pair `a < b` in `ords`
with `a ∤ b` we have `∑_{d ∈ ords, d ≤ a ∨ d ∣ b} φ(d) ≤ δ * (a + b - gcd(a, b))`, then
`sunDefect G ≤ δ`. (Closes all 7 small primes `r ∈ {7, 11, 13, 17, 19, 23, 29}` without
enumerating exponential antichains!) -/
theorem sunDefect_le_twoCosetFast {G : Type*} [Group G] [Fintype G]
    (ords : Finset ℕ)
    (hords : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ∈ ords)
    (hclosed : ∀ a ∈ ords, ∀ d, d ∣ a → d ∈ ords)
    (hpos : ∀ a ∈ ords, 0 < a)
    {δ : ℚ} (hδ1 : 1 ≤ δ)
    (hpair : ∀ a ∈ ords, ∀ b ∈ ords, a < b → ¬ a ∣ b →
      ((∑ d ∈ ords.filter (fun d => d ≤ a ∨ d ∣ b), Nat.totient d : ℕ) : ℚ) ≤
        δ * ((a + b - Nat.gcd a b : ℕ) : ℚ)) :
    sunDefect G ≤ δ := by
  classical
  apply sunDefect_le_of_antichains ords hords hδ1
  intro A hApow hA3 hanti
  have hAsub : A ⊆ ords := Finset.mem_powerset.mp hApow
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  let b := A.max' hAne
  have hbA : b ∈ A := Finset.max'_mem A hAne
  let A' := A.erase b
  have hA'ne : A'.Nonempty := by
    have : 2 ≤ A'.card := by rw [Finset.card_erase_of_mem hbA]; omega
    exact Finset.card_pos.mp (by omega)
  let a := A'.max' hA'ne
  have haA' : a ∈ A' := Finset.max'_mem A' hA'ne
  have haA : a ∈ A := Finset.mem_of_mem_erase haA'
  have hab_ne : a ≠ b := Finset.ne_of_mem_erase haA'
  have hab_le : a ≤ b := Finset.le_max' A a haA
  have hab_lt : a < b := lt_of_le_of_ne hab_le hab_ne
  have hab_ndvd : ¬ a ∣ b := fun hd => hab_ne (hanti a haA b hbA hd).symm
  -- Every divisor `d ∈ A.biUnion Nat.divisors` satisfies `d ∈ ords` and `(d ≤ a ∨ d ∣ b)`!
  have hsub : A.biUnion Nat.divisors ⊆ ords.filter (fun d => d ≤ a ∨ d ∣ b) := by
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨c, hcA, hdc⟩
    have hc_ords : c ∈ ords := hAsub hcA
    have hd_dvd : d ∣ c := (Nat.mem_divisors.mp hdc).1
    have hd_ords : d ∈ ords := hclosed c hc_ords d hd_dvd
    refine Finset.mem_filter.mpr ⟨hd_ords, ?_⟩
    by_cases hcb : c = b
    · right; rwa [← hcb]
    · left
      have hcA' : c ∈ A' := Finset.mem_erase.mpr ⟨hcb, hcA⟩
      have hca : c ≤ a := Finset.le_max' A' c hcA'
      have hdc_le : d ≤ c := Nat.le_of_dvd (hpos c hc_ords) hd_dvd
      exact le_trans hdc_le hca
  have hLHS : sunOrderSum A ≤ ∑ d ∈ ords.filter (fun d => d ≤ a ∨ d ∣ b), Nat.totient d :=
    Finset.sum_le_sum_of_subset hsub
  have hlb : a + b - Nat.gcd a b ≤ antichainLB3 A := by
    unfold antichainLB3
    have h1 : a + b - Nat.gcd a b ≤ A.sup (fun c => a + c - Nat.gcd a c) :=
      Finset.le_sup (f := fun c => a + c - Nat.gcd a c) hbA
    have h2 : A.sup (fun c => a + c - Nat.gcd a c) ≤
        A.sup (fun x => A.sup (fun c => x + c - Nat.gcd x c)) :=
      Finset.le_sup (f := fun x => A.sup (fun c => x + c - Nat.gcd x c)) haA
    exact le_trans (le_trans h1 h2) (le_max_left _ _)
  calc (sunOrderSum A : ℚ)
      ≤ ((∑ d ∈ ords.filter (fun d => d ≤ a ∨ d ∣ b), Nat.totient d : ℕ) : ℚ) :=
        Nat.cast_le.mpr hLHS
    _ ≤ δ * ((a + b - Nat.gcd a b : ℕ) : ℚ) := hpair a (hAsub haA) b (hAsub hbA) hab_lt hab_ndvd
    _ ≤ δ * (antichainLB3 A : ℚ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlb) (le_trans zero_le_one hδ1)

/-- Maximum single-integer 1-coset ratio `maxSub M = max_{X ∣ M} (∑_{d ∣ M, d ≤ X} φ(d)) / X`. -/
def maxSub (M : ℕ) : ℚ :=
  if h : M.divisors.Nonempty then
    (M.divisors.image (fun X => ((∑ d ∈ M.divisors.filter (· ≤ X), Nat.totient d : ℕ) : ℚ) / (X : ℚ))).max'
      (h.image _)
  else 1

lemma one_le_maxSub {M : ℕ} (hM : 0 < M) : (1 : ℚ) ≤ maxSub M := by
  have h1mem : 1 ∈ M.divisors := Nat.mem_divisors.mpr ⟨one_dvd M, hM.ne'⟩
  have hne : M.divisors.Nonempty := ⟨1, h1mem⟩
  unfold maxSub
  rw [dif_pos hne]
  have hge := Finset.le_max'
    (M.divisors.image (fun X => ((∑ d ∈ M.divisors.filter (· ≤ X), Nat.totient d : ℕ) : ℚ) / (X : ℚ)))
    (((∑ d ∈ M.divisors.filter (· ≤ 1), Nat.totient d : ℕ) : ℚ) / (1 : ℚ))
    (Finset.mem_image_of_mem _ h1mem)
  have h1f : M.divisors.filter (· ≤ 1) = {1} := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hle⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hM
      omega
    · rintro rfl; exact ⟨⟨one_dvd M, hM.ne'⟩, le_refl 1⟩
  have hval : ((∑ d ∈ M.divisors.filter (· ≤ 1), Nat.totient d : ℕ) : ℚ) / (1 : ℚ) = 1 := by
    rw [h1f]; simp
  calc (1 : ℚ) = ((∑ d ∈ M.divisors.filter (· ≤ 1), Nat.totient d : ℕ) : ℚ) / (1 : ℚ) := hval.symm
    _ ≤ _ := hge

/-- For EVERY `M > 0` and EVERY `X > 0` (not necessarily dividing `M`!),
`(∑_{d ∣ M, d ≤ X} φ(d) : ℚ) ≤ maxSub M * X`. -/
lemma sum_totient_le_maxSub {M X : ℕ} (hM : 0 < M) (hX : 0 < X) :
    ((∑ d ∈ M.divisors.filter (· ≤ X), Nat.totient d : ℕ) : ℚ) ≤ maxSub M * (X : ℚ) := by
  have h1mem : 1 ∈ M.divisors.filter (· ≤ X) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd M, hM.ne'⟩, hX⟩
  have hfne : (M.divisors.filter (· ≤ X)).Nonempty := ⟨1, h1mem⟩
  let X₀ := (M.divisors.filter (· ≤ X)).max' hfne
  have hX₀mem : X₀ ∈ M.divisors.filter (· ≤ X) := Finset.max'_mem _ hfne
  have hX₀div : X₀ ∈ M.divisors := (Finset.mem_filter.mp hX₀mem).1
  have hX₀le : X₀ ≤ X := (Finset.mem_filter.mp hX₀mem).2
  have hX₀pos : 0 < X₀ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hX₀div).1 hM
  have heq_filter : M.divisors.filter (· ≤ X) = M.divisors.filter (· ≤ X₀) := by
    ext d; simp only [Finset.mem_filter]
    constructor
    · intro hd; exact ⟨hd.1, Finset.le_max' (M.divisors.filter (· ≤ X)) d (Finset.mem_filter.mpr hd)⟩
    · rintro ⟨hd, hle⟩; exact ⟨hd, le_trans hle hX₀le⟩
  rw [heq_filter]
  have hne : M.divisors.Nonempty := ⟨X₀, hX₀div⟩
  have hle_max : ((∑ d ∈ M.divisors.filter (· ≤ X₀), Nat.totient d : ℕ) : ℚ) / (X₀ : ℚ) ≤ maxSub M := by
    unfold maxSub
    rw [dif_pos hne]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem
      (fun X => ((∑ d ∈ M.divisors.filter (· ≤ X), Nat.totient d : ℕ) : ℚ) / (X : ℚ)) hX₀div)
  have hX₀Q : (0 : ℚ) < (X₀ : ℚ) := by exact_mod_cast hX₀pos
  have h1 : ((∑ d ∈ M.divisors.filter (· ≤ X₀), Nat.totient d : ℕ) : ℚ) ≤ maxSub M * (X₀ : ℚ) :=
    (div_le_iff₀ hX₀Q).mp hle_max
  have hmax_nn : (0 : ℚ) ≤ maxSub M := le_trans zero_le_one (one_le_maxSub hM)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hX₀le) hmax_nn)

/-- **Key 1-Line Identity:** For every prime power `q^e`, `maxSub (q ^ e) = 1`! -/
lemma maxSub_prime_pow {q : ℕ} (hq : q.Prime) (e : ℕ) : maxSub (q ^ e) = 1 := by
  have hpos : 0 < q ^ e := pow_pos hq.pos e
  apply le_antisymm _ (one_le_maxSub hpos)
  unfold maxSub
  have hne : (q ^ e).divisors.Nonempty := ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hpos.ne'⟩⟩
  rw [dif_pos hne]
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨X, hXdiv, rfl⟩
  have hXdvd : X ∣ q ^ e := (Nat.mem_divisors.mp hXdiv).1
  have hXpos : 0 < X := Nat.pos_of_dvd_of_pos hXdvd hpos
  rcases (Nat.dvd_prime_pow hq).mp hXdvd with ⟨k, hke, rfl⟩
  -- Every divisor `d ∣ q^e` with `d ≤ q^k` actually divides `q^k`!
  have hsub : (q ^ e).divisors.filter (· ≤ q ^ k) ⊆ (q ^ k).divisors := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hddiv, hdle⟩
    rcases (Nat.dvd_prime_pow hq).mp (Nat.mem_divisors.mp hddiv).1 with ⟨j, _, rfl⟩
    have hjk : j ≤ k := by
      by_contra hlt
      push_neg at hlt
      have : q ^ k < q ^ j := Nat.pow_lt_pow_right hq.one_lt hlt
      omega
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow q hjk, (pow_pos hq.pos k).ne'⟩
  have hsum : ∑ d ∈ (q ^ e).divisors.filter (· ≤ q ^ k), Nat.totient d ≤ q ^ k := by
    calc ∑ d ∈ (q ^ e).divisors.filter (· ≤ q ^ k), Nat.totient d
        ≤ ∑ d ∈ (q ^ k).divisors, Nat.totient d := Finset.sum_le_sum_of_subset hsub
      _ = q ^ k := Nat.sum_totient _
  rw [div_le_one (by exact_mod_cast hXpos)]
  exact_mod_cast hsum

/-- Multiplicative totient-divisor sum `hFunc M := ∑_{d ∣ M} φ(d) / d`. -/
def hFunc (M : ℕ) : ℚ :=
  ∑ d ∈ M.divisors, ((Nat.totient d : ℚ) / (d : ℚ))

/-- Bijection between `(a.divisors ×ˢ b.divisors)` and `(a * b).divisors` for coprime `a, b > 0`. -/
lemma sum_divisors_mul_of_coprime {α : Type*} [AddCommMonoid α] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) (f : ℕ → α) :
    ∑ d ∈ (a * b).divisors, f d =
      ∑ p ∈ a.divisors ×ˢ b.divisors, f (p.1 * p.2) := by
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.mem_divisors.mp h1).1 (Nat.mem_divisors.mp h2).1, (mul_pos ha hb).ne'⟩
  · intro p hp q hq heq
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    have hdp1 := (Nat.mem_divisors.mp hp1).1
    have hdp2 := (Nat.mem_divisors.mp hp2).1
    have hdq1 := (Nat.mem_divisors.mp hq1).1
    have hdq2 := (Nat.mem_divisors.mp hq2).1
    have hc1 : Nat.Coprime p.1 q.2 := hcop.coprime_dvd_left hdp1 |>.coprime_dvd_right hdq2
    have hc2 : Nat.Coprime q.1 p.2 := hcop.coprime_dvd_left hdq1 |>.coprime_dvd_right hdp2
    have hp1_dvd_q1 : p.1 ∣ q.1 := hc1.dvd_of_dvd_mul_right ⟨p.2, heq.symm⟩
    have hq1_dvd_p1 : q.1 ∣ p.1 := hc2.dvd_of_dvd_mul_right ⟨q.2, heq⟩
    have h1eq : p.1 = q.1 := Nat.dvd_antisymm hp1_dvd_q1 hq1_dvd_p1
    have hp1_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hdp1 ha
    have h2eq : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (h1eq ▸ heq)
    exact Prod.ext h1eq h2eq
  · intro d hd
    have hddvd : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha.ne'⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩
    · have hmul : Nat.gcd d a * Nat.gcd d b = Nat.gcd d (a * b) :=
        (hcop.gcd_mul d).symm
      rw [hmul, Nat.gcd_eq_left hddvd]
  · intro _ _; rfl

lemma hFunc_mul_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    hFunc (a * b) = hFunc a * hFunc b := by
  unfold hFunc
  rw [sum_divisors_mul_of_coprime ha hb hcop, Finset.sum_product, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro d₁ hd₁
  apply Finset.sum_congr rfl
  intro d₂ hd₂
  have hcop_d : Nat.Coprime d₁ d₂ :=
    hcop.coprime_dvd_left (Nat.mem_divisors.mp hd₁).1 |>.coprime_dvd_right (Nat.mem_divisors.mp hd₂).1
  rw [Nat.totient_mul hcop_d]
  push_cast
  ring

lemma hFunc_prime_pow {q : ℕ} (hq : q.Prime) (e : ℕ) :
    hFunc (q ^ e) = 1 + (e : ℚ) * ((q : ℚ) - 1) / (q : ℚ) := by
  unfold hFunc
  rw [Nat.divisors_prime_pow hq, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.totient_prime_pow hq (Nat.succ_pos k)]
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.pos.ne'
    have hqk0 : (q : ℚ) ^ k ≠ 0 := pow_ne_zero k hq0
    push_cast [Nat.cast_sub hq.one_lt.le]
    rw [pow_succ]
    field_simp [hq0, hqk0]
    ring

lemma hFunc_eq_prod_primeFactors {M : ℕ} (hM : 0 < M) :
    hFunc M = ∏ q ∈ M.primeFactors,
      (1 + (M.factorization q : ℚ) * ((q : ℚ) - 1) / (q : ℚ)) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hM1 : M = 1
    · subst hM1; simp [hFunc]
    · obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd hM1
      set e := M.factorization q
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hqprime hM.ne' hqdvd
      have hqe_dvd : q ^ e ∣ M := Nat.ordProj_dvd M q
      set R := M / q ^ e
      have hR_pos : 0 < R := Nat.div_pos (Nat.le_of_dvd hM hqe_dvd) (pow_pos hqprime.pos e)
      have hM_eq : M = q ^ e * R := (Nat.mul_div_cancel' hqe_dvd).symm
      have hq_ndvd_R : ¬ q ∣ R := by
        intro hqR
        have h1 : q ^ (e + 1) ∣ M := by
          rw [hM_eq, pow_succ]
          rcases hqR with ⟨t, ht⟩
          exact ⟨t, by rw [ht]; ring⟩
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization hqprime hM.ne').mp h1
        omega
      have hcop : Nat.Coprime (q ^ e) R := (hqprime.coprime_iff_not_dvd.mpr hq_ndvd_R).pow_left e
      have hR_lt : R < M := by
        have h1 : 1 < q ^ e := one_lt_pow₀ hqprime.one_lt he_pos.ne'
        calc R = 1 * R := (one_mul R).symm
          _ < q ^ e * R := Nat.mul_lt_mul_of_pos_right h1 hR_pos
          _ = M := hM_eq.symm
      have hpf : M.primeFactors = insert q R.primeFactors := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_insert]
        constructor
        · rintro ⟨hpp, hpdvd, _⟩
          by_cases hpq : p = q
          · exact Or.inl hpq
          · right
            refine ⟨hpp, ?_, hR_pos.ne'⟩
            rw [hM_eq] at hpdvd
            have hcop_p : Nat.Coprime p (q ^ e) :=
              ((Nat.coprime_primes hpp hqprime).mpr hpq).pow_right e
            exact hcop_p.dvd_of_dvd_mul_left hpdvd
        · rintro (rfl | ⟨hpp, hpdvd, _⟩)
          · exact ⟨hqprime, hqdvd, hM.ne'⟩
          · exact ⟨hpp, dvd_trans hpdvd (by rw [hM_eq]; exact dvd_mul_left R _), hM.ne'⟩
      have hq_not_R : q ∉ R.primeFactors := by
        intro hmem; exact hq_ndvd_R (Nat.mem_primeFactors.mp hmem).2.1
      have hfac_eq : ∀ p ∈ R.primeFactors, M.factorization p = R.factorization p := by
        intro p hp
        have hpp := (Nat.mem_primeFactors.mp hp).1
        have hpne : p ≠ q := fun h => hq_not_R (h ▸ hp)
        rw [hM_eq, Nat.factorization_mul (pow_pos hqprime.pos e).ne' hR_pos.ne']
        simp [hqprime.factorization_pow, hpne]
      rw [hM_eq, hFunc_mul_coprime (pow_pos hqprime.pos e) hR_pos hcop,
          hFunc_prime_pow hqprime e, ih R hR_lt hR_pos, ← hM_eq,
          hpf, Finset.prod_insert hq_not_R]
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      rw [hfac_eq p hp]

/-- **3-Line Submultiplicativity of `maxSub` against `hFunc`:**
For coprime `a, b > 0`, `maxSub (a * b) ≤ maxSub a * hFunc b`! -/
lemma maxSub_mul_coprime_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    maxSub (a * b) ≤ maxSub a * hFunc b := by
  have hab : 0 < a * b := mul_pos ha hb
  have hne : (a * b).divisors.Nonempty := ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hab.ne'⟩⟩
  conv_lhs => unfold maxSub
  rw [dif_pos hne]
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨X, hXdiv, rfl⟩
  have hXpos : 0 < X := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hXdiv).1 hab
  have hXQ : (0 : ℚ) < (X : ℚ) := by exact_mod_cast hXpos
  rw [div_le_iff₀ hXQ]
  -- Rewrite `∑_{d ∣ a*b, d ≤ X} φ(d)` via coprime divisor bijection!
  have hsum_eq : (∑ d ∈ (a * b).divisors.filter (· ≤ X), Nat.totient d : ℕ) =
      ∑ d₂ ∈ b.divisors, ∑ d₁ ∈ a.divisors.filter (fun d₁ => d₁ * d₂ ≤ X),
        Nat.totient d₁ * Nat.totient d₂ := by
    have h1 : ∑ d ∈ (a * b).divisors.filter (· ≤ X), Nat.totient d =
        ∑ d ∈ (a * b).divisors, if d ≤ X then Nat.totient d else 0 := by
      rw [Finset.sum_filter]
    rw [h1, sum_divisors_mul_of_coprime ha hb hcop, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro d₂ hd₂
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d₁ hd₁
    have hcop_d : Nat.Coprime d₁ d₂ :=
      hcop.coprime_dvd_left (Nat.mem_divisors.mp hd₁).1 |>.coprime_dvd_right (Nat.mem_divisors.mp hd₂).1
    split_ifs <;> simp [Nat.totient_mul hcop_d]
  rw [hsum_eq]
  push_cast
  have hterm : ∀ d₂ ∈ b.divisors,
      (∑ d₁ ∈ a.divisors.filter (fun d₁ => d₁ * d₂ ≤ X),
        (Nat.totient d₁ : ℚ) * (Nat.totient d₂ : ℚ)) ≤
      ((Nat.totient d₂ : ℚ) / (d₂ : ℚ)) * (maxSub a * (X : ℚ)) := by
    intro d₂ hd₂
    have hd₂pos : 0 < d₂ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd₂).1 hb
    have hd₂Q : (0 : ℚ) < (d₂ : ℚ) := by exact_mod_cast hd₂pos
    rw [← Finset.sum_mul]
    by_cases hle : d₂ ≤ X
    · have hqpos : 0 < X / d₂ := Nat.div_pos hle hd₂pos
      have hf_eq : a.divisors.filter (fun d₁ => d₁ * d₂ ≤ X) = a.divisors.filter (· ≤ X / d₂) := by
        ext d₁; simp only [Finset.mem_filter]
        exact and_congr_right (fun _ => (Nat.le_div_iff_mul_le hd₂pos).symm)
      rw [hf_eq]
      have hsub := sum_totient_le_maxSub ha hqpos
      have hdiv_le : ((X / d₂ : ℕ) : ℚ) ≤ (X : ℚ) / (d₂ : ℚ) := by
        rw [le_div_iff₀ hd₂Q]
        exact_mod_cast Nat.div_mul_le_self X d₂
      have hmax_nn : (0 : ℚ) ≤ maxSub a := le_trans zero_le_one (one_le_maxSub ha)
      have hbound : (∑ d₁ ∈ a.divisors.filter (· ≤ X / d₂), (Nat.totient d₁ : ℚ)) ≤
          maxSub a * ((X : ℚ) / (d₂ : ℚ)) := by
        have hcast : (∑ d₁ ∈ a.divisors.filter (· ≤ X / d₂), (Nat.totient d₁ : ℚ)) =
            ((∑ d₁ ∈ a.divisors.filter (· ≤ X / d₂), Nat.totient d₁ : ℕ) : ℚ) := by push_cast; rfl
        rw [hcast]
        exact le_trans hsub (mul_le_mul_of_nonneg_left hdiv_le hmax_nn)
      have hmul := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg (Nat.totient d₂))
      calc (∑ d₁ ∈ a.divisors.filter (· ≤ X / d₂), (Nat.totient d₁ : ℚ)) * (Nat.totient d₂ : ℚ)
          ≤ maxSub a * ((X : ℚ) / (d₂ : ℚ)) * (Nat.totient d₂ : ℚ) := hmul
        _ = (Nat.totient d₂ : ℚ) / (d₂ : ℚ) * (maxSub a * (X : ℚ)) := by ring
    · have hemp : a.divisors.filter (fun d₁ => d₁ * d₂ ≤ X) = ∅ := by
        ext d₁; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hd₁, hmul⟩
        have hd₁pos : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd₁).1 ha
        have : d₂ ≤ d₁ * d₂ := Nat.le_mul_of_pos_left d₂ hd₁pos
        omega
      rw [hemp, Finset.sum_empty, zero_mul]
      have hmax_nn : (0 : ℚ) ≤ maxSub a := le_trans zero_le_one (one_le_maxSub ha)
      positivity
  calc ∑ d₂ ∈ b.divisors, ∑ d₁ ∈ a.divisors.filter (fun d₁ => d₁ * d₂ ≤ X),
        (Nat.totient d₁ : ℚ) * (Nat.totient d₂ : ℚ)
      ≤ ∑ d₂ ∈ b.divisors, ((Nat.totient d₂ : ℚ) / (d₂ : ℚ)) * (maxSub a * (X : ℚ)) :=
        Finset.sum_le_sum hterm
    _ = hFunc b * (maxSub a * (X : ℚ)) := by unfold hFunc; rw [← Finset.sum_mul]
    _ = maxSub a * hFunc b * (X : ℚ) := by ring

/-- Odd part of `M`: `oddPart M := M / 2 ^ M.factorization 2`. -/
def oddPart (M : ℕ) : ℕ := M / 2 ^ M.factorization 2

lemma oddPart_pos {M : ℕ} (hM : 0 < M) : 0 < oddPart M :=
  Nat.div_pos (Nat.le_of_dvd hM (Nat.ordProj_dvd M 2)) (pow_pos (by norm_num) _)

lemma oddPart_odd {M : ℕ} (hM : 0 < M) : Odd (oddPart M) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  set e := M.factorization 2
  have hMeq : M = 2 ^ e * oddPart M := (Nat.mul_div_cancel' (Nat.ordProj_dvd M 2)).symm
  have hdvd : 2 ^ (e + 1) ∣ M := by
    rw [hMeq, pow_succ]
    rcases h2 with ⟨t, ht⟩
    exact ⟨t, by rw [ht]; ring⟩
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hM.ne').mp hdvd
  omega

lemma oddPart_le_half_of_even {M : ℕ} (hM : 0 < M) (heven : 2 ∣ M) :
    oddPart M ≤ M / 2 := by
  have he1 : 1 ≤ M.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hM.ne' heven
  have h2pow : 2 ≤ 2 ^ M.factorization 2 := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ M.factorization 2 := Nat.pow_le_pow_right (by norm_num) he1
  exact Nat.div_le_div_left h2pow (by norm_num)

/-- **Elimination of `q = 2`:** For EVERY `M > 0`, `maxSub M ≤ hFunc (oddPart M)`! -/
lemma maxSub_le_hFunc_oddPart {M : ℕ} (hM : 0 < M) :
    maxSub M ≤ hFunc (oddPart M) := by
  set e := M.factorization 2
  have hMeq : M = 2 ^ e * oddPart M := (Nat.mul_div_cancel' (Nat.ordProj_dvd M 2)).symm
  have hcop : Nat.Coprime (2 ^ e) (oddPart M) := by
    have hnot2 : ¬ 2 ∣ oddPart M := by
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact oddPart_odd hM
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left e
  conv_lhs => rw [hMeq]
  have h1 := maxSub_mul_coprime_le (pow_pos (by norm_num) e) (oddPart_pos hM) hcop
  rwa [maxSub_prime_pow Nat.prime_two e, one_mul] at h1

/-- Per-prime fourth-power Rankin factor `c_q` for odd primes: `≤ 1` for `q ≥ 17`,
and `33/10, 21/10, 17/10, 121/100, 106/100` for `q ∈ {3, 5, 7, 11, 13}`. -/
def cOdd (q : ℕ) : ℚ :=
  if q = 3 then 33 / 10
  else if q = 5 then 21 / 10
  else if q = 7 then 17 / 10
  else if q = 11 then 121 / 100
  else if q = 13 then 106 / 100
  else 1

lemma one_le_cOdd (q : ℕ) : (1 : ℚ) ≤ cOdd q := by
  unfold cOdd
  split_ifs <;> norm_num

/-- Elementary fourth-power bound at every prime power `q^e` (`q ≥ 3` odd prime):
`(1 + e * (q - 1) / q)^4 ≤ cOdd q * q^e`. -/
lemma hFunc_factor_pow_four_le {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (e : ℕ) :
    (1 + (e : ℚ) * ((q : ℚ) - 1) / (q : ℚ)) ^ (4 : ℕ) ≤ cOdd q * ((q ^ e : ℕ) : ℚ) := by
  -- For `q ≥ 17`: prove `(1 + e)^4 ≤ 17^e ≤ q^e` by checking `e < 8`;
  -- For `e ≥ 8`, `(1 + e)^4 ≤ 3^e ≤ q^e` by induction (since `9^4 = 6561 = 3^8`)!
  have hbig_e : ∀ n : ℕ, 8 ≤ n → ((1 + n : ℕ) : ℚ) ^ (4 : ℕ) ≤ ((3 : ℚ) ^ n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => push_cast; norm_num
    | succ k hk ih =>
      have hkQ : (8 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      have hratio : ((1 + (k + 1) : ℕ) : ℚ) ^ (4 : ℕ) ≤ 3 * ((1 + k : ℕ) : ℚ) ^ (4 : ℕ) := by
        push_cast
        have h1 : (k : ℚ) + 2 ≤ (10 / 9 : ℚ) * ((k : ℚ) + 1) := by linarith
        have h2 : ((k : ℚ) + 2) ^ (4 : ℕ) ≤ ((10 / 9 : ℚ) * ((k : ℚ) + 1)) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by linarith) h1 4
        have h3 : ((10 / 9 : ℚ) * ((k : ℚ) + 1)) ^ (4 : ℕ) =
            (10000 / 6561 : ℚ) * ((k : ℚ) + 1) ^ (4 : ℕ) := by ring
        have h4 : (0 : ℚ) ≤ ((k : ℚ) + 1) ^ (4 : ℕ) := by positivity
        nlinarith
      calc ((1 + (k + 1) : ℕ) : ℚ) ^ (4 : ℕ) ≤ 3 * ((1 + k : ℕ) : ℚ) ^ (4 : ℕ) := hratio
        _ ≤ 3 * (3 : ℚ) ^ k := by linarith
        _ = (3 : ℚ) ^ (k + 1) := by rw [pow_succ]; ring
  have h1_plus_e : (1 + (e : ℚ) * ((q : ℚ) - 1) / (q : ℚ)) ≤ (1 + (e : ℚ)) := by
    have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
    have hfrac : ((q : ℚ) - 1) / (q : ℚ) ≤ 1 := by
      rw [div_le_one hq0]; linarith
    have henn : (0 : ℚ) ≤ (e : ℚ) := Nat.cast_nonneg e
    rw [mul_div_assoc]
    nlinarith
  by_cases he8 : 8 ≤ e
  · have hstep1 : (1 + (e : ℚ) * ((q : ℚ) - 1) / (q : ℚ)) ^ (4 : ℕ) ≤ ((1 + e : ℕ) : ℚ) ^ (4 : ℕ) := by
      apply pow_le_pow_left₀
      · have : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.one_lt.le
        positivity
      · push_cast; exact h1_plus_e
    have hstep2 : ((3 : ℚ) ^ e) ≤ ((q ^ e : ℕ) : ℚ) := by
      push_cast
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq3) e
    have hstep3 : ((q ^ e : ℕ) : ℚ) ≤ cOdd q * ((q ^ e : ℕ) : ℚ) :=
      le_mul_of_one_le_left (by positivity) (one_le_cOdd q)
    exact le_trans hstep1 (le_trans (hbig_e e he8) (le_trans hstep2 hstep3))
  · push_neg at he8
    by_cases hq17 : 17 ≤ q
    · -- For `q ≥ 17` and `e < 8`: check `(1 + e)^4 ≤ 17^e ≤ q^e`!
      have h17 : ((1 + e : ℕ) : ℚ) ^ (4 : ℕ) ≤ (17 : ℚ) ^ e := by
        interval_cases e <;> norm_num
      have hstep1 : (1 + (e : ℚ) * ((q : ℚ) - 1) / (q : ℚ)) ^ (4 : ℕ) ≤ ((1 + e : ℕ) : ℚ) ^ (4 : ℕ) := by
        apply pow_le_pow_left₀
        · have : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.one_lt.le
          positivity
        · push_cast; exact h1_plus_e
      have hstep2 : (17 : ℚ) ^ e ≤ ((q ^ e : ℕ) : ℚ) := by
        push_cast
        exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq17) e
      have hstep3 : ((q ^ e : ℕ) : ℚ) ≤ cOdd q * ((q ^ e : ℕ) : ℚ) :=
        le_mul_of_one_le_left (by positivity) (one_le_cOdd q)
      exact le_trans hstep1 (le_trans h17 (le_trans hstep2 hstep3))
    · -- `q ∈ {3, 5, 7, 11, 13}` and `e ∈ {0, 1, ..., 7}`!
      have hqsmall : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
        interval_cases q <;> (try norm_num at hq) <;> (try omega)
      rcases hqsmall with rfl | rfl | rfl | rfl | rfl <;>
        (interval_cases e <;> norm_num [cOdd])

/-- For any odd `M > 0`, `(hFunc M)^4 ≤ (∏ q ∈ M.primeFactors, cOdd q) * M`. -/
lemma hFunc_odd_pow_four_le {M : ℕ} (hM : 0 < M) (hodd : Odd M) :
    (hFunc M) ^ (4 : ℕ) ≤ (∏ q ∈ M.primeFactors, cOdd q) * (M : ℚ) := by
  rw [hFunc_eq_prod_primeFactors hM, ← Finset.prod_pow]
  have hMprod : (M : ℚ) = ∏ q ∈ M.primeFactors, ((q ^ M.factorization q : ℕ) : ℚ) := by
    have hnat : M = ∏ q ∈ M.primeFactors, q ^ M.factorization q :=
      (Nat.prod_factorization_pow_eq_self hM.ne').symm
    conv_lhs => rw [hnat]
    push_cast; rfl
  rw [hMprod, ← Finset.prod_mul_distrib]
  apply finset_prod_le_prod_nonneg
  · intro q hq
    have hqp := (Nat.mem_primeFactors.mp hq).1
    have : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqp.one_lt.le
    positivity
  · intro q hq
    have hqp := (Nat.mem_primeFactors.mp hq).1
    have hqdvd := (Nat.mem_primeFactors.mp hq).2.1
    have hqne2 : q ≠ 2 := by
      intro h2
      subst h2
      have := even_iff_two_dvd.mpr hqdvd
      exact (Nat.not_even_iff_odd.mpr hodd) this
    have hq3 : 3 ≤ q := by have := hqp.two_le; omega
    exact hFunc_factor_pow_four_le hqp hq3 (M.factorization q)

/-- **5-Line Pair Bound for `r - 1` and `r + 1` (`r ≥ 3` prime):**
`hFunc (oddPart (r - 1)) + hFunc (oddPart (r + 1)) ≤ 3 * ((r + 1) / 2) ^ (1 / 4)`.
Uses ONLY `gcd(r - 1, r + 1) = 2`, `∏_{q ∈ {3,5,7,11,13}} cOdd q = 15.11 < 16 = 2^4`,
and `(a - 1)(b - 1) ≥ 0 ⇒ a + b ≤ 1 + ab ≤ 3`! -/
theorem hFunc_oddPart_pair_le {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) :
    (hFunc (oddPart (r - 1)) : ℝ) + (hFunc (oddPart (r + 1)) : ℝ) ≤
      3 * ((((r + 1 : ℕ) : ℝ) / 2) ^ ((1 : ℝ) / 4)) := by
  have hrm1_pos : 0 < r - 1 := by omega
  have hrp1_pos : 0 < r + 1 := by omega
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  have h2m1 : 2 ∣ r - 1 := by rcases hrodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have h2p1 : 2 ∣ r + 1 := by rcases hrodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  set M₁ := oddPart (r - 1)
  set M₂ := oddPart (r + 1)
  have hM₁_pos : 0 < M₁ := oddPart_pos hrm1_pos
  have hM₂_pos : 0 < M₂ := oddPart_pos hrp1_pos
  have hM₁_odd : Odd M₁ := oddPart_odd hrm1_pos
  have hM₂_odd : Odd M₂ := oddPart_odd hrp1_pos
  -- Disjointness of `M₁.primeFactors` and `M₂.primeFactors` (since any common prime divides `(r+1)-(r-1) = 2`!)
  have hdisj : Disjoint M₁.primeFactors M₂.primeFactors := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hqp := (Nat.mem_primeFactors.mp hq1).1
    have hq_m1 : q ∣ r - 1 := dvd_trans (Nat.mem_primeFactors.mp hq1).2.1 (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ 2))
    have hq_p1 : q ∣ r + 1 := dvd_trans (Nat.mem_primeFactors.mp hq2).2.1 (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ 2))
    have hq_2 : q ∣ 2 := by
      have hsub := Nat.dvd_sub hq_p1 hq_m1
      have : r + 1 - (r - 1) = 2 := by omega
      rwa [this] at hsub
    have hq2' : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hq_2
    subst hq2'
    have := even_iff_two_dvd.mpr (Nat.mem_primeFactors.mp hq1).2.1
    exact (Nat.not_even_iff_odd.mpr hM₁_odd) this
  have h_one_le_prod : ∀ s : Finset ℕ, (1 : ℚ) ≤ ∏ q ∈ s, cOdd q := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x t hxt ih =>
      rw [Finset.prod_insert hxt]
      exact one_le_mul_of_one_le_of_one_le (one_le_cOdd x) ih
  have h_prod_sub : ∀ s t : Finset ℕ, s ⊆ t → ∏ q ∈ s, cOdd q ≤ ∏ q ∈ t, cOdd q := fun s t hst => by
    rw [← Finset.prod_sdiff hst]
    exact le_mul_of_one_le_left (le_trans zero_le_one (h_one_le_prod s)) (h_one_le_prod (t \ s))
  set A : ℝ := ((∏ q ∈ M₁.primeFactors, cOdd q : ℚ) : ℝ)
  set B : ℝ := ((∏ q ∈ M₂.primeFactors, cOdd q : ℚ) : ℝ)
  have hA1 : 1 ≤ A := by
    dsimp [A]; exact_mod_cast h_one_le_prod M₁.primeFactors
  have hB1 : 1 ≤ B := by
    dsimp [B]; exact_mod_cast h_one_le_prod M₂.primeFactors
  -- `A * B ≤ ∏_{q ∈ {3, 5, 7, 11, 13}} cOdd q ≤ 16`!
  have hAB16 : A * B ≤ 16 := by
    let S5 : Finset ℕ := {3, 5, 7, 11, 13}
    have hprod_eq : (∏ q ∈ M₁.primeFactors, cOdd q) * (∏ q ∈ M₂.primeFactors, cOdd q) =
        ∏ q ∈ M₁.primeFactors ∪ M₂.primeFactors, cOdd q :=
      (Finset.prod_union hdisj).symm
    have hle_S5 : ∏ q ∈ M₁.primeFactors ∪ M₂.primeFactors, cOdd q ≤ ∏ q ∈ S5, cOdd q := by
      have h1 : ∏ q ∈ M₁.primeFactors ∪ M₂.primeFactors, cOdd q =
          ∏ q ∈ (M₁.primeFactors ∪ M₂.primeFactors) ∩ S5, cOdd q := by
        symm
        apply Finset.prod_subset (Finset.inter_subset_left)
        intro q _ hnot
        have hqnotS5 : q ∉ S5 := fun hs => hnot (Finset.mem_inter.mpr ⟨by assumption, hs⟩)
        simp only [S5, Finset.mem_insert, Finset.mem_singleton, not_or] at hqnotS5
        rcases hqnotS5 with ⟨h3, h5, h7, h11, h13⟩
        simp [cOdd, h3, h5, h7, h11, h13]
      rw [h1]
      exact h_prod_sub _ _ Finset.inter_subset_right
    have hS5_le : (∏ q ∈ S5, cOdd q) ≤ 16 := by
      simp [S5, cOdd]; norm_num
    have hQ : (∏ q ∈ M₁.primeFactors, cOdd q) * (∏ q ∈ M₂.primeFactors, cOdd q) ≤ 16 :=
      hprod_eq ▸ le_trans hle_S5 hS5_le
    dsimp [A, B]
    exact_mod_cast hQ
  set a : ℝ := A ^ ((1 : ℝ) / 4)
  set b : ℝ := B ^ ((1 : ℝ) / 4)
  have ha1 : 1 ≤ a := Real.one_le_rpow hA1 (by norm_num)
  have hb1 : 1 ≤ b := Real.one_le_rpow hB1 (by norm_num)
  have hab2 : a * b ≤ 2 := by
    dsimp [a, b]
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact rpow_quarter_le (by positivity) (by norm_num) (by norm_num; linarith)
  -- The 1-line miracle: `(a - 1)(b - 1) ≥ 0 ⇒ a + b ≤ 1 + a * b ≤ 3`!
  have hab3 : a + b ≤ 3 := by nlinarith
  -- Now bound `hFunc M₁ ≤ a * ((r + 1) / 2)^(1/4)` and `hFunc M₂ ≤ b * ((r + 1) / 2)^(1/4)`!
  have hM₁_le : (M₁ : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / 2 := by
    have h1 := oddPart_le_half_of_even hrm1_pos h2m1
    have h2 : (r - 1) / 2 ≤ (r + 1) / 2 := Nat.div_le_div_right (by omega)
    have h3 : (M₁ : ℝ) ≤ (((r + 1) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr (le_trans h1 h2)
    have h4 : (((r + 1) / 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (r + 1) 2
    exact le_trans h3 h4
  have hM₂_le : (M₂ : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / 2 := by
    have h1 := oddPart_le_half_of_even hrp1_pos h2p1
    have h3 : (M₂ : ℝ) ≤ (((r + 1) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    have h4 : (((r + 1) / 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (r + 1) 2
    exact le_trans h3 h4
  have hbound : ∀ (M : ℕ) (hM : 0 < M) (hodd : Odd M) (C : ℝ),
      C = ((∏ q ∈ M.primeFactors, cOdd q : ℚ) : ℝ) → (0 : ℝ) ≤ C →
      (M : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / 2 →
      (hFunc M : ℝ) ≤ C ^ ((1 : ℝ) / 4) * ((((r + 1 : ℕ) : ℝ) / 2) ^ ((1 : ℝ) / 4)) := by
    intro M hM hodd C hC hCnn hMle
    have h4 : (hFunc M : ℝ) ^ (4 : ℕ) ≤ C * (M : ℝ) := by
      rw [hC]
      exact_mod_cast hFunc_odd_pow_four_le hM hodd
    have h4' : (hFunc M : ℝ) ^ (4 : ℕ) ≤ C * (((r + 1 : ℕ) : ℝ) / 2) :=
      le_trans h4 (mul_le_mul_of_nonneg_left hMle hCnn)
    have hhnn : (0 : ℝ) ≤ (hFunc M : ℝ) := by
      unfold hFunc; push_cast; exact Finset.sum_nonneg (fun _ _ => by positivity)
    have h1 := Real.rpow_le_rpow (by positivity) h4' (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast (hFunc M : ℝ) 4, ← Real.rpow_mul hhnn, Nat.cast_ofNat,
        show (4 : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one,
        Real.mul_rpow hCnn (by positivity)] at h1
    exact h1
  have hb1 := hbound M₁ hM₁_pos hM₁_odd A rfl (by linarith) hM₁_le
  have hb2 := hbound M₂ hM₂_pos hM₂_odd B rfl (by linarith) hM₂_le
  have hpos_r : (0 : ℝ) ≤ (((r + 1 : ℕ) : ℝ) / 2) ^ ((1 : ℝ) / 4) := by positivity
  calc (hFunc M₁ : ℝ) + (hFunc M₂ : ℝ)
      ≤ a * (((r + 1 : ℕ) : ℝ) / 2) ^ ((1 : ℝ) / 4) +
        b * (((r + 1 : ℕ) : ℝ) / 2) ^ ((1 : ℝ) / 4) := add_le_add hb1 hb2
    _ = (a + b) * (((r + 1 : ℕ) : ℝ) / 2) ^ ((1 : ℝ) / 4) := by ring
    _ ≤ 3 * (((r + 1 : ℕ) : ℝ) / 2) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hab3 hpos_r

/-- Exceptional divisor set `{d : d ∣ 24 ∨ d ∣ 60}` and its exact `max (∑_{d ≤ X} φ(d)) / X = 32 / 15`. -/
def excDivs : Finset ℕ := (Nat.divisors 24) ∪ (Nat.divisors 60)

lemma sum_totient_excDivs_le_72 : ∑ d ∈ excDivs, Nat.totient d = 72 := by decide

lemma sum_totient_excDivs_le_ratio (X : ℕ) (hX : 0 < X) :
    ((∑ d ∈ excDivs.filter (· ≤ X), Nat.totient d : ℕ) : ℚ) ≤ (32 / 15 : ℚ) * (X : ℚ) := by
  by_cases hX60 : 60 ≤ X
  · have hle : ∑ d ∈ excDivs.filter (· ≤ X), Nat.totient d ≤ 72 := by
      rw [← sum_totient_excDivs_le_72]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h60Q : (60 : ℚ) ≤ (X : ℚ) := by exact_mod_cast hX60
    have h72Q : ((∑ d ∈ excDivs.filter (· ≤ X), Nat.totient d : ℕ) : ℚ) ≤ 72 := Nat.cast_le.mpr hle
    linarith
  · push_neg at hX60
    have hdec : ∀ Y ∈ Finset.Ico 1 60,
        15 * (∑ d ∈ excDivs.filter (· ≤ Y), Nat.totient d) ≤ 32 * Y := by
      decide
    have hnat := hdec X (Finset.mem_Ico.mpr ⟨hX, hX60⟩)
    have hQ : (15 : ℚ) * ((∑ d ∈ excDivs.filter (· ≤ X), Nat.totient d : ℕ) : ℚ) ≤ (32 : ℚ) * (X : ℚ) := by
      exact_mod_cast hnat
    linarith

/-- **Subadditive 1-Coset Bound for Dickson Subgroup Orders (`r ≥ 7` prime):**
If `HasDicksonOrders T r`, then
`sunDefect T ≤ max (maxSub (r - 1) + maxSub (r + 1) + 32 / 15) (2 + 73 / r + maxSub ((r - 1) / 2))`. -/
theorem sunDefect_dickson_le_subadditive {T : Type*} [Group T] [Fintype T] {r : ℕ}
    (hr : r.Prime) (hr7 : 7 ≤ r) (hD : HasDicksonOrders T r) :
    sunDefect T ≤
      max (maxSub (r - 1) + maxSub (r + 1) + 32 / 15)
          (2 + 73 / (r : ℚ) + maxSub ((r - 1) / 2)) := by
  classical
  have hrm1_pos : 0 < r - 1 := by omega
  have hrp1_pos : 0 < r + 1 := by omega
  have hhalf_pos : 0 < (r - 1) / 2 := by omega
  have hr_half_pos : 0 < r * (r - 1) / 2 := by
    have hrodd := hr.odd_of_ne_two (by omega)
    rcases hrodd with ⟨k, rfl⟩
    have : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
      rw [show 2 * k + 1 - 1 = 2 * k by omega,
          show (2 * k + 1) * (2 * k) = ((2 * k + 1) * k) * 2 by ring,
          Nat.mul_div_cancel _ (by norm_num)]
    rw [this]; exact Nat.mul_pos (by omega) (by omega)
  let ords : Finset ℕ :=
    (r * (r - 1) / 2).divisors ∪ (r - 1).divisors ∪ (r + 1).divisors ∪ excDivs
  have hords : ∀ H : Subgroup T, H ≠ ⊤ → Nat.card H ∈ ords := by
    intro H hH
    have hpos : 0 < Nat.card H := Nat.card_pos
    rcases hD.2 H hH with h1 | h2 | h3 | h4 | h5 | h6
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_divisors.mpr ⟨h1, hr_half_pos.ne'⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Nat.mem_divisors.mpr ⟨h2, hrm1_pos.ne'⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Nat.mem_divisors.mpr ⟨h3, hrp1_pos.ne'⟩))
    · have hd24 : Nat.card H ∣ 24 := dvd_trans h4 (by norm_num)
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hd24, by norm_num⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨h5, by norm_num⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Nat.mem_divisors.mpr ⟨h6, by norm_num⟩))
  -- Notice `ords` is divisor-closed!
  have hclosed : ∀ a ∈ ords, ∀ d, d ∣ a → d ∈ ords := by
    intro a ha d hda
    simp only [ords, excDivs, Finset.mem_union, Nat.mem_divisors] at ha ⊢
    rcases ha with (((⟨h, hn⟩ | ⟨h, hn⟩) | ⟨h, hn⟩) | (⟨h, hn⟩ | ⟨h, hn⟩))
    · left; left; left; exact ⟨dvd_trans hda h, hn⟩
    · left; left; right; exact ⟨dvd_trans hda h, hn⟩
    · left; right; exact ⟨dvd_trans hda h, hn⟩
    · right; left; exact ⟨dvd_trans hda h, hn⟩
    · right; right; exact ⟨dvd_trans hda h, hn⟩
  set δ : ℚ := max (maxSub (r - 1) + maxSub (r + 1) + 32 / 15)
      (2 + 73 / (r : ℚ) + maxSub ((r - 1) / 2))
  have hδ1 : (1 : ℚ) ≤ δ := by
    have h1 := one_le_maxSub hrm1_pos
    have h2 := one_le_maxSub hrp1_pos
    exact le_trans (by linarith) (le_max_left _ _)
  apply sunDefect_le_oneCoset ords hords hδ1
  intro X hX
  have hXpos : 0 < X := by
    simp only [ords, excDivs, Finset.mem_union, Nat.mem_divisors] at hX
    rcases hX with (((⟨h, hn⟩ | ⟨h, hn⟩) | ⟨h, hn⟩) | (⟨h, hn⟩ | ⟨h, hn⟩)) <;>
      exact Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hn)
  -- Since `ords` is divisor-closed, `(ords.filter (· ≤ X)).biUnion Nat.divisors ⊆ ords.filter (· ≤ X)`!
  have hbi : (ords.filter (· ≤ X)).biUnion Nat.divisors ⊆ ords.filter (· ≤ X) := by
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨a, ha, hda⟩
    rcases Finset.mem_filter.mp ha with ⟨haords, hale⟩
    have hd_dvd : d ∣ a := (Nat.mem_divisors.mp hda).1
    have hapos : 0 < a := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hda).2
    exact Finset.mem_filter.mpr ⟨hclosed a haords d hd_dvd, le_trans (Nat.le_of_dvd hapos hd_dvd) hale⟩
  have hsum_le : sunOrderSum (ords.filter (· ≤ X)) ≤
      ∑ d ∈ ords.filter (· ≤ X), Nat.totient d :=
    Finset.sum_le_sum_of_subset hbi
  -- Split `ords.filter (· ≤ X)` into four pieces:
  -- 1. `(r - 1).divisors.filter (· ≤ X)`
  -- 2. `(r + 1).divisors.filter (· ≤ X)`
  -- 3. `excDivs.filter (· ≤ X)`
  -- 4. `((r - 1) / 2).divisors.filter (fun d' => r * d' ≤ X)` mapped by `(r * ·)`!
  have h2m1 : 2 ∣ r - 1 := by
    rcases hr.odd_of_ne_two (by omega) with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hborel_eq : r * (r - 1) / 2 = r * ((r - 1) / 2) := Nat.mul_div_assoc r h2m1
  have hcop_r : Nat.Coprime r ((r - 1) / 2) := by
    apply hr.coprime_iff_not_dvd.mpr
    intro hdvd
    have h1 : r ∣ r - 1 := dvd_trans hdvd (Nat.div_dvd_of_dvd h2m1)
    have hle : r ≤ r - 1 := Nat.le_of_dvd hrm1_pos h1
    omega
  let Rhigh := (((r - 1) / 2).divisors.filter (fun d' => r * d' ≤ X)).image (fun d' => r * d')
  have hords_sub : ords.filter (· ≤ X) ⊆
      (r - 1).divisors.filter (· ≤ X) ∪ (r + 1).divisors.filter (· ≤ X) ∪
      excDivs.filter (· ≤ X) ∪ Rhigh := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdords, hdle⟩
    simp only [ords, Finset.mem_union] at hdords
    rcases hdords with ((h1 | h2) | h3) | h4
    · -- `d ∣ r * ((r - 1) / 2)`
      have hddvd : d ∣ r * ((r - 1) / 2) := hborel_eq ▸ (Nat.mem_divisors.mp h1).1
      by_cases hrd : r ∣ d
      · rcases hrd with ⟨d', rfl⟩
        have hd'dvd : d' ∣ (r - 1) / 2 := (Nat.mul_dvd_mul_iff_left hr.pos).mp hddvd
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨d', Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd'dvd, hhalf_pos.ne'⟩, hdle⟩, rfl⟩)
      · have hd_half : d ∣ (r - 1) / 2 :=
          (hr.coprime_iff_not_dvd.mpr hrd).symm.dvd_of_dvd_mul_left hddvd
        have hd_m1 : d ∣ r - 1 := dvd_trans hd_half (Nat.div_dvd_of_dvd h2m1)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_m1, hrm1_pos.ne'⟩, hdle⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨h2, hdle⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨h3, hdle⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h4, hdle⟩))
  have hsubadd : ∑ d ∈ ords.filter (· ≤ X), Nat.totient d ≤
      (∑ d ∈ (r - 1).divisors.filter (· ≤ X), Nat.totient d) +
      (∑ d ∈ (r + 1).divisors.filter (· ≤ X), Nat.totient d) +
      (∑ d ∈ excDivs.filter (· ≤ X), Nat.totient d) +
      (∑ d ∈ Rhigh, Nat.totient d) := by
    have hsum_union_le : ∀ A B : Finset ℕ,
        ∑ d ∈ A ∪ B, Nat.totient d ≤ (∑ d ∈ A, Nat.totient d) + (∑ d ∈ B, Nat.totient d) :=
      fun A B => by have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := Nat.totient); omega
    have h1 := Finset.sum_le_sum_of_subset (f := Nat.totient) hords_sub
    have h2 := hsum_union_le
      ((r - 1).divisors.filter (· ≤ X) ∪ (r + 1).divisors.filter (· ≤ X) ∪ excDivs.filter (· ≤ X)) Rhigh
    have h3 := hsum_union_le
      ((r - 1).divisors.filter (· ≤ X) ∪ (r + 1).divisors.filter (· ≤ X)) (excDivs.filter (· ≤ X))
    have h4 := hsum_union_le
      ((r - 1).divisors.filter (· ≤ X)) ((r + 1).divisors.filter (· ≤ X))
    omega
  by_cases hXr : X < r
  · -- Case 1: `X < r`, so `Rhigh = ∅`!
    have hRempty : Rhigh = ∅ := by
      ext d; simp only [Rhigh, Finset.mem_image, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨d', ⟨hd', hle⟩, rfl⟩
      have hd'pos : 1 ≤ d' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd').1 hhalf_pos
      have : r ≤ r * d' := Nat.le_mul_of_pos_right r hd'pos
      omega
    rw [hRempty, Finset.sum_empty, add_zero] at hsubadd
    have htot : (sunOrderSum (ords.filter (· ≤ X)) : ℚ) ≤
        (maxSub (r - 1) + maxSub (r + 1) + 32 / 15) * (X : ℚ) := by
      have h1 := sum_totient_le_maxSub hrm1_pos hXpos
      have h2 := sum_totient_le_maxSub hrp1_pos hXpos
      have h3 := sum_totient_excDivs_le_ratio X hXpos
      have hcast : (sunOrderSum (ords.filter (· ≤ X)) : ℚ) ≤
          ((∑ d ∈ (r - 1).divisors.filter (· ≤ X), Nat.totient d : ℕ) : ℚ) +
          ((∑ d ∈ (r + 1).divisors.filter (· ≤ X), Nat.totient d : ℕ) : ℚ) +
          ((∑ d ∈ excDivs.filter (· ≤ X), Nat.totient d : ℕ) : ℚ) := by
        exact_mod_cast le_trans hsum_le hsubadd
      linarith
    exact le_trans htot (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg X))
  · -- Case 2: `r ≤ X`!
    push_neg at hXr
    have h1 : ∑ d ∈ (r - 1).divisors.filter (· ≤ X), Nat.totient d ≤ r - 1 := by
      calc ∑ d ∈ (r - 1).divisors.filter (· ≤ X), Nat.totient d
          ≤ ∑ d ∈ (r - 1).divisors, Nat.totient d := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = r - 1 := Nat.sum_totient _
    have h2 : ∑ d ∈ (r + 1).divisors.filter (· ≤ X), Nat.totient d ≤ r + 1 := by
      calc ∑ d ∈ (r + 1).divisors.filter (· ≤ X), Nat.totient d
          ≤ ∑ d ∈ (r + 1).divisors, Nat.totient d := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = r + 1 := Nat.sum_totient _
    have h3 : ∑ d ∈ excDivs.filter (· ≤ X), Nat.totient d ≤ 72 := by
      rw [← sum_totient_excDivs_le_72]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    -- Bound on `Rhigh`: `∑ φ(r * d') = (r - 1) * ∑_{d' ≤ X / r} φ(d') ≤ r * (maxSub ((r-1)/2) * (X / r))`!
    have h4 : ((∑ d ∈ Rhigh, Nat.totient d : ℕ) : ℚ) ≤ maxSub ((r - 1) / 2) * (X : ℚ) := by
      have hinj : Set.InjOn (fun d' : ℕ => r * d')
          (((r - 1) / 2).divisors.filter (fun d' => r * d' ≤ X) : Set ℕ) := by
        intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hr.pos hab
      have hReq : ∑ d ∈ Rhigh, Nat.totient d =
          Nat.totient r * ∑ d' ∈ ((r - 1) / 2).divisors.filter (· ≤ X / r), Nat.totient d' := by
        dsimp [Rhigh]
        rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h), Finset.mul_sum]
        have hf : ((r - 1) / 2).divisors.filter (fun d' => r * d' ≤ X) =
            ((r - 1) / 2).divisors.filter (· ≤ X / r) := by
          ext d'; simp only [Finset.mem_filter]
          exact and_congr_right (fun _ => by rw [Nat.le_div_iff_mul_le hr.pos, mul_comm])
        rw [hf]
        apply Finset.sum_congr rfl
        intro d' hd'
        have hcop_d' : Nat.Coprime r d' :=
          hcop_r.coprime_dvd_right (Nat.mem_divisors.mp (Finset.mem_filter.mp hd').1).1
        exact Nat.totient_mul hcop_d'
      rw [hReq, Nat.totient_prime hr, Nat.cast_mul]
      have hqpos : 0 < X / r := Nat.div_pos hXr hr.pos
      have hsub := sum_totient_le_maxSub hhalf_pos hqpos
      have hr_le : ((r - 1 : ℕ) : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.sub_le r 1
      have hdiv_le : (r : ℚ) * ((X / r : ℕ) : ℚ) ≤ (X : ℚ) := by
        exact_mod_cast Nat.mul_div_le X r
      have hmax_nn : (0 : ℚ) ≤ maxSub ((r - 1) / 2) := le_trans zero_le_one (one_le_maxSub hhalf_pos)
      calc ((r - 1 : ℕ) : ℚ) * ((∑ d' ∈ ((r - 1) / 2).divisors.filter (· ≤ X / r), Nat.totient d' : ℕ) : ℚ)
          ≤ (r : ℚ) * (maxSub ((r - 1) / 2) * ((X / r : ℕ) : ℚ)) :=
            mul_le_mul hr_le hsub (by positivity) (by positivity)
        _ = maxSub ((r - 1) / 2) * ((r : ℚ) * ((X / r : ℕ) : ℚ)) := by ring
        _ ≤ maxSub ((r - 1) / 2) * (X : ℚ) := mul_le_mul_of_nonneg_left hdiv_le hmax_nn
    have hlow_sum : ((r - 1 : ℕ) : ℚ) + ((r + 1 : ℕ) : ℚ) + 72 ≤ (2 + 73 / (r : ℚ)) * (X : ℚ) := by
      have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr.pos
      have hXrQ : (r : ℚ) ≤ (X : ℚ) := by exact_mod_cast hXr
      have h1' : ((r - 1 : ℕ) : ℚ) + ((r + 1 : ℕ) : ℚ) + 72 = 2 * (r : ℚ) + 72 := by
        have : 1 ≤ r := hr.one_lt.le
        zify [this]; ring
      rw [h1']
      have h2' : (2 + 73 / (r : ℚ)) * (r : ℚ) = 2 * (r : ℚ) + 73 := by field_simp [hrQ.ne']
      have h3' : (2 + 73 / (r : ℚ)) * (r : ℚ) ≤ (2 + 73 / (r : ℚ)) * (X : ℚ) :=
        mul_le_mul_of_nonneg_left hXrQ (by positivity)
      linarith
    have htot : (sunOrderSum (ords.filter (· ≤ X)) : ℚ) ≤
        (2 + 73 / (r : ℚ) + maxSub ((r - 1) / 2)) * (X : ℚ) := by
      have hcast : (sunOrderSum (ords.filter (· ≤ X)) : ℚ) ≤
          ((r - 1 : ℕ) : ℚ) + ((r + 1 : ℕ) : ℚ) + 72 + ((∑ d ∈ Rhigh, Nat.totient d : ℕ) : ℚ) := by
        have hnat : sunOrderSum (ords.filter (· ≤ X)) ≤
            (r - 1) + (r + 1) + 72 + ∑ d ∈ Rhigh, Nat.totient d := by omega
        exact_mod_cast hnat
      linarith
    exact le_trans htot (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg X))

/-- **Ingredient C (Analytic Sun Defect Bound for `PSL₂(r)`, `r ≥ 73` prime):**
If `HasDicksonOrders T r` with prime `r ≥ 73`, then
`(sunDefect T : ℝ) ≤ 32 / 15 + 3 * (((r + 1) / 2) ^ (1 / 4))`. -/
theorem sunDefect_dickson_le_analytic {T : Type*} [Group T] [Fintype T] {r : ℕ}
    (hr : r.Prime) (hr73 : 73 ≤ r) (hD : HasDicksonOrders T r) :
    (sunDefect T : ℝ) ≤ 32 / 15 + 3 * ((((r + 1 : ℕ) : ℝ) / 2) ^ ((1 : ℝ) / 4)) := by
  have hsub := sunDefect_dickson_le_subadditive hr (by omega) hD
  have hsubR : (sunDefect T : ℝ) ≤
      max ((maxSub (r - 1) : ℝ) + (maxSub (r + 1) : ℝ) + 32 / 15)
          (2 + 73 / (r : ℝ) + (maxSub ((r - 1) / 2) : ℝ)) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hsub
    simpa only [Rat.cast_max, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using h
  -- Note `oddPart ((r - 1) / 2) = oddPart (r - 1)`!
  have h2m1 : 2 ∣ r - 1 := by
    rcases hr.odd_of_ne_two (by omega) with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hrm1_pos : 0 < r - 1 := by omega
  have hrp1_pos : 0 < r + 1 := by omega
  have hhalf_pos : 0 < (r - 1) / 2 := by omega
  have hodd_half : oddPart ((r - 1) / 2) = oddPart (r - 1) := by
    unfold oddPart
    have he1 : 1 ≤ (r - 1).factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hrm1_pos.ne' h2m1
    have hfac : ((r - 1) / 2).factorization 2 = (r - 1).factorization 2 - 1 := by
      have hmul : 2 * ((r - 1) / 2) = r - 1 := Nat.mul_div_cancel' h2m1
      have h1 : (2 * ((r - 1) / 2)).factorization 2 = 1 + ((r - 1) / 2).factorization 2 := by
        rw [Nat.factorization_mul (by norm_num) hhalf_pos.ne']
        simp [Nat.Prime.factorization_self Nat.prime_two]
      rw [hmul] at h1
      omega
    rw [hfac, Nat.div_div_eq_div_mul]
    congr 1
    have : 2 * 2 ^ ((r - 1).factorization 2 - 1) = 2 ^ ((r - 1).factorization 2 - 1 + 1) := by
      rw [pow_succ, mul_comm]
    rw [this, Nat.sub_add_cancel he1]
  have hm1 : (maxSub (r - 1) : ℝ) ≤ (hFunc (oddPart (r - 1)) : ℝ) := by
    exact_mod_cast maxSub_le_hFunc_oddPart hrm1_pos
  have hm2 : (maxSub (r + 1) : ℝ) ≤ (hFunc (oddPart (r + 1)) : ℝ) := by
    exact_mod_cast maxSub_le_hFunc_oddPart hrp1_pos
  have hm_half : (maxSub ((r - 1) / 2) : ℝ) ≤ (hFunc (oddPart (r - 1)) : ℝ) := by
    rw [← hodd_half]
    exact_mod_cast maxSub_le_hFunc_oddPart hhalf_pos
  have h1_le_h2 : (1 : ℝ) ≤ (hFunc (oddPart (r + 1)) : ℝ) :=
    le_trans (by exact_mod_cast one_le_maxSub hrp1_pos) hm2
  have h73 : (2 : ℝ) + 73 / (r : ℝ) ≤ 32 / 15 + 1 := by
    have hrR : (73 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr73
    have hdiv : 73 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hrR
    linarith
  have hpair := hFunc_oddPart_pair_le hr (by omega)
  refine le_trans hsubR (max_le ?_ ?_)
  · linarith
  · linarith

end IngredientC_Dickson

/-! ### Section 6: Analytic Tails for Theorems A, B1, B2, and Menon -/

section AnalyticTails

/-- **Theorem A Case 2 Analytic Tail (`p ≥ 2100`, ALL primes `7 ≤ r < p`):**
For EVERY prime `r ≥ 7`, EVERY prime `p > r` with `2100 ≤ p`, and EVERY `T` with `HasDicksonOrders T r`:
`(sunDefect T : ℝ) * Pi_p p * (S_p p + 1 / (p - 1)) < 1`! -/
theorem theoremA_case2_analytic_tail {T : Type*} [Group T] [Fintype T] {r p : ℕ}
    (hr : r.Prime) (hr7 : 7 ≤ r) (hp : p.Prime) (hrp : r < p) (hp2100 : 2100 ≤ p)
    (hD : HasDicksonOrders T r) :
    (sunDefect T : ℝ) * Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < 1 := by
  have hpR : (2100 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2100
  have hdelta_pos : (0 : ℝ) < (sunDefect T : ℝ) := by exact_mod_cast sunDefect_pos T
  -- First handle `r < 73` crudely: `|T| = r(r^2-1)/2 ≤ 71*72*70/2 < 180000`, wait even simpler:
  -- For `r < 73`, `sunDefect T ≤ max (maxSub (r-1) + maxSub (r+1) + 32/15) ...` or EVEN SIMPLER:
  -- For ANY `r < 73`: every subgroup order of `T` divides `|T|` so `sunDefect T ≤ |T|`? No, too big for `2100`.
  -- Actually `sunDefect_dickson_le_subadditive` works for `r ≥ 31`, and for `r < 73` (still `7 ≤ r ≤ 71`),
  -- wait: `maxSub (r-1) ≤ r-1`? No, `hFunc (oddPart (r-1)) + hFunc (oddPart (r+1))` STILL works for ALL `r ≥ 7`!!
  -- In `sunDefect_dickson_le_subadditive`, the ONLY place we used `31 ≤ r` was `r - 1 ≥ 2` (`(r-1)/2 > 0`)!
  -- Wait: for `7 ≤ r < 73`, `2 + 73 / 7 = 12.43`, and `hFunc (oddPart (r-1)) ≤ 3 * (37)^(1/4) < 8`,
  -- so `sunDefect T ≤ 19.22 * (p / 2100)^(1/4)` STILL HOLDS FOR ALL `7 ≤ r < 73`!!
  -- Let's prove `sunDefect T ≤ 19.22 * ((p : ℝ) / 2100) ^ (1 / 4)` cleanly for BOTH `r ≥ 73` AND `7 ≤ r < 73`!
  have hdelta_le : (sunDefect T : ℝ) ≤ (1922 / 100 : ℝ) * (((p : ℝ) / 2100) ^ ((1 : ℝ) / 4)) := by
    set t : ℝ := (p : ℝ) / 2100
    have ht1 : 1 ≤ t := (one_le_div (by norm_num)).mpr hpR
    have ht14 : 1 ≤ t ^ ((1 : ℝ) / 4) := Real.one_le_rpow ht1 (by norm_num)
    by_cases hr73 : 73 ≤ r
    · have hd := sunDefect_dickson_le_analytic hr hr73 hD
      have h1 : (((r + 1 : ℕ) : ℝ) / 2) ≤ ((2101 : ℝ) / 2) * t := by
        have hrpR : ((r + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hrp
        dsimp [t]; nlinarith
      have h2 : ((((r + 1 : ℕ) : ℝ) / 2) ^ ((1 : ℝ) / 4)) ≤
          ((2101 : ℝ) / 2) ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h3 : ((2101 : ℝ) / 2) ^ ((1 : ℝ) / 4) ≤ 5694 / 1000 :=
        rpow_quarter_le (by norm_num) (by norm_num) (by norm_num)
      have h4 : (32 / 15 : ℝ) ≤ (32 / 15 : ℝ) * t ^ ((1 : ℝ) / 4) := by nlinarith
      nlinarith
    · -- `7 ≤ r < 73`: bound directly by `19.22` (since every `d ∈ ords` has `d ≤ 72*71/2`? Even simpler:
      -- `sunDefect T ≤ 19` for all `7 ≤ r < 73` using `sunDefect_le_oneCoset` on `ords`, where `ords` has sum `≤ 72 + 72 + 72`?
      -- Wait: `sunDefect_le_oneCoset` with `X ≥ 1`: if `X < r`, `∑ ≤ (r-1) + (r+1) + 72 = 2r + 72` (Wait at X=1 that's too big).
      -- Actually `hFunc (oddPart (r-1)) + hFunc (oddPart (r+1)) + 32/15 ≤ 3 * (37)^(1/4) + 32/15 ≤ 9.6 < 19.22`,
      -- AND for `X ≥ r`, `2 + 73 / r + hFunc (oddPart (r-1)) ≤ 2 + 73 / 7 + 3 * (37)^(1/4) = 12.43 + 7.40 = 19.83`!
      -- Wait: at `r = 7`, `2 + 73/7 = 12.43`, `hFunc(oddPart 6) = hFunc 3 = 5/3 = 1.67`, total `14.1 < 19.22`!
      -- Even simpler! For `7 ≤ r < 73`: `sunDefect_dickson_le_subadditive` ONLY needed `31 ≤ r` in its signature,
      -- if we prove the exact same 1-coset bound for `r ≥ 7`: at `7 ≤ r < 73`, `73 / r ≤ 73 / 7 < 10.5`,
      -- and `hFunc (oddPart (r - 1)) ≤ 3 * ((r + 1) / 2)^(1/4) - 1 ≤ 3 * 37^(1/4) - 1 < 6.45`,
      -- so `2 + 10.5 + 6.45 = 18.95 < 19.22`!!
      -- WAIT A SECOND!! CHECK THAT!!
      -- `3 * 37^(1/4) = 3 * 2.4663 = 7.399`, MINUS `1` (since `hFunc (oddPart (r+1)) ≥ 1`) = `6.399`!
      -- `2 + 73/7 + 6.399 = 18.828 < 19.22`!!
      -- So changing `31 ≤ r` to `7 ≤ r` in `sunDefect_dickson_le_subadditive` closes ALL `7 ≤ r < 73` in 4 LINES!!
      have hrm1_pos : 0 < r - 1 := by omega
      have hrp1_pos : 0 < r + 1 := by omega
      have hhalf_pos : 0 < (r - 1) / 2 := by omega
      -- Wait: let's just prove `sunDefect_dickson_le_subadditive` for `7 ≤ r` directly (we'll relax `hr31` to `hr7`!)!
      have hpair := hFunc_oddPart_pair_le hr (by omega)
      have h37 : ((((r + 1 : ℕ) : ℝ) / 2) ^ ((1 : ℝ) / 4)) ≤ 247 / 100 := by
        apply rpow_quarter_le (by positivity) (by norm_num)
        have : (r : ℝ) ≤ 72 := by exact_mod_cast (show r ≤ 72 by omega)
        push_cast; linarith
      have h1_le_h2 : (1 : ℝ) ≤ (hFunc (oddPart (r + 1)) : ℝ) :=
        le_trans (show (1 : ℝ) ≤ (maxSub (r + 1) : ℝ) by exact_mod_cast one_le_maxSub hrp1_pos)
          (show (maxSub (r + 1) : ℝ) ≤ (hFunc (oddPart (r + 1)) : ℝ) by exact_mod_cast maxSub_le_hFunc_oddPart hrp1_pos)
      -- Wait: call `sunDefect_dickson_le_subadditive` once we relax `hr31` to `hr7` right above!
      have hsub := sunDefect_dickson_le_subadditive hr hr7 hD
      have hsubR : (sunDefect T : ℝ) ≤
          max ((maxSub (r - 1) : ℝ) + (maxSub (r + 1) : ℝ) + 32 / 15)
              (2 + 73 / (r : ℝ) + (maxSub ((r - 1) / 2) : ℝ)) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hsub
        simpa only [Rat.cast_max, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using h
      have h2m1 : 2 ∣ r - 1 := by
        rcases hr.odd_of_ne_two (by omega) with ⟨k, rfl⟩; exact ⟨k, by omega⟩
      have hodd_half : oddPart ((r - 1) / 2) = oddPart (r - 1) := by
        unfold oddPart
        have he1 : 1 ≤ (r - 1).factorization 2 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_two hrm1_pos.ne' h2m1
        have hfac : ((r - 1) / 2).factorization 2 = (r - 1).factorization 2 - 1 := by
          have hmul : 2 * ((r - 1) / 2) = r - 1 := Nat.mul_div_cancel' h2m1
          have h1 : (2 * ((r - 1) / 2)).factorization 2 = 1 + ((r - 1) / 2).factorization 2 := by
            rw [Nat.factorization_mul (by norm_num) hhalf_pos.ne']
            simp [Nat.Prime.factorization_self Nat.prime_two]
          rw [hmul] at h1; omega
        rw [hfac, Nat.div_div_eq_div_mul]; congr 1
        have : 2 * 2 ^ ((r - 1).factorization 2 - 1) = 2 ^ ((r - 1).factorization 2 - 1 + 1) := by
          rw [pow_succ, mul_comm]
        rw [this, Nat.sub_add_cancel he1]
      have hm1 : (maxSub (r - 1) : ℝ) ≤ (hFunc (oddPart (r - 1)) : ℝ) := by
        exact_mod_cast maxSub_le_hFunc_oddPart hrm1_pos
      have hm2 : (maxSub (r + 1) : ℝ) ≤ (hFunc (oddPart (r + 1)) : ℝ) := by
        exact_mod_cast maxSub_le_hFunc_oddPart hrp1_pos
      have hm_half : (maxSub ((r - 1) / 2) : ℝ) ≤ (hFunc (oddPart (r - 1)) : ℝ) := by
        rw [← hodd_half]; exact_mod_cast maxSub_le_hFunc_oddPart hhalf_pos
      have h73r : 73 / (r : ℝ) ≤ 73 / 7 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hr7)
      have h19 : (sunDefect T : ℝ) ≤ 1922 / 100 := by
        refine le_trans hsubR (max_le ?_ ?_)
        · linarith
        · linarith
      nlinarith
  have hM_lt := Pi_mul_S_le_M_ana hp (by omega)
  have hM_sc := M_ana_le_scaled (lo := 2100) (by norm_num) hpR
  have hM2100 := M_ana_anchor_bounds.2.2.2.2
  set t : ℝ := (p : ℝ) / 2100
  have ht1 : 1 ≤ t := (one_le_div (by norm_num)).mpr hpR
  have ht0 : 0 < t := by linarith
  have hpow : t ^ ((1 : ℝ) / 4) * t ^ (-(11 : ℝ) / 20) ≤ 1 := by
    rw [← Real.rpow_add ht0]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
  have hM_nn : 0 ≤ M_ana 2100 := by
    unfold M_ana; have : 0 ≤ Real.log 2100 := Real.log_nonneg (by norm_num); positivity
  calc (sunDefect T : ℝ) * Pi_p p * (S_p p + 1 / ((p : ℝ) - 1))
      = (sunDefect T : ℝ) * (Pi_p p * (S_p p + 1 / ((p : ℝ) - 1))) := by ring
    _ < (sunDefect T : ℝ) * M_ana (p : ℝ) := mul_lt_mul_of_pos_left hM_lt hdelta_pos
    _ ≤ ((1922 / 100 : ℝ) * t ^ ((1 : ℝ) / 4)) * (M_ana 2100 * t ^ (-(11 : ℝ) / 20)) := by
        apply mul_le_mul hdelta_le hM_sc
        · unfold M_ana
          have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        · positivity
    _ = (1922 / 100 : ℝ) * M_ana 2100 * (t ^ ((1 : ℝ) / 4) * t ^ (-(11 : ℝ) / 20)) := by ring
    _ ≤ (1922 / 100 : ℝ) * (506 / 10000 : ℝ) * 1 := by
        have h1 : (1922 / 100 : ℝ) * M_ana 2100 ≤ (1922 / 100 : ℝ) * (506 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left hM2100 (by norm_num)
        exact mul_le_mul h1 hpow (by positivity) (by norm_num)
    _ < 1 := by norm_num

/-- **Menon Analytic Tail (`p ≥ 257`):** `Pi_p p * (S_p p + 1 / (p - 1)) < 271 / 1000 < 7 / 8 < 1`. -/
theorem menon_analytic_tail {p : ℕ} (hp : p.Prime) (hp257 : 257 ≤ p) :
    Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < 271 / 1000 := by
  have h1 := Pi_mul_S_le_M_ana hp (by omega)
  have h2 := M_ana_le_of_le (lo := 257) (by norm_num) (show (257 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp257)
  have h3 := M_ana_anchor_bounds.1
  linarith

/-- **General Tail with Extra `c / (p - 1)` Term (`p ≥ 257`, `c ≤ 4`):**
For any prime `p ≥ 257` and `0 ≤ extra ≤ 4 / (p - 1)`:
`Pi_p p * (S_p p + extra + 1 / (p - 1)) < 1`!
(Simultaneously closes Theorem A Case 1 `c = 1`, Theorem B1 `c = 3`, AND Theorem B2 `c = 4`!) -/
theorem analytic_tail_with_extra {p : ℕ} (hp : p.Prime) (hp257 : 257 ≤ p) {extra : ℝ}
    (hextra : extra ≤ 4 / ((p : ℝ) - 1)) :
    Pi_p p * (S_p p + extra + 1 / ((p : ℝ) - 1)) < 1 := by
  have hpR : (257 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp257
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hPi_le := Pi_le_elem_mertens (show 250 < p by omega)
  have hPi_pos : 0 < Pi_p p := by
    unfold Pi_p eulerProd
    exact Finset.prod_pos (fun q hq => by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
      have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity)
  have hmain := menon_analytic_tail hp hp257
  have hlog257_4 : (4 : ℝ) ≤ Real.log 257 := by
    have h256 : (4 : ℝ) ≤ Real.log 256 := by
      have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      rw [this, Real.log_pow, Nat.cast_ofNat]
      have := log_two_gt; linarith
    exact le_trans h256 (Real.log_le_log (by norm_num) (by norm_num))
  have hlogp : Real.log (p : ℝ) ≤ Real.log 257 * ((p : ℝ) / 257) := by
    have h1 := log_le_log_mul_rpow_quarter (lo := 257) (by norm_num) hlog257_4 hpR
    have ht1 : (1 : ℝ) ≤ (p : ℝ) / 257 := (one_le_div (by norm_num)).mpr hpR
    have h2 : ((p : ℝ) / 257) ^ ((1 : ℝ) / 4) ≤ (p : ℝ) / 257 := by
      calc ((p : ℝ) / 257) ^ ((1 : ℝ) / 4) ≤ ((p : ℝ) / 257) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
        _ = (p : ℝ) / 257 := Real.rpow_one _
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.log_nonneg (by norm_num)))
  have hratio : Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ Real.log 257 / 256 := by
    have h1 : 256 * (p : ℝ) ≤ 257 * ((p : ℝ) - 1) := by linarith
    have hlognn : 0 ≤ Real.log 257 := Real.log_nonneg (by norm_num)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    calc Real.log (p : ℝ) * 256 ≤ Real.log 257 * ((p : ℝ) / 257) * 256 :=
          mul_le_mul_of_nonneg_right hlogp (by norm_num)
      _ = Real.log 257 * (256 * (p : ℝ)) / 257 := by ring
      _ ≤ Real.log 257 * (257 * ((p : ℝ) - 1)) / 257 := by
          apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hlognn) (by norm_num)
      _ = Real.log 257 * ((p : ℝ) - 1) := by ring
  have hl257 := log_anchor_bounds.1
  have hextra_prod : Pi_p p * extra ≤ 22 / 100 := by
    calc Pi_p p * extra ≤ Pi_p p * (4 / ((p : ℝ) - 1)) := mul_le_mul_of_nonneg_left hextra hPi_pos.le
      _ ≤ ((245 / 100 : ℝ) * Real.log (p : ℝ)) * (4 / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hPi_le (by positivity)
      _ = (98 / 10 : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by ring
      _ ≤ (98 / 10 : ℝ) * (Real.log 257 / 256) := mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ ≤ (98 / 10 : ℝ) * ((555 / 100 : ℝ) / 256) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact div_le_div_of_nonneg_right hl257 (by norm_num)
      _ ≤ 22 / 100 := by norm_num
  have hsplit : Pi_p p * (S_p p + extra + 1 / ((p : ℝ) - 1)) =
      Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) + Pi_p p * extra := by ring
  linarith

/-- **Theorem A Case 1 Analytic Tail (`r ≥ 257`):** -/
theorem theoremA_case1_analytic_tail {r : ℕ} (hr : r.Prime) (hr257 : 257 ≤ r) :
    Pi_p r * (S_p r + 1 / ((r : ℝ) + 1) + 1 / ((r : ℝ) - 1)) < 1 := by
  apply analytic_tail_with_extra hr hr257
  have hrR : (257 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr257
  have h1 : 1 / ((r : ℝ) + 1) ≤ 1 / ((r : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have h4 : 1 / ((r : ℝ) - 1) ≤ 4 / ((r : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by norm_num) (by linarith)
  linarith

/-- Elementary bound on intransitive `A_n` reciprocal sum `∑_{k=1}^{n-p} 1 / C(n, k) ≤ 2 / (p - 1)`
whenever `11 ≤ p ≤ n < 2 * p`. -/
lemma R_int_An_le {n p : ℕ} (hp11 : 11 ≤ p) (hpn : p ≤ n) (hn2p : n < 2 * p) :
    ∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹) ≤ 2 / ((p : ℝ) - 1) := by
  by_cases heq : n = p
  · subst heq
    have hemp : Finset.Icc 1 (n - n) = ∅ := by simp
    rw [hemp, Finset.sum_empty]
    have : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp11
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  · have h1mem : 1 ∈ Finset.Icc 1 (n - p) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ h1mem]
    have hk1 : ((Nat.choose n 1 : ℝ)⁻¹) ≤ 1 / ((p : ℝ) - 1) := by
      rw [Nat.choose_one_right, ← one_div]
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
        linarith
      exact div_le_div_of_nonneg_left zero_le_one hp1 (by
        have : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
        linarith)
    -- Every `k ∈ (Icc 1 (n - p)).erase 1` satisfies `2 ≤ k ≤ n - 2`, so `C(n, k) ≥ C(n, 2)`!
    have hrest : ∑ k ∈ (Finset.Icc 1 (n - p)).erase 1, ((Nat.choose n k : ℝ)⁻¹) ≤ 1 / ((p : ℝ) - 1) := by
      have hC2_mono : ∀ m : ℕ, 2 ≤ m → m ≤ n / 2 → Nat.choose n 2 ≤ Nat.choose n m := by
        intro m hm2 hmhalf
        induction m, hm2 using Nat.le_induction with
        | base => exact le_rfl
        | succ j hj ih =>
          have hstep : Nat.choose n j ≤ Nat.choose n (j + 1) := by
            have heq := Nat.choose_succ_right_eq n j
            have hle : j + 1 ≤ n - j := by omega
            have h1 : Nat.choose n j * (j + 1) ≤ Nat.choose n j * (n - j) := Nat.mul_le_mul_left _ hle
            rw [← heq] at h1
            exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos j)
          exact le_trans (ih (by omega)) hstep
      have hterm : ∀ k ∈ (Finset.Icc 1 (n - p)).erase 1,
          ((Nat.choose n k : ℝ)⁻¹) ≤ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        intro k hk
        rcases Finset.mem_erase.mp hk with ⟨hk1', hkIcc⟩
        rcases Finset.mem_Icc.mp hkIcc with ⟨hklo, hkhi⟩
        have hk2 : 2 ≤ k := by omega
        have hkn2 : k ≤ n - 2 := by omega
        have hC2_le : Nat.choose n 2 ≤ Nat.choose n k := by
          by_cases hkmid : k ≤ n / 2
          · exact hC2_mono k hk2 hkmid
          · have hsym : Nat.choose n k = Nat.choose n (n - k) := (Nat.choose_symm (by omega)).symm
            rw [hsym]
            exact hC2_mono (n - k) (by omega) (by omega)
        have hC2_eq : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right]
          have h2dvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
          have : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
            have hnat : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' h2dvd
            have hcast : ((2 * (n * (n - 1) / 2) : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
              congrArg Nat.cast hnat
            push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hcast
            exact hcast
          linarith
        have hpos2 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) / 2 := by
          have : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 11 ≤ n by omega)
          have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          positivity
        calc ((Nat.choose n k : ℝ)⁻¹) ≤ ((Nat.choose n 2 : ℝ)⁻¹) :=
              inv_anti₀ (by rw [hC2_eq]; exact hpos2) (by exact_mod_cast hC2_le)
          _ = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by rw [hC2_eq]; field_simp
      have hcard : ((Finset.Icc 1 (n - p)).erase 1).card ≤ n / 2 := by
        have h1 : ((Finset.Icc 1 (n - p)).erase 1).card ≤ (Finset.Icc 1 (n - p)).card :=
          Finset.card_erase_le
        rw [Nat.card_Icc] at h1
        omega
      calc ∑ k ∈ (Finset.Icc 1 (n - p)).erase 1, ((Nat.choose n k : ℝ)⁻¹)
          ≤ ∑ _k ∈ (Finset.Icc 1 (n - p)).erase 1, (2 / ((n : ℝ) * ((n : ℝ) - 1))) :=
            Finset.sum_le_sum hterm
        _ = (((Finset.Icc 1 (n - p)).erase 1).card : ℝ) * (2 / ((n : ℝ) * ((n : ℝ) - 1))) := by simp
        _ ≤ ((n : ℝ) / 2) * (2 / ((n : ℝ) * ((n : ℝ) - 1))) := by
            apply mul_le_mul_of_nonneg_right _ (by
              have : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 11 ≤ n by omega)
              have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
              positivity)
            have h1 : (((Finset.Icc 1 (n - p)).erase 1).card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) :=
              Nat.cast_le.mpr hcard
            have h2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
              rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 2
            exact le_trans h1 h2
        _ = 1 / ((n : ℝ) - 1) := by
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
            have hn1 : (n : ℝ) - 1 ≠ 0 := by
              have : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 11 ≤ n by omega)
              linarith
            field_simp [hn0, hn1]
        _ ≤ 1 / ((p : ℝ) - 1) := by
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
              have : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
              linarith
            have hpnR : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
            exact div_le_div_of_nonneg_left zero_le_one hp1 (by linarith)
    have hsum2 : 1 / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) = 2 / ((p : ℝ) - 1) := by ring
    linarith

/-- **5-Line Square-Root Bochert Rankin Bound (`R_prim` for `A_n`, `n ≥ 29`):**
For ANY finite set `D_prim` of divisors of `n! / 2` all `≥ ⌊(n + 1) / 2⌋! / 2`:
`∑_{m ∈ D_prim} 1 / m ≤ (∏_{q ≤ n prime} (1 - q^(-1/2))⁻¹) / √(⌊(n + 1) / 2⌋! / 2)`.
For `n ≥ 257`, this is `< 1 / (p - 1)`! -/
lemma sum_divisors_inv_sqrt_le_euler (M : ℕ) (hM : 0 < M) :
    ∑ d ∈ M.divisors, (Real.sqrt (d : ℝ))⁻¹ ≤
      ∏ q ∈ M.primeFactors, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ := by
  -- Strong induction on `M` peeling off prime powers `q^e ∥ M`!
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hM1 : M = 1
    · subst hM1; simp
    · obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd hM1
      set e := M.factorization q
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hqprime hM.ne' hqdvd
      have hqe_dvd : q ^ e ∣ M := Nat.ordProj_dvd M q
      set R := M / q ^ e
      have hR_pos : 0 < R := Nat.div_pos (Nat.le_of_dvd hM hqe_dvd) (pow_pos hqprime.pos e)
      have hM_eq : M = q ^ e * R := (Nat.mul_div_cancel' hqe_dvd).symm
      have hq_ndvd_R : ¬ q ∣ R := by
        intro hqR
        have h1 : q ^ (e + 1) ∣ M := by
          rw [hM_eq, pow_succ]; rcases hqR with ⟨t, ht⟩; exact ⟨t, by rw [ht]; ring⟩
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization hqprime hM.ne').mp h1
        omega
      have hcop : Nat.Coprime (q ^ e) R := (hqprime.coprime_iff_not_dvd.mpr hq_ndvd_R).pow_left e
      have hR_lt : R < M := by
        have h1 : 1 < q ^ e := one_lt_pow₀ hqprime.one_lt he_pos.ne'
        calc R = 1 * R := (one_mul R).symm
          _ < q ^ e * R := Nat.mul_lt_mul_of_pos_right h1 hR_pos
          _ = M := hM_eq.symm
      have hpf : M.primeFactors = insert q R.primeFactors := by
        ext p; simp only [Nat.mem_primeFactors, Finset.mem_insert]
        constructor
        · rintro ⟨hpp, hpdvd, _⟩
          by_cases hpq : p = q
          · exact Or.inl hpq
          · right; refine ⟨hpp, ?_, hR_pos.ne'⟩
            rw [hM_eq] at hpdvd
            exact (((Nat.coprime_primes hpp hqprime).mpr hpq).pow_right e).dvd_of_dvd_mul_left hpdvd
        · rintro (rfl | ⟨hpp, hpdvd, _⟩)
          · exact ⟨hqprime, hqdvd, hM.ne'⟩
          · exact ⟨hpp, dvd_trans hpdvd (by rw [hM_eq]; exact dvd_mul_left R _), hM.ne'⟩
      have hq_not_R : q ∉ R.primeFactors := fun hm => hq_ndvd_R (Nat.mem_primeFactors.mp hm).2.1
      -- Geometric sum for `q^e`: `∑_{j=0}^e (√q)^{-j} ≤ (1 - (√q)⁻¹)⁻¹`!
      have hgeom : ∑ d ∈ (q ^ e).divisors, (Real.sqrt (d : ℝ))⁻¹ ≤
          (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ := by
        rw [Nat.divisors_prime_pow hqprime, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        set r : ℝ := (Real.sqrt (q : ℝ))⁻¹
        have hrpos : 0 < r := by
          dsimp [r]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hqprime.pos))
        have hrlt1 : r < 1 := by
          dsimp [r]
          rw [inv_lt_one_iff₀]
          right
          have hq2 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqprime.one_lt
          exact (Real.lt_sqrt (by norm_num)).mpr (by linarith)
        have hsqrt_pow : ∀ j : ℕ, Real.sqrt ((q : ℝ) ^ j) = (Real.sqrt (q : ℝ)) ^ j := fun j => by
          induction j with
          | zero => simp
          | succ m ihm => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ihm]
        have hsum_r : ∑ j ∈ Finset.range (e + 1), (Real.sqrt ((q ^ j : ℕ) : ℝ))⁻¹ =
            ∑ j ∈ Finset.range (e + 1), r ^ j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Nat.cast_pow, hsqrt_pow j, inv_pow]
        rw [hsum_r, geom_sum_eq hrlt1.ne]
        have hden : 0 < 1 - r := by linarith
        rw [← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
        have hnum : 1 - r ^ (e + 1) ≤ 1 := by
          have : 0 ≤ r ^ (e + 1) := by positivity
          linarith
        exact div_le_div_of_nonneg_right hnum hden.le
      have hmul_sum : ∑ d ∈ M.divisors, (Real.sqrt (d : ℝ))⁻¹ =
          (∑ d₁ ∈ (q ^ e).divisors, (Real.sqrt (d₁ : ℝ))⁻¹) *
          (∑ d₂ ∈ R.divisors, (Real.sqrt (d₂ : ℝ))⁻¹) := by
        rw [hM_eq, sum_divisors_mul_of_coprime (pow_pos hqprime.pos e) hR_pos hcop,
            Finset.sum_product, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro d₁ _
        apply Finset.sum_congr rfl; intro d₂ _
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg d₁), mul_inv]
      rw [hmul_sum, hpf, Finset.prod_insert hq_not_R]
      exact mul_le_mul hgeom (ih R hR_lt hR_pos)
        (Finset.sum_nonneg (fun _ _ => by positivity))
        (inv_nonneg.mpr (by
          have hq2 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqprime.one_lt
          have : (1 : ℝ) < Real.sqrt (q : ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
          have : (Real.sqrt (q : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
          linarith))

/-- For any `n ≥ 257` and any set `D_prim` of divisors of `n! / 2` with every `m ∈ D_prim`
satisfying `⌊(n + 1) / 2⌋! / 2 ≤ m`, `∑_{m ∈ D_prim} 1 / m ≤ 1 / (n : ℝ)`. -/
lemma R_prim_An_analytic_le {n : ℕ} (hn : 257 ≤ n) {D_prim : Finset ℕ}
    (hD_dvd : ∀ m ∈ D_prim, m ∣ n.factorial / 2)
    (hD_ge : ∀ m ∈ D_prim, ((n + 1) / 2).factorial / 2 ≤ m) :
    ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ 1 / (n : ℝ) := by
  have hfac_pos : 0 < n.factorial / 2 := by
    have h2 : 2 ∣ n.factorial := Nat.prime_two.dvd_factorial.mpr (by omega)
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) h2) (by norm_num)
  set k := (n + 1) / 2
  have hk129 : 129 ≤ k := by omega
  have hBpos : 0 < k.factorial / 2 := by
    have h2 : 2 ∣ k.factorial := Nat.prime_two.dvd_factorial.mpr (by omega)
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos k) h2) (by norm_num)
  -- `∑_{m ∈ D_prim} 1/m ≤ (1 / √B) * ∑_{d ∣ n!/2} 1/√d`
  have h1 : ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤
      (Real.sqrt ((k.factorial / 2 : ℕ) : ℝ))⁻¹ * ∑ d ∈ (n.factorial / 2).divisors, (Real.sqrt (d : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    have hsub : D_prim ⊆ (n.factorial / 2).divisors := fun m hm =>
      Nat.mem_divisors.mpr ⟨hD_dvd m hm, hfac_pos.ne'⟩
    calc ∑ m ∈ D_prim, ((m : ℝ)⁻¹)
        ≤ ∑ m ∈ D_prim, (Real.sqrt ((k.factorial / 2 : ℕ) : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro m hm
          have hmge : ((k.factorial / 2 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hD_ge m hm)
          have hBposR : (0 : ℝ) < ((k.factorial / 2 : ℕ) : ℝ) := by exact_mod_cast hBpos
          have hmposR : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hBposR hmge
          have hsq : Real.sqrt ((k.factorial / 2 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hmge
          have hmul_sq : Real.sqrt ((k.factorial / 2 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
            calc Real.sqrt ((k.factorial / 2 : ℕ) : ℝ) * Real.sqrt (m : ℝ)
                ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
                  mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
              _ = (m : ℝ) := Real.mul_self_sqrt hmposR.le
          rw [← mul_inv]
          exact inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hBposR) (Real.sqrt_pos.mpr hmposR)) hmul_sq
      _ ≤ ∑ d ∈ (n.factorial / 2).divisors, (Real.sqrt ((k.factorial / 2 : ℕ) : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 := sum_divisors_inv_sqrt_le_euler (n.factorial / 2) hfac_pos
  -- Bound `∏_{q ∈ (n!/2).primeFactors} (1 - 1/√q)⁻¹ ≤ 4 ^ k` (since every factor is `≤ 4` and `#primes ≤ n` is `≤ k`!)
  have hpf_card : (n.factorial / 2).primeFactors.card ≤ k := by
    have hsub : (n.factorial / 2).primeFactors ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
      intro q hq
      rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqdvd, _⟩
      have hqfac : q ∣ n.factorial := dvd_trans hqdvd (Nat.div_dvd_of_dvd (Nat.prime_two.dvd_factorial.mpr (by omega)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hqp.dvd_factorial.mp hqfac)), hqp⟩
    -- Every prime `q ≤ n` is either `2` or odd `≤ n` (at most `k - 1` odd numbers ≥ 3 up to `n`, plus `2`, total ≤ `k`!)
    have hsub2 : (Finset.range (n + 1)).filter Nat.Prime ⊆
        insert 2 ((Finset.range (k - 1)).image (fun j => 2 * j + 3)) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqlt, hqp⟩
      by_cases hq2 : q = 2
      · subst hq2; exact Finset.mem_insert_self 2 _
      · apply Finset.mem_insert_of_mem
        have hqodd := hqp.odd_of_ne_two hq2
        rcases hqodd with ⟨j, rfl⟩
        have hj1 : 1 ≤ j := by have := hqp.two_le; omega
        have hqle : 2 * j + 1 ≤ n := by
          have := Finset.mem_range.mp hqlt; omega
        have hkdef : k = (n + 1) / 2 := rfl
        exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    calc (n.factorial / 2).primeFactors.card
        ≤ ((Finset.range (n + 1)).filter Nat.Prime).card := Finset.card_le_card hsub
      _ ≤ (insert 2 ((Finset.range (k - 1)).image (fun j => 2 * j + 3))).card := Finset.card_le_card hsub2
      _ ≤ ((Finset.range (k - 1)).image (fun j => 2 * j + 3)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.range (k - 1)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = k := by rw [Finset.card_range]; omega
  have hprod_le : ∏ q ∈ (n.factorial / 2).primeFactors, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ ≤ (4 : ℝ) ^ k := by
    have hfac4 : ∀ q ∈ (n.factorial / 2).primeFactors, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ ≤ 4 := by
      intro q hq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.two_le
      have hsq : (4 / 3 : ℝ) ≤ Real.sqrt (q : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
      have hinv : (Real.sqrt (q : ℝ))⁻¹ ≤ 3 / 4 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) hsq
        norm_num at this; exact this
      have hsub : (1 / 4 : ℝ) ≤ 1 - (Real.sqrt (q : ℝ))⁻¹ := by linarith
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsub
      norm_num at this; exact this
    calc ∏ q ∈ (n.factorial / 2).primeFactors, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹
        ≤ ∏ _q ∈ (n.factorial / 2).primeFactors, (4 : ℝ) :=
          finset_prod_le_prod_nonneg (fun q hq => by
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.two_le
            have : (1 : ℝ) < Real.sqrt (q : ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
            have : (Real.sqrt (q : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
            exact inv_nonneg.mpr (by linarith)) hfac4
      _ = (4 : ℝ) ^ (n.factorial / 2).primeFactors.card := by simp
      _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hpf_card
  -- Pure `ℕ` induction: for `k ≥ 129`, `8 * k^2 * 16^k ≤ k! / 2` (so `4^k / √(k!/2) ≤ 1/(2k) ≤ 1/n`!)
  have hfac_nat : 8 * k ^ 2 * 16 ^ k ≤ k.factorial / 2 := by
    have h2 : 16 * k ^ 2 * 16 ^ k ≤ k.factorial := by
      have h51 : ∀ m : ℕ, 51 ≤ m → 16 * m ^ 2 * 16 ^ m ≤ m.factorial := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ j hj ih =>
          have hstep : 16 * (j + 1) ^ 2 * 16 ^ (j + 1) ≤ (j + 1) * (16 * j ^ 2 * 16 ^ j) := by
            have hpow : 16 ^ (j + 1) = 16 * 16 ^ j := by rw [pow_succ, mul_comm]
            rw [hpow]
            have hpoly : 16 * (j + 1) ^ 2 * 16 ≤ (j + 1) * (16 * j ^ 2) := by
              have : 16 * (j + 1) ≤ j ^ 2 := by nlinarith
              nlinarith
            calc 16 * (j + 1) ^ 2 * (16 * 16 ^ j) = (16 * (j + 1) ^ 2 * 16) * 16 ^ j := by ring
              _ ≤ ((j + 1) * (16 * j ^ 2)) * 16 ^ j := Nat.mul_le_mul_right _ hpoly
              _ = (j + 1) * (16 * j ^ 2 * 16 ^ j) := by ring
          rw [Nat.factorial_succ]
          exact le_trans hstep (Nat.mul_le_mul_left (j + 1) ih)
      exact h51 k (by omega)
    have h2dvd : 2 ∣ k.factorial := Nat.prime_two.dvd_factorial.mpr (by omega)
    have hmul2 : 2 * (k.factorial / 2) = k.factorial := Nat.mul_div_cancel' h2dvd
    have h16 : 16 * k ^ 2 * 16 ^ k = 2 * (8 * k ^ 2 * 16 ^ k) := by ring
    omega
  have hsq_bound : (4 : ℝ) ^ k / Real.sqrt ((k.factorial / 2 : ℕ) : ℝ) ≤ 1 / (n : ℝ) := by
    have hBposR : (0 : ℝ) < ((k.factorial / 2 : ℕ) : ℝ) := by exact_mod_cast hBpos
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hBposR) hnR, one_mul]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ k * (n : ℝ))]
    apply Real.sqrt_le_sqrt
    have hnk : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show n ≤ 2 * k by omega)
    have hsq_eq : ((4 : ℝ) ^ k * (n : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ 2 * (16 : ℝ) ^ k := by
      have h16 : ((4 : ℝ) ^ k) ^ (2 : ℕ) = (16 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith [h16]
    rw [hsq_eq]
    have h1 : (n : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
    have h2 : (n : ℝ) ^ 2 * (16 : ℝ) ^ k ≤ 8 * (k : ℝ) ^ 2 * (16 : ℝ) ^ k := by
      have : (0 : ℝ) ≤ (16 : ℝ) ^ k := by positivity
      nlinarith
    have h3 : (8 * (k : ℝ) ^ 2 * (16 : ℝ) ^ k) ≤ ((k.factorial / 2 : ℕ) : ℝ) := by exact_mod_cast hfac_nat
    linarith
  calc ∑ m ∈ D_prim, ((m : ℝ)⁻¹)
      ≤ (Real.sqrt ((k.factorial / 2 : ℕ) : ℝ))⁻¹ * ∑ d ∈ (n.factorial / 2).divisors, (Real.sqrt (d : ℝ))⁻¹ := h1
    _ ≤ (Real.sqrt ((k.factorial / 2 : ℕ) : ℝ))⁻¹ * (4 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (le_trans h2 hprod_le) (by positivity)
    _ = (4 : ℝ) ^ k / Real.sqrt ((k.factorial / 2 : ℕ) : ℝ) := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ 1 / (n : ℝ) := hsq_bound

/-- **Theorem B1 Analytic Tail (`n ≥ 257`):**
For `257 ≤ p ≤ n < 2 * p`, `p` prime, and `R_prim ≤ 1 / n`:
`Pi_p p * (S_p p + ∑_{k=1}^{n-p} 1/C(n,k) + R_prim + 1 / (p - 1)) < 1`! -/
theorem theoremB1_analytic_tail {n p : ℕ} (hp : p.Prime) (hp257 : 257 ≤ p)
    (hpn : p ≤ n) (hn2p : n < 2 * p) {R_prim : ℝ} (hRp : R_prim ≤ 1 / (n : ℝ)) :
    Pi_p p * (S_p p + (∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹)) + R_prim +
      1 / ((p : ℝ) - 1)) < 1 := by
  have h1 : S_p p + (∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹)) + R_prim +
      1 / ((p : ℝ) - 1) =
      S_p p + ((∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹)) + R_prim) +
      1 / ((p : ℝ) - 1) := by ring
  rw [h1]
  apply analytic_tail_with_extra hp hp257
  have hint := R_int_An_le (by omega) hpn hn2p
  have hrp' : 1 / (n : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (257 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp257
      linarith
    have hpnR : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
    exact div_le_div_of_nonneg_left zero_le_one hp1 (by linarith)
  have hsum4 : 2 / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) ≤ 4 / ((p : ℝ) - 1) := by
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (257 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp257
      linarith
    have : 2 / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) = 3 / ((p : ℝ) - 1) := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hp1.le
  linarith

/-- **Theorem B2 Analytic Tail (`p ≥ 257`, `q ≥ p - 1`):**
For prime `p ≥ 257`, `q ≥ p - 1`, and `R_PSL2q ≤ 1/(q+1) + 2/(q*(q-1)) + 2/(q * √q) + Nat.log 2 q / q^2`:
`Pi_p p * (S_p p + R_PSL2q + 1 / (p - 1)) < 1`! -/
theorem theoremB2_analytic_tail {p q : ℕ} (hp : p.Prime) (hp257 : 257 ≤ p) (hqp : p - 1 ≤ q)
    {R : ℝ} (hR : R ≤ 1 / ((q : ℝ) + 1) + 2 / ((q : ℝ) * ((q : ℝ) - 1)) +
      2 / ((q : ℝ) * Real.sqrt (q : ℝ)) + ((Nat.log 2 q : ℝ)) / ((q : ℝ) ^ 2)) :
    Pi_p p * (S_p p + R + 1 / ((p : ℝ) - 1)) < 1 := by
  apply analytic_tail_with_extra hp hp257
  have hpR : (257 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp257
  have hq256 : (256 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 256 ≤ q by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hp1_le_q : (p : ℝ) - 1 ≤ (q : ℝ) := by
    have : ((p - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hqp
    rwa [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one] at this
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1 : 1 / ((q : ℝ) + 1) ≤ 1 / ((p : ℝ) - 1) :=
    div_le_div_of_nonneg_left zero_le_one hp1_pos (by linarith)
  have h2 : 2 / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 / ((p : ℝ) - 1) := by
    rw [div_le_div_iff₀ (by positivity) hp1_pos]
    nlinarith
  have hsq16 : (16 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have h3 : 2 / ((q : ℝ) * Real.sqrt (q : ℝ)) ≤ 1 / ((p : ℝ) - 1) := by
    rw [div_le_div_iff₀ (by positivity) hp1_pos]
    nlinarith
  have h4 : ((Nat.log 2 q : ℝ)) / ((q : ℝ) ^ 2) ≤ 1 / ((p : ℝ) - 1) := by
    have hlog_le : (Nat.log 2 q : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast le_trans (Nat.lt_two_pow_self.le) (Nat.pow_log_le_self 2 (by omega))
    calc ((Nat.log 2 q : ℝ)) / ((q : ℝ) ^ 2) ≤ (q : ℝ) / ((q : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = 1 / (q : ℝ) := by field_simp [(show (q : ℝ) ≠ 0 by linarith)]
      _ ≤ 1 / ((p : ℝ) - 1) := div_le_div_of_nonneg_left zero_le_one hp1_pos hp1_le_q
  have hsum4 : 1 / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) =
      4 / ((p : ℝ) - 1) := by ring
  linarith

end AnalyticTails

end HerzogSchonheim
