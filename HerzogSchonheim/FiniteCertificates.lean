module

public import HerzogSchonheim.AnalyticBounds

/-!
# Sound Finite Certificates (Zero `native_decide`, Pure Lean 4 Kernel `decide`)

This file closes every finite window left by `AnalyticBounds.lean` using fast, sound pure-`ℕ`
fixed-point checkers (`scale = 10^6`) and fast 14-prime factorization (exact for all `n ≤ 2208`,
since `47^2 = 2209`). Every finite check is proved by pure kernel `decide` (ZERO `native_decide` /
`Lean.ofReduceBool`) with formal soundness proofs connecting back to the exact real-valued
definitions `Pi_p`, `S_p`, `sunDefect`, `maxSub`, and `Nat.totient`.
-/

@[expose] public section

namespace HerzogSchonheim

open scoped BigOperators
open Finset

private lemma sum_toFinset_eq_map_sum {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (l : List α) (f : α → β) (hl : l.Nodup) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hl.1]), List.map_cons, List.sum_cons, ih hl.2]

private lemma prod_toFinset_eq_map_prod {α β : Type*} [DecidableEq α] [CommMonoid β]
    (l : List α) (f : α → β) (hl : l.Nodup) :
    ∏ x ∈ l.toFinset, f x = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.prod_insert (by simp [hl.1]), List.map_cons, List.prod_cons, ih hl.2]

/-- Binary-tree universal checker over `[lo, lo + 2^d)`: recursion depth is only `d`! -/
def allRangePow2 (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => allRangePow2 P d lo && allRangePow2 P d (lo + 2 ^ d)

lemma allRangePow2_sound {P : ℕ → Bool} :
    ∀ d lo : ℕ, allRangePow2 P d lo = true →
      ∀ n, lo ≤ n → n < lo + 2 ^ d → P n = true := by
  intro d
  induction d with
  | zero =>
    intro lo h n hlo hhi
    have hneq : n = lo := by omega
    subst hneq
    exact h
  | succ d ih =>
    intro lo h n hlo hhi
    simp only [allRangePow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hlt : n < lo + 2 ^ d
    · exact ih lo h.1 n hlo hlt
    · exact ih (lo + 2 ^ d) h.2 n (by omega) (by omega)

/-! ### Section 1: Fast Exact Primality & Factorization up to `2208` (`47^2 = 2209`) -/

section FastFactorization

/-- The 14 primes `≤ 43` (sufficient for exact primality & factorization of all `n ≤ 2208`). -/
def smallPrimes14 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

lemma smallPrimes14_prime : ∀ q ∈ smallPrimes14, q.Prime := by decide
lemma smallPrimes14_nodup : smallPrimes14.Nodup := by decide

/-- Fast primality test exact for all `n ≤ 2208`. -/
def fastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes14.all (fun q => decide (n ≤ q) || decide (n % q ≠ 0))

lemma prime_of_no_small_divisor {n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ 2208)
    (hnd : ∀ q ∈ smallPrimes14, ¬ q ∣ n) : n.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hn2, ?_⟩
  intro d hd2 hdn hdvd
  set m := n.minFac
  have hmprime : m.Prime := Nat.minFac_prime (by omega)
  have hmdvd : m ∣ n := Nat.minFac_dvd n
  have hmlt : m < n := lt_of_le_of_lt (Nat.minFac_le_of_dvd hd2 hdvd) hdn
  have hm_sq : m * m ≤ n := by
    have hpos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd (by omega) hmdvd) hmprime.pos
    have hne1 : n / m ≠ 1 := by
      intro h1
      have := Nat.mul_div_cancel' hmdvd
      rw [h1, mul_one] at this; omega
    have hle_div : m ≤ n / m := Nat.minFac_le_of_dvd (by omega) (Nat.div_dvd_of_dvd hmdvd)
    calc m * m ≤ m * (n / m) := Nat.mul_le_mul_left m hle_div
      _ = n := Nat.mul_div_cancel' hmdvd
  have hm46 : m ≤ 46 := by nlinarith
  have hm_mem : m ∈ smallPrimes14 := by
    have h46 : ∀ x ∈ Finset.range 47, x.Prime → x ∈ smallPrimes14 := by decide
    exact h46 m (Finset.mem_range.mpr (by omega)) hmprime
  exact hnd m hm_mem hmdvd

lemma fastPrime_iff {n : ℕ} (hn : n ≤ 2208) : fastPrime n = true ↔ n.Prime := by
  unfold fastPrime
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨hn2, hall⟩
    by_cases hmem : n ∈ smallPrimes14
    · exact smallPrimes14_prime n hmem
    · apply prime_of_no_small_divisor hn2 hn
      intro q hq hdvd
      rcases hall q hq with hle | hmod
      · have hqle : q ≤ n := Nat.le_of_dvd (by omega) hdvd
        have hqn : q = n := by omega
        exact hmem (hqn ▸ hq)
      · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro q hq
    by_cases hnq : n ≤ q
    · exact Or.inl hnq
    · right
      intro hmod
      have hqp := smallPrimes14_prime q hq
      have hqdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have heq := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hqdvd
      omega

/-- Strip all factors of `q` from `n`, returning `(exponent, remainder)` with fuel. -/
def stripPrimeAux : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, n => (0, n)
  | fuel + 1, q, n =>
    if n % q = 0 then
      let r := stripPrimeAux fuel q (n / q)
      (r.1 + 1, r.2)
    else (0, n)

lemma stripPrimeAux_spec (fuel q n : ℕ) (hq : 2 ≤ q) (hn : 0 < n) (hfuel : n ≤ fuel) :
    let r := stripPrimeAux fuel q n
    n = q ^ r.1 * r.2 ∧ 0 < r.2 ∧ ¬ q ∣ r.2 := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
    unfold stripPrimeAux
    split_ifs with hmod
    · have hqdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hqpos : 0 < q := by omega
      have hdiv_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hqdvd) hqpos
      have hdiv_lt : n / q < n := Nat.div_lt_self hn (by omega)
      have hih := ih (n / q) hdiv_pos (by omega)
      dsimp only at hih ⊢
      refine ⟨?_, hih.2.1, hih.2.2⟩
      rw [pow_succ', mul_assoc, ← hih.1, Nat.mul_div_cancel' hqdvd]
    · refine ⟨by simp, hn, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)⟩

/-- Prime-power factorization of any `1 ≤ n ≤ 2208` as a list of `(q, e)` pairs. -/
def factorSmallAux : List ℕ → ℕ → List (ℕ × ℕ)
  | [], n => if 1 < n then [(n, 1)] else []
  | q :: qs, n =>
    if n % q = 0 then
      let r := stripPrimeAux n q n
      (q, r.1) :: factorSmallAux qs r.2
    else factorSmallAux qs n

def factorSmall (n : ℕ) : List (ℕ × ℕ) :=
  factorSmallAux smallPrimes14 n

def factorProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * factorProd rest

def primePowPairs (q : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 1)]
  | e + 1 => (q ^ (e + 1), q ^ e * (q - 1)) :: primePowPairs q e

def expandDivTotients : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(1, 1)]
  | (q, e) :: rest =>
    let sub := expandDivTotients rest
    (primePowPairs q e).flatMap (fun p => sub.map (fun s => (p.1 * s.1, p.2 * s.2)))

lemma primePowPairs_spec {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (∀ p ∈ primePowPairs q e, p.1 ∣ q ^ e ∧ p.2 = Nat.totient p.1) ∧
    (∀ d, d ∣ q ^ e → (d, Nat.totient d) ∈ primePowPairs q e) ∧
    ((primePowPairs q e).map Prod.fst).Nodup := by
  induction e with
  | zero =>
    refine ⟨?_, ?_, by simp [primePowPairs]⟩
    · intro p hp; simp [primePowPairs] at hp; subst hp; simp
    · intro d hd; simp [Nat.dvd_one] at hd; subst hd; simp [primePowPairs]
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3⟩
    unfold primePowPairs
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact ⟨dvd_refl _, (Nat.totient_prime_pow hq (Nat.succ_pos k)).symm⟩
      · rcases h1 p hmem with ⟨hd, ht⟩
        exact ⟨dvd_trans hd (pow_dvd_pow q (Nat.le_succ k)), ht⟩
    · intro d hd
      rcases (Nat.dvd_prime_pow hq).mp hd with ⟨j, hjk, rfl⟩
      simp only [List.mem_cons]
      by_cases hjeq : j = k + 1
      · subst hjeq; left; rw [Nat.totient_prime_pow hq (Nat.succ_pos k)]; simp
      · right; exact h2 (q ^ j) (pow_dvd_pow q (by omega))
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, h3⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
      rcases h1 p hp with ⟨hd, _⟩
      rw [hpeq] at hd
      have hle : q ^ (k + 1) ≤ q ^ k := Nat.le_of_dvd (pow_pos hq.pos k) hd
      have hlt : q ^ k < q ^ (k + 1) := Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self k)
      omega

lemma factorSmallAux_spec (qs : List ℕ) (n : ℕ)
    (hqs_prime : ∀ q ∈ qs, q.Prime) (hqs_nodup : qs.Nodup)
    (hn_pos : 0 < n)
    (hn_rem : ∀ m, m ∣ n → 1 < m → (∀ q ∈ qs, ¬ q ∣ m) → m.Prime) :
    factorProd (factorSmallAux qs n) = n ∧
    (∀ p ∈ factorSmallAux qs n, p.1.Prime ∧ 0 < p.2) ∧
    ((factorSmallAux qs n).map Prod.fst).Nodup ∧
    (∀ p ∈ factorSmallAux qs n, p.1 ∣ n) := by
  induction qs generalizing n with
  | nil =>
    unfold factorSmallAux
    split_ifs with h1
    · refine ⟨by simp [factorProd], ?_, by simp, ?_⟩
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp
        exact ⟨hn_rem n (dvd_refl n) h1 (by simp), Nat.zero_lt_one⟩
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact dvd_refl n
    · have hn1 : n = 1 := by omega
      subst hn1; simp [factorProd]
  | cons q rest ih =>
    rw [List.nodup_cons] at hqs_nodup
    have hqprime : q.Prime := hqs_prime q List.mem_cons_self
    have hrest_prime : ∀ p ∈ rest, p.Prime := fun p hp => hqs_prime p (List.mem_cons_of_mem q hp)
    unfold factorSmallAux
    split_ifs with hmod
    · have hstrip := stripPrimeAux_spec n q n hqprime.two_le hn_pos (le_refl n)
      dsimp only at hstrip
      set r := stripPrimeAux n q n
      have hr1_pos : 0 < r.1 := by
        by_contra h0
        have hr0 : r.1 = 0 := by omega
        rw [hr0, pow_zero, one_mul] at hstrip
        exact hstrip.2.2 (hstrip.1 ▸ Nat.dvd_of_mod_eq_zero hmod)
      have hr2_dvd : r.2 ∣ n := ⟨q ^ r.1, by rw [mul_comm]; exact hstrip.1⟩
      have hih := ih r.2 hrest_prime hqs_nodup.2 hstrip.2.1 (fun m hm_dvd hm1 hnd => by
        apply hn_rem m (dvd_trans hm_dvd hr2_dvd) hm1
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hpr
        · intro hqm; exact hstrip.2.2 (dvd_trans hqm hm_dvd)
        · exact hnd p hpr)
      rcases hih with ⟨hprod, hpr, hnd, hdvd⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [factorProd, hprod]; exact hstrip.1.symm
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact ⟨hqprime, hr1_pos⟩
        · exact hpr p hmem
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hqmem
        rcases List.mem_map.mp hqmem with ⟨p, hp, hpeq⟩
        exact hstrip.2.2 (hpeq ▸ hdvd p hp)
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact Nat.dvd_of_mod_eq_zero hmod
        · exact dvd_trans (hdvd p hmem) hr2_dvd
    · have hqnd : ¬ q ∣ n := fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
      exact ih n hrest_prime hqs_nodup.2 hn_pos (fun m hm_dvd hm1 hnd => by
        apply hn_rem m hm_dvd hm1
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hpr
        · intro hqm; exact hqnd (dvd_trans hqm hm_dvd)
        · exact hnd p hpr)

lemma factorSmall_spec {n : ℕ} (hn_pos : 0 < n) (hn_le : n ≤ 2208) :
    factorProd (factorSmall n) = n ∧
    (∀ p ∈ factorSmall n, p.1.Prime ∧ 0 < p.2) ∧
    ((factorSmall n).map Prod.fst).Nodup := by
  have h := factorSmallAux_spec smallPrimes14 n smallPrimes14_prime smallPrimes14_nodup hn_pos
    (fun m hm_dvd hm1 hnd =>
      prime_of_no_small_divisor hm1 (le_trans (Nat.le_of_dvd hn_pos hm_dvd) hn_le) hnd)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Soundness of `expandDivTotients`: given pairwise-distinct prime powers multiplying to `M > 0`,
`expandDivTotients fac` contains `(d, Nat.totient d)` for EVERY `d ∣ M`, with no duplicate first
coordinates and every entry equal to `(d, Nat.totient d)` for some `d ∣ M`! -/
lemma expandDivTotients_spec (fac : List (ℕ × ℕ))
    (hprime : ∀ p ∈ fac, p.1.Prime ∧ 0 < p.2)
    (hnodup : (fac.map Prod.fst).Nodup) :
    (∀ p ∈ expandDivTotients fac, p.1 ∣ factorProd fac ∧ p.2 = Nat.totient p.1) ∧
    (∀ d, d ∣ factorProd fac → (d, Nat.totient d) ∈ expandDivTotients fac) ∧
    ((expandDivTotients fac).map Prod.fst).Nodup := by
  induction fac with
  | nil =>
    refine ⟨?_, ?_, by simp [expandDivTotients]⟩
    · intro p hp; simp [expandDivTotients] at hp; subst hp; simp [factorProd]
    · intro d hd; simp [factorProd, Nat.dvd_one] at hd; subst hd; simp [expandDivTotients]
  | cons hd rest ih =>
    rcases hd with ⟨q, e⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hqprime : q.Prime := (hprime (q, e) List.mem_cons_self).1
    have hrest_prime : ∀ p ∈ rest, p.1.Prime ∧ 0 < p.2 := fun p hp =>
      hprime p (List.mem_cons_of_mem _ hp)
    rcases ih hrest_prime hnodup.2 with ⟨ih1, ih2, ih3⟩
    rcases primePowPairs_spec hqprime e with ⟨hp1, hp2, hp3⟩
    -- Prove `Nat.Coprime (q ^ e) (factorProd rest)`!
    have hq_ndvd : ¬ q ∣ factorProd rest := by
      have haux : ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.1.Prime ∧ 0 < p.2) →
          q ∉ L.map Prod.fst → ¬ q ∣ factorProd L := by
        intro L hL hqL
        induction L with
        | nil => simp [factorProd]; exact hqprime.ne_one
        | cons x xs ihL =>
          rcases x with ⟨r, f⟩
          simp only [List.map_cons, List.mem_cons, not_or] at hqL
          have hrp : r.Prime := (hL (r, f) List.mem_cons_self).1
          have hxs : ∀ p ∈ xs, p.1.Prime ∧ 0 < p.2 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
          intro hdvd
          simp only [factorProd] at hdvd
          rcases hqprime.dvd_mul.mp hdvd with h1 | h2
          · have hqr : q ∣ r := hqprime.dvd_of_dvd_pow h1
            exact hqL.1 ((Nat.prime_dvd_prime_iff_eq hqprime hrp).mp hqr)
          · exact ihL hxs hqL.2 h2
      exact haux rest hrest_prime hnodup.1
    have hcop : Nat.Coprime (q ^ e) (factorProd rest) :=
      (hqprime.coprime_iff_not_dvd.mpr hq_ndvd).pow_left e
    have hprod_pos : 0 < factorProd rest := by
      have haux : ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.1.Prime ∧ 0 < p.2) → 0 < factorProd L := by
        intro L hL; induction L with
        | nil => simp [factorProd]
        | cons x xs ihL =>
          simp only [factorProd]
          exact Nat.mul_pos (pow_pos (hL x List.mem_cons_self).1.pos _)
            (ihL (fun p hp => hL p (List.mem_cons_of_mem _ hp)))
      exact haux rest hrest_prime
    unfold expandDivTotients
    simp only [factorProd]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_flatMap.mp hx with ⟨p, hp, hmap⟩
      rcases List.mem_map.mp hmap with ⟨s, hs, rfl⟩
      rcases hp1 p hp with ⟨hpdvd, hptot⟩
      rcases ih1 s hs with ⟨hsdvd, hstot⟩
      have hcop_ps : Nat.Coprime p.1 s.1 :=
        hcop.coprime_dvd_left hpdvd |>.coprime_dvd_right hsdvd
      exact ⟨mul_dvd_mul hpdvd hsdvd, by rw [hptot, hstot, ← Nat.totient_mul hcop_ps]⟩
    · intro d hd
      let d₁ := Nat.gcd d (q ^ e)
      let d₂ := Nat.gcd d (factorProd rest)
      have hd₁_dvd : d₁ ∣ q ^ e := Nat.gcd_dvd_right _ _
      have hd₂_dvd : d₂ ∣ factorProd rest := Nat.gcd_dvd_right _ _
      have hd_eq : d₁ * d₂ = d := by
        have := (hcop.gcd_mul d).symm
        rwa [Nat.gcd_eq_left hd] at this
      have hcop_d : Nat.Coprime d₁ d₂ :=
        hcop.coprime_dvd_left hd₁_dvd |>.coprime_dvd_right hd₂_dvd
      rw [List.mem_flatMap]
      refine ⟨(d₁, Nat.totient d₁), hp2 d₁ hd₁_dvd, ?_⟩
      rw [List.mem_map]
      refine ⟨(d₂, Nat.totient d₂), ih2 d₂ hd₂_dvd, ?_⟩
      ext <;> dsimp only
      · exact hd_eq
      · rw [← Nat.totient_mul hcop_d, hd_eq]
    · -- Nodup of first coordinates: `(p₁ * s₁ = p₂ * s₂)` with coprime factors implies `p₁ = p₂ ∧ s₁ = s₂`!
      rw [List.map_flatMap]
      -- Use `List.nodup_flatMap`? Even simpler: prove via `List.Pairwise (· ≠ ·)` or `List.nodup_iff_injective_get`!
      -- Actually `expandDivTotients` maps `(p, s) ↦ p.1 * s.1` over `(primePowPairs q e) ×ˢ (expandDivTotients rest)`.
      -- Let's prove `Nodup` cleanly using `List.nodup_flatMap`!
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro p hp
        rw [List.map_map]
        have hp_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos (hp1 p hp).1 (pow_pos hqprime.pos e)
        have hcomp : (Prod.fst ∘ fun s : ℕ × ℕ => (p.1 * s.1, p.2 * s.2)) =
            (fun x => p.1 * x) ∘ Prod.fst := rfl
        rw [hcomp, ← List.map_map]
        exact ih3.map (fun a b hab => Nat.eq_of_mul_eq_mul_left hp_pos hab)
      · -- Pairwise disjointness across distinct `p₁, p₂ ∈ primePowPairs q e`
        have hpw : (primePowPairs q e).Pairwise (fun a b => a.1 ≠ b.1) := by
          rw [← List.pairwise_map]
          exact hp3
        refine hpw.imp_of_mem (fun {a b} ha hb hne => ?_)
        change List.Disjoint _ _
        rw [List.disjoint_left]
        intro x hxa hxb
        rcases List.mem_map.mp hxa with ⟨y₁, hy₁, rfl⟩
        rcases List.mem_map.mp hy₁ with ⟨s₁, hs₁, rfl⟩
        rcases List.mem_map.mp hxb with ⟨y₂, hy₂, heq⟩
        rcases List.mem_map.mp hy₂ with ⟨s₂, hs₂, rfl⟩
        dsimp only at heq
        have hc1 : Nat.Coprime a.1 s₂.1 :=
          hcop.coprime_dvd_left (hp1 a ha).1 |>.coprime_dvd_right (ih1 s₂ hs₂).1
        have hc2 : Nat.Coprime b.1 s₁.1 :=
          hcop.coprime_dvd_left (hp1 b hb).1 |>.coprime_dvd_right (ih1 s₁ hs₁).1
        have ha_dvd_b : a.1 ∣ b.1 := hc1.dvd_of_dvd_mul_right ⟨s₁.1, heq⟩
        have hb_dvd_a : b.1 ∣ a.1 := hc2.dvd_of_dvd_mul_right ⟨s₂.1, heq.symm⟩
        exact hne (Nat.dvd_antisymm ha_dvd_b hb_dvd_a)

/-- Exact sum equivalence: for `1 ≤ M ≤ 2208` and any `X`, the sum of `p.2` over
`(expandDivTotients (factorSmall M)).filter (·.1 ≤ X)` equals `∑ d ∈ M.divisors.filter (· ≤ X), φ(d)`. -/
lemma sum_expandDivTotients_filter_eq {M : ℕ} (hM_pos : 0 < M) (hM_le : M ≤ 2208) (X : ℕ) :
    ((expandDivTotients (factorSmall M)).filter (fun p => decide (p.1 ≤ X))).foldl
      (fun acc p => acc + p.2) 0 =
    ∑ d ∈ M.divisors.filter (· ≤ X), Nat.totient d := by
  have hfold : ∀ (L : List (ℕ × ℕ)) (init : ℕ),
      L.foldl (fun acc p => acc + p.2) init = init + (L.map Prod.snd).sum := by
    intro L; induction L with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp [ih, add_assoc]
  rw [hfold, zero_add]
  rcases factorSmall_spec hM_pos hM_le with ⟨hprod, hpr, hnd⟩
  rcases expandDivTotients_spec (factorSmall M) hpr hnd with ⟨h1, h2, h3⟩
  rw [hprod] at h1 h2
  set L := (expandDivTotients (factorSmall M)).filter (fun p => decide (p.1 ≤ X))
  have hL_nodup_fst : (L.map Prod.fst).Nodup := by
    have hsub : L.Sublist (expandDivTotients (factorSmall M)) := List.filter_sublist
    exact h3.sublist (hsub.map Prod.fst)
  have hL_map : L.map Prod.snd = (L.map Prod.fst).map Nat.totient := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    exact (h1 p (List.mem_of_mem_filter hp)).2
  rw [hL_map, ← sum_toFinset_eq_map_sum _ Nat.totient hL_nodup_fst]
  congr 1
  ext d
  simp only [List.mem_toFinset, List.mem_map, L, List.mem_filter, decide_eq_true_eq,
    Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨p, ⟨hp, hple⟩, rfl⟩
    exact ⟨⟨(h1 p hp).1, hM_pos.ne'⟩, hple⟩
  · rintro ⟨⟨hddvd, _⟩, hdle⟩
    exact ⟨(d, Nat.totient d), ⟨h2 d hddvd, hdle⟩, rfl⟩

/-- Fast pure-`ℕ` sound checker for `maxSub M ≤ num / den` (`1 ≤ M ≤ 2208`). -/
def checkMaxSub (M num den : ℕ) : Bool :=
  let L := expandDivTotients (factorSmall M)
  L.all (fun p =>
    let s := (L.filter (fun q => decide (q.1 ≤ p.1))).foldl (fun acc q => acc + q.2) 0
    decide (s * den ≤ num * p.1))

lemma maxSub_le_of_checkMaxSub {M num den : ℕ} (hM_pos : 0 < M) (hM_le : M ≤ 2208)
    (hden : 0 < den) (hchk : checkMaxSub M num den = true) :
    maxSub M ≤ (num : ℚ) / (den : ℚ) := by
  unfold checkMaxSub at hchk
  simp only [List.all_eq_true, decide_eq_true_eq] at hchk
  rcases factorSmall_spec hM_pos hM_le with ⟨hprod, hpr, hnd⟩
  rcases expandDivTotients_spec (factorSmall M) hpr hnd with ⟨_, h2, _⟩
  rw [hprod] at h2
  have hne : M.divisors.Nonempty := ⟨1, Nat.mem_divisors.mpr ⟨one_dvd M, hM_pos.ne'⟩⟩
  unfold maxSub
  split_ifs with hne'
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨X, hXdiv, rfl⟩
  have hXdvd : X ∣ M := (Nat.mem_divisors.mp hXdiv).1
  have hXpos : 0 < X := Nat.pos_of_dvd_of_pos hXdvd hM_pos
  have hmem : (X, Nat.totient X) ∈ expandDivTotients (factorSmall M) := h2 X hXdvd
  have hineq := hchk (X, Nat.totient X) hmem
  rw [sum_expandDivTotients_filter_eq hM_pos hM_le X] at hineq
  rw [div_le_div_iff₀ (by exact_mod_cast hXpos) (by exact_mod_cast hden)]
  exact_mod_cast hineq

/-- Deduplicate a list of `(d, φ(d))` pairs by first coordinate `d`. -/
def dedupFst : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps =>
    let rest := dedupFst ps
    if rest.any (fun q => decide (q.1 = p.1)) then rest else p :: rest

lemma dedupFst_spec (L : List (ℕ × ℕ)) (hL : ∀ p ∈ L, p.2 = Nat.totient p.1) :
    ((dedupFst L).map Prod.fst).Nodup ∧
    (∀ p ∈ dedupFst L, p ∈ L) ∧
    (∀ p ∈ L, p.1 ∈ (dedupFst L).map Prod.fst) := by
  induction L with
  | nil => simp [dedupFst]
  | cons p ps ih =>
    rcases ih (fun q hq => hL q (List.mem_cons_of_mem p hq)) with ⟨hnd, hsub, hcov⟩
    unfold dedupFst
    dsimp only
    split_ifs with hany
    · refine ⟨hnd, fun q hq => List.mem_cons_of_mem p (hsub q hq), ?_⟩
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hqps
      · simp only [List.any_eq_true, decide_eq_true_eq] at hany
        rcases hany with ⟨r, hr, hreq⟩
        exact List.mem_map.mpr ⟨r, hr, hreq⟩
      · exact hcov q hqps
    · simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at hany
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨r, hr, hreq⟩
        exact hany r hr hreq
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hqrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem p (hsub q hqrest)
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hqps
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem p.1 (hcov q hqps)

/-- Precomputed `(d, φ(d))` list for `excDivs = divisors 24 ∪ divisors 60`. -/
def excDivPairs : List (ℕ × ℕ) :=
  [(1, 1), (2, 1), (3, 2), (4, 2), (5, 4), (6, 2), (8, 4),
   (10, 4), (12, 4), (15, 8), (20, 8), (24, 8), (30, 8), (60, 16)]

lemma excDivPairs_spec :
    (∀ p ∈ excDivPairs, p.1 ∈ excDivs ∧ p.2 = Nat.totient p.1) ∧
    (∀ d ∈ excDivs, (d, Nat.totient d) ∈ excDivPairs) := by decide

/-- Fast pure-`ℕ` sound 1-coset checker for ALL Dickson proper subgroup orders of `PSL₂(r)`
(`31 ≤ r ≤ 600`): checks `(∑_{d ∈ ords(r), d ≤ X} φ(d)) * den ≤ num * X` for every `X ∈ ords(r)`. -/
def dicksonDivPairs (r : ℕ) : List (ℕ × ℕ) :=
  let L1 := expandDivTotients (factorSmall (r - 1))
  let L2 := expandDivTotients (factorSmall (r + 1))
  let Lh := (expandDivTotients (factorSmall ((r - 1) / 2))).map (fun p => (r * p.1, (r - 1) * p.2))
  dedupFst (L1 ++ L2 ++ excDivPairs ++ Lh)

def checkDickson1c (r num den : ℕ) : Bool :=
  let L := dicksonDivPairs r
  L.all (fun p =>
    let s := (L.filter (fun q => decide (q.1 ≤ p.1))).foldl (fun acc q => acc + q.2) 0
    decide (s * den ≤ num * p.1))

def dicksonSmallPairs (r : ℕ) : List (ℕ × ℕ) :=
  let cardT := r * (r ^ 2 - 1) / 2
  (dicksonDivPairs r).filter (fun p => decide (p.1 ∣ cardT))

def checkDickson2c (r num den : ℕ) : Bool :=
  let L := dicksonSmallPairs r
  L.all (fun a => L.all (fun b =>
    if decide (a.1 < b.1) && !decide (a.1 ∣ b.1) then
      let s := (L.filter (fun d => decide (d.1 ≤ a.1) || decide (d.1 ∣ b.1))).foldl (fun acc d => acc + d.2) 0
      decide (s * den ≤ num * (a.1 + b.1 - Nat.gcd a.1 b.1))
    else true))

private lemma dicksonDivPairs_spec {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) (hr600 : r ≤ 600) :
    let ords : Finset ℕ :=
      (r * (r - 1) / 2).divisors ∪ (r - 1).divisors ∪ (r + 1).divisors ∪ excDivs
    ((dicksonDivPairs r).map Prod.fst).Nodup ∧
    (∀ p ∈ dicksonDivPairs r, p.1 ∈ ords ∧ p.2 = Nat.totient p.1) ∧
    (∀ d ∈ ords, d ∈ (dicksonDivPairs r).map Prod.fst) := by
  intro ords
  have hrm1_pos : 0 < r - 1 := by omega
  have hrp1_pos : 0 < r + 1 := by omega
  have hhalf_pos : 0 < (r - 1) / 2 := by omega
  have h2m1 : 2 ∣ r - 1 := by
    rcases hr.odd_of_ne_two (by omega) with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hborel_eq : r * (r - 1) / 2 = r * ((r - 1) / 2) := Nat.mul_div_assoc r h2m1
  have hr_half_pos : 0 < r * (r - 1) / 2 := by rw [hborel_eq]; exact Nat.mul_pos hr.pos hhalf_pos
  have hcop_r : Nat.Coprime r ((r - 1) / 2) := by
    apply hr.coprime_iff_not_dvd.mpr
    intro hdvd
    have hle : r ≤ r - 1 := Nat.le_of_dvd hrm1_pos (dvd_trans hdvd (Nat.div_dvd_of_dvd h2m1))
    omega
  rcases factorSmall_spec hrm1_pos (by omega) with ⟨hp1, hpr1, hnd1⟩
  rcases factorSmall_spec hrp1_pos (by omega) with ⟨hp2, hpr2, hnd2⟩
  rcases factorSmall_spec hhalf_pos (by omega) with ⟨hph, hprh, hndh⟩
  rcases expandDivTotients_spec (factorSmall (r - 1)) hpr1 hnd1 with ⟨he1_1, he1_2, _⟩
  rcases expandDivTotients_spec (factorSmall (r + 1)) hpr2 hnd2 with ⟨he2_1, he2_2, _⟩
  rcases expandDivTotients_spec (factorSmall ((r - 1) / 2)) hprh hndh with ⟨heh_1, heh_2, _⟩
  rw [hp1] at he1_1 he1_2
  rw [hp2] at he2_1 he2_2
  rw [hph] at heh_1 heh_2
  let raw := expandDivTotients (factorSmall (r - 1)) ++
             expandDivTotients (factorSmall (r + 1)) ++
             excDivPairs ++
             (expandDivTotients (factorSmall ((r - 1) / 2))).map (fun p => (r * p.1, (r - 1) * p.2))
  have hraw_tot : ∀ p ∈ raw, p.1 ∈ ords ∧ p.2 = Nat.totient p.1 := by
    intro p hp
    simp only [raw, List.mem_append, List.mem_map] at hp
    rcases hp with ((h | h) | h) | ⟨q, hq, rfl⟩
    · rcases he1_1 p h with ⟨hd, ht⟩
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Nat.mem_divisors.mpr ⟨hd, hrm1_pos.ne'⟩))), ht⟩
    · rcases he2_1 p h with ⟨hd, ht⟩
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (Nat.mem_divisors.mpr ⟨hd, hrp1_pos.ne'⟩)), ht⟩
    · rcases excDivPairs_spec.1 p h with ⟨he, ht⟩
      exact ⟨Finset.mem_union_right _ he, ht⟩
    · rcases heh_1 q hq with ⟨hd, ht⟩
      have hcop_rq : Nat.Coprime r q.1 := hcop_r.coprime_dvd_right hd
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_divisors.mpr ⟨hborel_eq ▸ mul_dvd_mul_left r hd, hr_half_pos.ne'⟩))), ?_⟩
      rw [Nat.totient_mul hcop_rq, Nat.totient_prime hr, ht]
  have hraw_cov : ∀ d ∈ ords, (d, Nat.totient d) ∈ raw := by
    intro d hd
    simp only [ords, Finset.mem_union] at hd
    simp only [raw, List.mem_append, List.mem_map]
    rcases hd with ((h1' | h2') | h3') | h4'
    · have hddvd : d ∣ r * ((r - 1) / 2) := hborel_eq ▸ (Nat.mem_divisors.mp h1').1
      by_cases hrd : r ∣ d
      · rcases hrd with ⟨d', rfl⟩
        have hd'dvd : d' ∣ (r - 1) / 2 := (Nat.mul_dvd_mul_iff_left hr.pos).mp hddvd
        right
        refine ⟨(d', Nat.totient d'), heh_2 d' hd'dvd, ?_⟩
        have hcop_d' : Nat.Coprime r d' := hcop_r.coprime_dvd_right hd'dvd
        ext <;> dsimp only
        rw [Nat.totient_mul hcop_d', Nat.totient_prime hr]
      · have hd_half : d ∣ (r - 1) / 2 := (hr.coprime_iff_not_dvd.mpr hrd).symm.dvd_of_dvd_mul_left hddvd
        left; left; left; exact he1_2 d (dvd_trans hd_half (Nat.div_dvd_of_dvd h2m1))
    · left; left; left; exact he1_2 d (Nat.mem_divisors.mp h2').1
    · left; left; right; exact he2_2 d (Nat.mem_divisors.mp h3').1
    · left; right; exact excDivPairs_spec.2 d h4'
  rcases dedupFst_spec raw (fun p hp => (hraw_tot p hp).2) with ⟨hLnd, hLsub, hLcov⟩
  exact ⟨hLnd, fun p hp => hraw_tot p (hLsub p hp), fun d hd => hLcov (d, Nat.totient d) (hraw_cov d hd)⟩

lemma sunDefect_le_of_checkDickson1c {T : Type*} [Group T] [Fintype T] {r num den : ℕ}
    (hr : r.Prime) (hr31 : 31 ≤ r) (hr600 : r ≤ 600) (hden : 0 < den) (h1 : den ≤ num)
    (hD : HasDicksonOrders T r) (hchk : checkDickson1c r num den = true) :
    sunDefect T ≤ (num : ℚ) / (den : ℚ) := by
  classical
  have hrm1_pos : 0 < r - 1 := by omega
  have hrp1_pos : 0 < r + 1 := by omega
  have hhalf_pos : 0 < (r - 1) / 2 := by omega
  have h2m1 : 2 ∣ r - 1 := by
    rcases hr.odd_of_ne_two (by omega) with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hborel_eq : r * (r - 1) / 2 = r * ((r - 1) / 2) := Nat.mul_div_assoc r h2m1
  have hr_half_pos : 0 < r * (r - 1) / 2 := by rw [hborel_eq]; exact Nat.mul_pos hr.pos hhalf_pos
  let ords : Finset ℕ :=
    (r * (r - 1) / 2).divisors ∪ (r - 1).divisors ∪ (r + 1).divisors ∪ excDivs
  have hords : ∀ H : Subgroup T, H ≠ ⊤ → Nat.card H ∈ ords := by
    intro H hH
    rcases hD.2 H hH with h1' | h2' | h3' | h4' | h5' | h6'
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_divisors.mpr ⟨h1', hr_half_pos.ne'⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Nat.mem_divisors.mpr ⟨h2', hrm1_pos.ne'⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Nat.mem_divisors.mpr ⟨h3', hrp1_pos.ne'⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Nat.mem_divisors.mpr ⟨dvd_trans h4' (by norm_num), by norm_num⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨h5', by norm_num⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Nat.mem_divisors.mpr ⟨h6', by norm_num⟩))
  have hclosed : ∀ a ∈ ords, ∀ d, d ∣ a → d ∈ ords := by
    intro a ha d hda
    simp only [ords, excDivs, Finset.mem_union, Nat.mem_divisors] at ha ⊢
    rcases ha with (((⟨h, hn⟩ | ⟨h, hn⟩) | ⟨h, hn⟩) | (⟨h, hn⟩ | ⟨h, hn⟩))
    · left; left; left; exact ⟨dvd_trans hda h, hn⟩
    · left; left; right; exact ⟨dvd_trans hda h, hn⟩
    · left; right; exact ⟨dvd_trans hda h, hn⟩
    · right; left; exact ⟨dvd_trans hda h, hn⟩
    · right; right; exact ⟨dvd_trans hda h, hn⟩
  rcases dicksonDivPairs_spec hr (by omega) hr600 with ⟨hLnd, hLtot, hLcov⟩
  set L := dicksonDivPairs r
  have hδ1 : (1 : ℚ) ≤ (num : ℚ) / (den : ℚ) := (one_le_div (by exact_mod_cast hden)).mpr (by exact_mod_cast h1)
  apply sunDefect_le_oneCoset ords hords hδ1
  intro X hX
  have hbi : (ords.filter (· ≤ X)).biUnion Nat.divisors ⊆ ords.filter (· ≤ X) := by
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨a, ha, hda⟩
    rcases Finset.mem_filter.mp ha with ⟨haords, hale⟩
    have hd_dvd : d ∣ a := (Nat.mem_divisors.mp hda).1
    have hapos : 0 < a := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hda).2
    exact Finset.mem_filter.mpr ⟨hclosed a haords d hd_dvd, le_trans (Nat.le_of_dvd hapos hd_dvd) hale⟩
  have hLHS_le : sunOrderSum (ords.filter (· ≤ X)) ≤ ∑ d ∈ ords.filter (· ≤ X), Nat.totient d :=
    Finset.sum_le_sum_of_subset hbi
  rcases List.mem_map.mp (hLcov X hX) with ⟨pX, hpXL, hpX1⟩
  unfold checkDickson1c at hchk
  simp only [List.all_eq_true, decide_eq_true_eq] at hchk
  have hchkX := hchk pX hpXL
  rw [hpX1] at hchkX
  have hfold : ∀ (M : List (ℕ × ℕ)) (init : ℕ),
      M.foldl (fun acc p => acc + p.2) init = init + (M.map Prod.snd).sum := by
    intro M; induction M with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp [ih, add_assoc]
  rw [hfold, zero_add] at hchkX
  set Lf := L.filter (fun q => decide (q.1 ≤ X))
  have hLf_nd : (Lf.map Prod.fst).Nodup := hLnd.sublist (List.filter_sublist.map Prod.fst)
  have hLf_map : Lf.map Prod.snd = (Lf.map Prod.fst).map Nat.totient := by
    rw [List.map_map]
    apply List.map_congr_left
    intro q hq
    exact (hLtot q (List.mem_of_mem_filter hq)).2
  rw [hLf_map, ← sum_toFinset_eq_map_sum _ Nat.totient hLf_nd] at hchkX
  have hset_eq : (Lf.map Prod.fst).toFinset = ords.filter (· ≤ X) := by
    ext d
    simp only [List.mem_toFinset, List.mem_map, Lf, List.mem_filter, decide_eq_true_eq,
      Finset.mem_filter]
    constructor
    · rintro ⟨q, ⟨hqL, hqle⟩, rfl⟩
      exact ⟨(hLtot q hqL).1, hqle⟩
    · rintro ⟨hdords, hdle⟩
      rcases List.mem_map.mp (hLcov d hdords) with ⟨q, hqL, hq1⟩
      exact ⟨q, ⟨hqL, hq1.symm ▸ hdle⟩, hq1⟩
  rw [hset_eq] at hchkX
  have hnat : sunOrderSum (ords.filter (· ≤ X)) * den ≤ num * X :=
    le_trans (Nat.mul_le_mul_right den hLHS_le) hchkX
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hden)]
  exact_mod_cast hnat

end FastFactorization

/-! ### Section 2: Fixed-Point `10^6` Checkers for `Pi_p`, `S_p`, Menon, and Case 1 -/

section FixedPointMenon

def fpScale : ℕ := 1000000

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma le_ceilDiv_mul {a b : ℕ} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hcomm : ((a + b - 1) / b) * b = b * ((a + b - 1) / b) := mul_comm _ _
  omega

lemma div_le_ceilDiv_real {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  exact_mod_cast le_ceilDiv_mul hb

lemma div_le_ceilDiv_rat {a b : ℕ} (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (ceilDiv a b : ℚ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbQ]
  exact_mod_cast le_ceilDiv_mul hb

/-- Sound lower bound on `orderOf (q : ZMod p)` capped at `cap`. -/
def ordCapAux (q p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, k => k
  | fuel + 1, cur, k =>
    let nxt := (cur * q) % p
    if nxt = 1 then k else ordCapAux q p fuel nxt (k + 1)

def ordCap (q p cap : ℕ) : ℕ :=
  if cap ≤ 1 then 1 else ordCapAux q p (cap - 1) 1 1

lemma ordCapAux_le_orderOf {q p : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    ∀ fuel k : ℕ, 1 ≤ k →
      (∀ j, 1 ≤ j → j < k → (q ^ j) % p ≠ 1) →
      ordCapAux q p fuel (q ^ (k - 1) % p) k ≤ orderOf (q : ZMod p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk hno
    unfold ordCapAux
    by_contra hlt
    push Not at hlt
    have hpos := orderOf_prime_pos hp hq hqp
    have hpow : ((q ^ orderOf (q : ZMod p) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast; exact pow_orderOf_eq_one _
    have hmod : q ^ orderOf (q : ZMod p) % p = 1 := by
      have hv := congrArg ZMod.val hpow
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp.one_lt] at hv
      exact hv
    exact hno (orderOf (q : ZMod p)) hpos hlt hmod
  | succ f ih =>
    intro k hk hno
    unfold ordCapAux
    dsimp only
    have hnxt : (q ^ (k - 1) % p * q) % p = q ^ k % p := by
      rw [Nat.mod_mul_mod, ← pow_succ, Nat.sub_add_cancel hk]
    rw [hnxt]
    split_ifs with h1
    · by_contra hlt
      push Not at hlt
      have hpos := orderOf_prime_pos hp hq hqp
      have hpow : ((q ^ orderOf (q : ZMod p) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        push_cast; exact pow_orderOf_eq_one _
      have hmod : q ^ orderOf (q : ZMod p) % p = 1 := by
        have hv := congrArg ZMod.val hpow
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp.one_lt] at hv
        exact hv
      exact hno (orderOf (q : ZMod p)) hpos hlt hmod
    · have hk1 : k + 1 - 1 = k := by omega
      rw [← hk1]
      apply ih (k + 1) (by omega)
      intro j hj1 hjk
      by_cases hjeq : j = k
      · subst hjeq; exact h1
      · exact hno j hj1 (by omega)

lemma ordCap_le_orderOf {q p cap : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    ordCap q p cap ≤ orderOf (q : ZMod p) := by
  unfold ordCap
  split_ifs with h1
  · exact orderOf_prime_pos hp hq hqp
  · have h := ordCapAux_le_orderOf hp hq hqp (cap - 1) 1 (le_refl 1) (fun j hj1 hlt => by omega)
    simpa [Nat.mod_eq_of_lt hp.one_lt] using h

/-- Binary-tree list of primes in `[lo, lo + 2^d)` (recursion depth = `d ≤ 12`). -/
def primesRangePow2 : ℕ → ℕ → List ℕ
  | 0, lo => if fastPrime lo then [lo] else []
  | d + 1, lo => primesRangePow2 d lo ++ primesRangePow2 d (lo + 2 ^ d)

lemma mem_primesRangePow2_iff :
    ∀ d lo q : ℕ, q ∈ primesRangePow2 d lo ↔ lo ≤ q ∧ q < lo + 2 ^ d ∧ fastPrime q = true := by
  intro d
  induction d with
  | zero =>
    intro lo q
    unfold primesRangePow2
    split_ifs with h
    · simp only [List.mem_singleton, pow_zero]
      constructor
      · rintro rfl; exact ⟨le_refl _, by omega, h⟩
      · rintro ⟨h1, h2, _⟩; omega
    · simp only [List.not_mem_nil, false_iff, pow_zero]
      rintro ⟨h1, h2, h3⟩
      have hq : q = lo := by omega
      subst hq; exact h h3
  | succ d ih =>
    intro lo q
    simp only [primesRangePow2, List.mem_append, ih]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hlt : q < lo + 2 ^ d
      · exact Or.inl ⟨h1, hlt, h3⟩
      · exact Or.inr ⟨by omega, by omega, h3⟩

lemma primesRangePow2_nodup : ∀ d lo : ℕ, (primesRangePow2 d lo).Nodup := by
  intro d
  induction d with
  | zero =>
    intro lo; unfold primesRangePow2; split_ifs <;> simp
  | succ d ih =>
    intro lo
    simp only [primesRangePow2, List.nodup_append]
    refine ⟨ih lo, ih (lo + 2 ^ d), ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := ((mem_primesRangePow2_iff d lo a).mp ha).2.1
    have h2 := ((mem_primesRangePow2_iff d (lo + 2 ^ d) a).mp hb).1
    omega

/-- List of all primes `< N` generated by `fastPrime` via depth-`≤ 12` binary tree. -/
def primesUpTo (N : ℕ) : List ℕ :=
  let d := if N ≤ 64 then 6 else if N ≤ 128 then 7 else if N ≤ 256 then 8 else if N ≤ 512 then 9 else 12
  (primesRangePow2 d 0).filter (fun q => decide (q < N))

lemma mem_primesUpTo_iff {N q : ℕ} (hN : N ≤ 2209) :
    q ∈ primesUpTo N ↔ q < N ∧ q.Prime := by
  unfold primesUpTo
  dsimp only
  have hNd : N ≤ 2 ^ (if N ≤ 64 then 6 else if N ≤ 128 then 7 else if N ≤ 256 then 8 else if N ≤ 512 then 9 else 12) := by
    split_ifs <;> omega
  simp only [List.mem_filter, mem_primesRangePow2_iff, decide_eq_true_eq, Nat.zero_le, true_and, zero_add]
  constructor
  · rintro ⟨⟨_, hfp⟩, hlt⟩
    exact ⟨hlt, (fastPrime_iff (by omega)).mp hfp⟩
  · rintro ⟨hlt, hqp⟩
    exact ⟨⟨lt_of_lt_of_le hlt hNd, (fastPrime_iff (by omega)).mpr hqp⟩, hlt⟩

lemma primesUpTo_nodup (N : ℕ) : (primesUpTo N).Nodup :=
  List.Nodup.filter _ (primesRangePow2_nodup _ 0)

/-- Fixed-point upper bound for `Pi_p p` (scaled by `10^6`). -/
def piScaled (p : ℕ) : ℕ :=
  (primesUpTo p).foldl (fun acc q => ceilDiv (acc * q) (q - 1)) fpScale

lemma Pi_p_le_piScaled {p : ℕ} (hp : p ≤ 2209) :
    Pi_p p ≤ (piScaled p : ℝ) / (fpScale : ℝ) := by
  have haux : ∀ (L : List ℕ) (init : ℕ) (x : ℝ),
      (∀ q ∈ L, 2 ≤ q) → 0 ≤ x → x ≤ (init : ℝ) / (fpScale : ℝ) →
      x * (L.map (fun (q : ℕ) => (q : ℝ) / ((q : ℝ) - 1))).prod ≤
        ((L.foldl (fun (acc q : ℕ) => ceilDiv (acc * q) (q - 1)) init : ℕ) : ℝ) / (fpScale : ℝ) := by
    intro L
    induction L with
    | nil => intro init x _ _ hx; simpa using hx
    | cons q qs ih =>
      intro init x hq2 hxnn hx
      have hqge2 : 2 ≤ q := hq2 q List.mem_cons_self
      have hq1pos : 0 < q - 1 := by omega
      have hfac_nn : (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 1) := by
        have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqge2
        have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        positivity
      have hstep : x * ((q : ℝ) / ((q : ℝ) - 1)) ≤
          (ceilDiv (init * q) (q - 1) : ℝ) / (fpScale : ℝ) := by
        have h1 : x * ((q : ℝ) / ((q : ℝ) - 1)) ≤
            ((init : ℝ) / (fpScale : ℝ)) * ((q : ℝ) / ((q : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hx hfac_nn
        have h2 : ((init : ℝ) / (fpScale : ℝ)) * ((q : ℝ) / ((q : ℝ) - 1)) =
            (((init * q : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ)) / (fpScale : ℝ) := by
          push_cast [Nat.cast_sub (show 1 ≤ q by omega)]
          ring
        have h3 : (((init * q : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ)) ≤
            (ceilDiv (init * q) (q - 1) : ℝ) := div_le_ceilDiv_real hq1pos
        rw [h2] at h1
        exact le_trans h1 (div_le_div_of_nonneg_right h3 (by positivity))
      simp only [List.map_cons, List.prod_cons, List.foldl_cons]
      rw [← mul_assoc]
      exact ih (ceilDiv (init * q) (q - 1)) (x * ((q : ℝ) / ((q : ℝ) - 1)))
        (fun r hr => hq2 r (List.mem_cons_of_mem q hr))
        (mul_nonneg hxnn hfac_nn) hstep
  have hprod_eq : Pi_p p = ((primesUpTo p).map (fun (q : ℕ) => (q : ℝ) / ((q : ℝ) - 1))).prod := by
    unfold Pi_p eulerProd
    rw [← prod_toFinset_eq_map_prod (primesUpTo p) (fun (q : ℕ) => (q : ℝ) / ((q : ℝ) - 1)) (primesUpTo_nodup p)]
    congr 1
    ext q
    simp only [List.mem_toFinset, mem_primesUpTo_iff hp, Finset.mem_filter, Finset.mem_range]
  rw [hprod_eq, ← one_mul ((primesUpTo p).map (fun (q : ℕ) => (q : ℝ) / ((q : ℝ) - 1))).prod]
  exact haux (primesUpTo p) fpScale 1
    (fun q hq => ((mem_primesUpTo_iff hp).mp hq).2.two_le)
    zero_le_one (by norm_num [fpScale])

/-- Fixed-point upper bound for `S_p p` (scaled by `10^6`) using `ordCap q p 12` for `q ≤ 13`
and `max (2*p+1) (q^3)` for `q ≥ 17`. -/
def sTermLB (p q : ℕ) : ℕ :=
  let base := if q = 2 then p + 1 else 2 * p + 1
  let f := if q ≤ 13 then ordCap q p 12 else 3
  max base (q ^ f)

def sScaled (p : ℕ) : ℕ :=
  (primesUpTo p).foldl (fun acc q => acc + ceilDiv fpScale (sTermLB p q)) 0

lemma S_p_le_sScaled {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp_le : p ≤ 2209) :
    S_p p ≤ (sScaled p : ℝ) / (fpScale : ℝ) := by
  have hfold : ∀ (L : List ℕ) (init : ℕ),
      L.foldl (fun acc q => acc + ceilDiv fpScale (sTermLB p q)) init =
      init + (L.map (fun q => ceilDiv fpScale (sTermLB p q))).sum := by
    intro L; induction L with
    | nil => intro init; simp
    | cons q qs ih => intro init; simp [ih, add_assoc]
  unfold sScaled
  rw [hfold, zero_add]
  have hsum_eq : S_p p = ∑ q ∈ (primesUpTo p).toFinset, ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹ := by
    unfold S_p
    congr 1
    ext q
    simp only [List.mem_toFinset, mem_primesUpTo_iff hp_le, Finset.mem_filter, Finset.mem_range]
  rw [hsum_eq, ← sum_toFinset_eq_map_sum (primesUpTo p) (fun q => ceilDiv fpScale (sTermLB p q)) (primesUpTo_nodup p)]
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro q hq
  rcases (mem_primesUpTo_iff hp_le).mp (List.mem_toFinset.mp hq) with ⟨hqp, hqprime⟩
  have hlb_le : sTermLB p q ≤ q ^ orderOf (q : ZMod p) := by
    unfold sTermLB
    apply max_le
    · split_ifs with hq2
      · subst hq2; exact two_pow_order_ge hp hp5
      · have hq3 : 3 ≤ q := by have := hqprime.two_le; omega
        exact odd_prime_pow_order_ge hp hp5 hqprime hq3 hqp
    · apply Nat.pow_le_pow_right hqprime.pos
      split_ifs
      · exact ordCap_le_orderOf hp hqprime hqp
      · exact orderOf_prime_ge_three hp hp5 hqprime hqp
  have hlb_pos : 0 < sTermLB p q := by
    unfold sTermLB; apply lt_of_lt_of_le _ (le_max_left _ _)
    split_ifs <;> omega
  have h1 : ((q : ℝ) ^ orderOf (q : ZMod p))⁻¹ ≤ (sTermLB p q : ℝ)⁻¹ :=
    inv_anti₀ (by exact_mod_cast hlb_pos) (by exact_mod_cast hlb_le)
  have h2 : (sTermLB p q : ℝ)⁻¹ = ((fpScale : ℝ) / (sTermLB p q : ℝ)) / (fpScale : ℝ) := by
    field_simp [show (fpScale : ℝ) ≠ 0 by norm_num [fpScale]]
  have h3 : (fpScale : ℝ) / (sTermLB p q : ℝ) ≤ (ceilDiv fpScale (sTermLB p q) : ℝ) :=
    div_le_ceilDiv_real hlb_pos
  rw [h2] at h1
  exact le_trans h1 (div_le_div_of_nonneg_right h3 (by norm_num [fpScale]))

/-- Helper lemma: fixed-point product inequality transfers directly to `Pi_p p * (S_p p + extra + 1/(p-1))`. -/
lemma prod_lt_of_scaled {p extraS boundNum boundDen : ℕ} {extra : ℝ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hp_le : p ≤ 2209) (hden : 0 < boundDen)
    (hextra : extra ≤ (extraS : ℝ) / (fpScale : ℝ))
    (hchk : piScaled p * (sScaled p + extraS + ceilDiv fpScale (p - 1)) * boundDen <
      boundNum * fpScale * fpScale) :
    Pi_p p * (S_p p + extra + 1 / ((p : ℝ) - 1)) < (boundNum : ℝ) / (boundDen : ℝ) := by
  have hPi_le := Pi_p_le_piScaled hp_le
  have hS_le := S_p_le_sScaled hp hp5 hp_le
  have hPi_nn : 0 ≤ Pi_p p := by
    unfold Pi_p eulerProd
    exact Finset.prod_nonneg (fun q hq => by
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
      have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity)
  have hinv_le : 1 / ((p : ℝ) - 1) ≤ (ceilDiv fpScale (p - 1) : ℝ) / (fpScale : ℝ) := by
    have h1 : 1 / ((p : ℝ) - 1) = ((fpScale : ℝ) / ((p - 1 : ℕ) : ℝ)) / (fpScale : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
      field_simp [show (fpScale : ℝ) ≠ 0 by norm_num [fpScale]]
    rw [h1]
    exact div_le_div_of_nonneg_right (div_le_ceilDiv_real (show 0 < p - 1 by omega)) (by norm_num [fpScale])
  have hsum_le : S_p p + extra + 1 / ((p : ℝ) - 1) ≤
      ((sScaled p + extraS + ceilDiv fpScale (p - 1) : ℕ) : ℝ) / (fpScale : ℝ) := by
    push_cast; rw [add_div, add_div]; linarith
  have hsum_nn : 0 ≤ ((sScaled p + extraS + ceilDiv fpScale (p - 1) : ℕ) : ℝ) / (fpScale : ℝ) := by
    positivity
  have hmul : Pi_p p * (S_p p + extra + 1 / ((p : ℝ) - 1)) ≤
      ((piScaled p * (sScaled p + extraS + ceilDiv fpScale (p - 1)) : ℕ) : ℝ) /
      ((fpScale * fpScale : ℕ) : ℝ) := by
    calc Pi_p p * (S_p p + extra + 1 / ((p : ℝ) - 1))
        ≤ Pi_p p * (((sScaled p + extraS + ceilDiv fpScale (p - 1) : ℕ) : ℝ) / (fpScale : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le hPi_nn
      _ ≤ ((piScaled p : ℝ) / (fpScale : ℝ)) *
          (((sScaled p + extraS + ceilDiv fpScale (p - 1) : ℕ) : ℝ) / (fpScale : ℝ)) :=
          mul_le_mul_of_nonneg_right hPi_le hsum_nn
      _ = ((piScaled p * (sScaled p + extraS + ceilDiv fpScale (p - 1)) : ℕ) : ℝ) /
          ((fpScale * fpScale : ℕ) : ℝ) := by push_cast; ring
  have hstrict : ((piScaled p * (sScaled p + extraS + ceilDiv fpScale (p - 1)) : ℕ) : ℝ) /
      ((fpScale * fpScale : ℕ) : ℝ) < (boundNum : ℝ) / (boundDen : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num [fpScale]) (by exact_mod_cast hden)]
    have hnat : piScaled p * (sScaled p + extraS + ceilDiv fpScale (p - 1)) * boundDen <
        boundNum * (fpScale * fpScale) := by linarith
    exact_mod_cast hnat
  exact lt_of_le_of_lt hmul hstrict

/-- Pure kernel `decide` certificates for Menon (`p ≤ 400`), suffix bounds, and Case 1 (`p ≤ 251`). -/
lemma check_menon_5 :
    piScaled 5 * (sScaled 5 + 0 + ceilDiv fpScale 4) * 1 < 1 * fpScale * fpScale := by decide

lemma check_menon_11_to_256 :
    ((List.range 257).filter (fun p => decide (11 ≤ p) && fastPrime p)).all
      (fun p => decide (piScaled p * (sScaled p + 0 + ceilDiv fpScale (p - 1)) * 100 <
        59 * fpScale * fpScale)) = true := by decide

lemma check_menon_17_to_256 :
    ((List.range 257).filter (fun p => decide (17 ≤ p) && fastPrime p)).all
      (fun p => decide (piScaled p * (sScaled p + 0 + ceilDiv fpScale (p - 1)) * 100 <
        47 * fpScale * fpScale)) = true := by decide

lemma check_menon_37_to_220 :
    allRangePow2 (fun p =>
      if decide (p ≤ 220) && fastPrime p then
        decide (piScaled p * (sScaled p + 0 + ceilDiv fpScale (p - 1)) * 1000 <
          191 * fpScale * fpScale)
      else true) 8 37 = true := by decide

set_option maxRecDepth 2048 in
lemma check_menon_221_to_400 :
    allRangePow2 (fun p =>
      if decide (p ≤ 400) && fastPrime p then
        decide (piScaled p * (sScaled p + 0 + ceilDiv fpScale (p - 1)) * 1000 <
          191 * fpScale * fpScale)
      else true) 8 221 = true := by decide

lemma check_case1_11_to_256 :
    ((List.range 257).filter (fun p => decide (11 ≤ p) && fastPrime p)).all
      (fun p => decide (piScaled p * (sScaled p + ceilDiv fpScale (p + 1) + ceilDiv fpScale (p - 1)) * 1 <
        1 * fpScale * fpScale)) = true := by decide

/-- **Complete Menon Numeric Bound (`p ≥ 11`, ALL primes):**
`Pi_p p * (S_p p + 1 / (p - 1)) < 59 / 100` (hence `< 7 / 8` and `< 1`). -/
theorem menon_numeric_lt_59_100 {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < 59 / 100 := by
  by_cases h257 : 257 ≤ p
  · exact lt_trans (menon_analytic_tail hp h257) (by norm_num)
  · have hchk := List.all_eq_true.mp check_menon_11_to_256 p
      (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hp11, (fastPrime_iff (by omega)).mpr hp⟩⟩)
    have h := prod_lt_of_scaled (extra := 0) (extraS := 0) (boundNum := 59) (boundDen := 100)
      hp (by omega) (by omega) (by norm_num) (by norm_num) (of_decide_eq_true hchk)
    simpa only [add_zero, Nat.cast_ofNat] using h

theorem menon_numeric_lt_seven_eighths {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < 7 / 8 :=
  lt_trans (menon_numeric_lt_59_100 hp hp11) (by norm_num)

theorem menon_numeric_lt_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp7 : p ≠ 7) :
    Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < 1 := by
  by_cases hp11 : 11 ≤ p
  · exact lt_trans (menon_numeric_lt_59_100 hp hp11) (by norm_num)
  · have hp5eq : p = 5 := by
      have hlo : 5 ≤ p := hp5
      have hhi : p ≤ 10 := by omega
      interval_cases p <;> first | rfl | omega | (exfalso; revert hp; decide)
    subst hp5eq
    have h := prod_lt_of_scaled (extra := 0) (extraS := 0) (boundNum := 1) (boundDen := 1)
      Nat.prime_five (le_refl 5) (by norm_num) (by norm_num) (by norm_num) check_menon_5
    simpa only [add_zero, Nat.cast_one, div_one] using h

theorem menon_numeric_lt_47_100 {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < 47 / 100 := by
  by_cases h257 : 257 ≤ p
  · exact lt_trans (menon_analytic_tail hp h257) (by norm_num)
  · have hchk := List.all_eq_true.mp check_menon_17_to_256 p
      (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hp17, (fastPrime_iff (by omega)).mpr hp⟩⟩)
    have h := prod_lt_of_scaled (extra := 0) (extraS := 0) (boundNum := 47) (boundDen := 100)
      hp (by omega) (by omega) (by norm_num) (by norm_num) (of_decide_eq_true hchk)
    simpa only [add_zero, Nat.cast_ofNat] using h

theorem menon_numeric_lt_191_1000 {p : ℕ} (hp : p.Prime) (hp37 : 37 ≤ p) :
    Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < 191 / 1000 := by
  by_cases h401 : 401 ≤ p
  · have h1 := Pi_mul_S_le_M_ana hp (by omega)
    have h2 := M_ana_le_of_le (lo := 401) (by norm_num) (by exact_mod_cast h401 : (401 : ℝ) ≤ (p : ℝ))
    have h3 := M_ana_anchor_bounds.2.1
    linarith
  · have hnat : piScaled p * (sScaled p + 0 + ceilDiv fpScale (p - 1)) * 1000 <
        191 * fpScale * fpScale := by
      by_cases h220 : p ≤ 220
      · have hchk := allRangePow2_sound 8 37 check_menon_37_to_220 p hp37 (by omega)
        have hcond : (decide (p ≤ 220) && fastPrime p) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true h220, (fastPrime_iff (by omega)).mpr hp⟩
        rw [if_pos hcond] at hchk
        exact of_decide_eq_true hchk
      · have hchk := allRangePow2_sound 8 221 check_menon_221_to_400 p (by omega) (by omega)
        have hcond : (decide (p ≤ 400) && fastPrime p) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), (fastPrime_iff (by omega)).mpr hp⟩
        rw [if_pos hcond] at hchk
        exact of_decide_eq_true hchk
    have h := prod_lt_of_scaled (extra := 0) (extraS := 0) (boundNum := 191) (boundDen := 1000)
      hp (by omega) (by omega) (by norm_num) (by norm_num) hnat
    simpa only [add_zero, Nat.cast_ofNat] using h

/-- **Theorem A Case 1 (ALL primes `r ≥ 11`):**
`Pi_p r * (S_p r + 1 / (r + 1) + 1 / (r - 1)) < 1`! -/
theorem theoremA_case1_all_primes {r : ℕ} (hr : r.Prime) (hr11 : 11 ≤ r) :
    Pi_p r * (S_p r + 1 / ((r : ℝ) + 1) + 1 / ((r : ℝ) - 1)) < 1 := by
  by_cases h257 : 257 ≤ r
  · exact theoremA_case1_analytic_tail hr h257
  · have hchk := List.all_eq_true.mp check_case1_11_to_256 r
      (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hr11, (fastPrime_iff (by omega)).mpr hr⟩⟩)
    have hextra : 1 / ((r : ℝ) + 1) ≤ (ceilDiv fpScale (r + 1) : ℝ) / (fpScale : ℝ) := by
      have h1 : 1 / ((r : ℝ) + 1) = ((fpScale : ℝ) / ((r + 1 : ℕ) : ℝ)) / (fpScale : ℝ) := by
        push_cast; field_simp [show (fpScale : ℝ) ≠ 0 by norm_num [fpScale]]
      rw [h1]
      exact div_le_div_of_nonneg_right (div_le_ceilDiv_real (by omega)) (by norm_num [fpScale])
    have h := prod_lt_of_scaled (extra := 1 / ((r : ℝ) + 1))
      (extraS := ceilDiv fpScale (r + 1)) (boundNum := 1) (boundDen := 1)
      hr (by omega) (by omega) (by norm_num) hextra (of_decide_eq_true hchk)
    simpa only [Nat.cast_one, div_one] using h

end FixedPointMenon

/-! ### Section 3: Theorem A Case 2 — ALL Primes `7 ≤ r < p` -/

section TheoremA_Case2_AllPrimes

/-- Dickson proper subgroup order set for small prime `r` filtered by divisibility of `|T| = r(r^2-1)/2`. -/
def dicksonSmallOrds (r : ℕ) : Finset ℕ :=
  let cardT := r * (r ^ 2 - 1) / 2
  ((r * (r - 1) / 2).divisors ∪ (r - 1).divisors ∪ (r + 1).divisors ∪ excDivs).filter
    (fun d => d ∣ cardT)

lemma sunDefect_dickson_small_2c {T : Type*} [Group T] [Fintype T] {r num den : ℕ}
    (hr : r.Prime) (hr7 : 7 ≤ r) (hD : HasDicksonOrders T r)
    (hden : 0 < den) (h1 : den ≤ num)
    (hpair : ∀ a ∈ dicksonSmallOrds r, ∀ b ∈ dicksonSmallOrds r, a < b → ¬ a ∣ b →
      (∑ d ∈ (dicksonSmallOrds r).filter (fun d => d ≤ a ∨ d ∣ b), Nat.totient d) * den ≤
        num * (a + b - Nat.gcd a b)) :
    sunDefect T ≤ (num : ℚ) / (den : ℚ) := by
  have hrm1_pos : 0 < r - 1 := by omega
  have hrp1_pos : 0 < r + 1 := by omega
  have h2m1 : 2 ∣ r - 1 := by
    rcases hr.odd_of_ne_two (by omega) with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hborel_pos : 0 < r * (r - 1) / 2 := by
    rw [Nat.mul_div_assoc r h2m1]; exact Nat.mul_pos hr.pos (by omega)
  have hords : ∀ H : Subgroup T, H ≠ ⊤ → Nat.card H ∈ dicksonSmallOrds r := by
    intro H hH
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rcases hD.2 H hH with h1' | h2' | h3' | h4' | h5' | h6'
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Nat.mem_divisors.mpr ⟨h1', hborel_pos.ne'⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Nat.mem_divisors.mpr ⟨h2', hrm1_pos.ne'⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Nat.mem_divisors.mpr ⟨h3', hrp1_pos.ne'⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Nat.mem_divisors.mpr ⟨dvd_trans h4' (by norm_num), by norm_num⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨h5', by norm_num⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Nat.mem_divisors.mpr ⟨h6', by norm_num⟩))
    · rw [← hD.1, ← Nat.card_eq_fintype_card]
      exact Subgroup.card_subgroup_dvd_card H
  have hclosed : ∀ a ∈ dicksonSmallOrds r, ∀ d, d ∣ a → d ∈ dicksonSmallOrds r := by
    intro a ha d hda
    rcases Finset.mem_filter.mp ha with ⟨hau, hadvd⟩
    refine Finset.mem_filter.mpr ⟨?_, dvd_trans hda hadvd⟩
    simp only [excDivs, Finset.mem_union, Nat.mem_divisors] at hau ⊢
    rcases hau with (((⟨h, hn⟩ | ⟨h, hn⟩) | ⟨h, hn⟩) | (⟨h, hn⟩ | ⟨h, hn⟩))
    · left; left; left; exact ⟨dvd_trans hda h, hn⟩
    · left; left; right; exact ⟨dvd_trans hda h, hn⟩
    · left; right; exact ⟨dvd_trans hda h, hn⟩
    · right; left; exact ⟨dvd_trans hda h, hn⟩
    · right; right; exact ⟨dvd_trans hda h, hn⟩
  have hpos : ∀ a ∈ dicksonSmallOrds r, 0 < a := by
    intro a ha
    have hau := (Finset.mem_filter.mp ha).1
    simp only [excDivs, Finset.mem_union, Nat.mem_divisors] at hau
    rcases hau with (((⟨h, hn⟩ | ⟨h, hn⟩) | ⟨h, hn⟩) | (⟨h, hn⟩ | ⟨h, hn⟩)) <;>
      exact Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hn)
  apply sunDefect_le_twoCosetFast (dicksonSmallOrds r) hords hclosed hpos
    ((one_le_div (by exact_mod_cast hden)).mpr (by exact_mod_cast h1))
  intro a ha b hb hab hndvd
  have hnat := hpair a ha b hb hab hndvd
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hden)]
  exact_mod_cast hnat

/-- Pure kernel `decide` 2-coset checks for the 7 small primes `r ∈ {7, 11, 13, 17, 19, 23, 29}`:
`δ ≤ 14/10` (`r=7`), `16/10` (`r=11`), `14/10` (`r=13`), `17/10` (`r=17`), `19/10` (`r=19`),
`15/10` (`r=23`), `17/10` (`r=29`)! -/
lemma small7_pair_7 : ∀ a ∈ dicksonSmallOrds 7, ∀ b ∈ dicksonSmallOrds 7, a < b → ¬ a ∣ b →
    (∑ d ∈ (dicksonSmallOrds 7).filter (fun d => d ≤ a ∨ d ∣ b), Nat.totient d) * 10 ≤
      14 * (a + b - Nat.gcd a b) := by decide

lemma small7_pair_11 : ∀ a ∈ dicksonSmallOrds 11, ∀ b ∈ dicksonSmallOrds 11, a < b → ¬ a ∣ b →
    (∑ d ∈ (dicksonSmallOrds 11).filter (fun d => d ≤ a ∨ d ∣ b), Nat.totient d) * 10 ≤
      16 * (a + b - Nat.gcd a b) := by decide

lemma small7_pair_13 : ∀ a ∈ dicksonSmallOrds 13, ∀ b ∈ dicksonSmallOrds 13, a < b → ¬ a ∣ b →
    (∑ d ∈ (dicksonSmallOrds 13).filter (fun d => d ≤ a ∨ d ∣ b), Nat.totient d) * 10 ≤
      14 * (a + b - Nat.gcd a b) := by decide

lemma small7_pair_17 : ∀ a ∈ dicksonSmallOrds 17, ∀ b ∈ dicksonSmallOrds 17, a < b → ¬ a ∣ b →
    (∑ d ∈ (dicksonSmallOrds 17).filter (fun d => d ≤ a ∨ d ∣ b), Nat.totient d) * 10 ≤
      17 * (a + b - Nat.gcd a b) := by decide

lemma small7_pair_19 : ∀ a ∈ dicksonSmallOrds 19, ∀ b ∈ dicksonSmallOrds 19, a < b → ¬ a ∣ b →
    (∑ d ∈ (dicksonSmallOrds 19).filter (fun d => d ≤ a ∨ d ∣ b), Nat.totient d) * 10 ≤
      19 * (a + b - Nat.gcd a b) := by decide

lemma small_pair_of_checkDickson2c {r num den : ℕ}
    (hr : r.Prime) (hr7 : 7 ≤ r) (hr600 : r ≤ 600)
    (hchk : checkDickson2c r num den = true) :
    ∀ a ∈ dicksonSmallOrds r, ∀ b ∈ dicksonSmallOrds r, a < b → ¬ a ∣ b →
      (∑ d ∈ (dicksonSmallOrds r).filter (fun d => d ≤ a ∨ d ∣ b), Nat.totient d) * den ≤
        num * (a + b - Nat.gcd a b) := by
  rcases dicksonDivPairs_spec hr hr7 hr600 with ⟨hLnd, hLtot, hLcov⟩
  set cardT := r * (r ^ 2 - 1) / 2
  set L := dicksonSmallPairs r
  have hLnd' : (L.map Prod.fst).Nodup := hLnd.sublist (List.filter_sublist.map Prod.fst)
  have hL_tot : ∀ p ∈ L, p.1 ∈ dicksonSmallOrds r ∧ p.2 = Nat.totient p.1 := by
    intro p hp
    rcases List.mem_filter.mp hp with ⟨hpD, hpdvd⟩
    exact ⟨Finset.mem_filter.mpr ⟨(hLtot p hpD).1, of_decide_eq_true hpdvd⟩, (hLtot p hpD).2⟩
  have hL_cov : ∀ d ∈ dicksonSmallOrds r, d ∈ L.map Prod.fst := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdO, hddvd⟩
    rcases List.mem_map.mp (hLcov d hdO) with ⟨p, hpD, hp1⟩
    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpD, decide_eq_true (hp1.symm ▸ hddvd)⟩, hp1⟩
  intro a ha b hb hab hndvd
  rcases List.mem_map.mp (hL_cov a ha) with ⟨pa, hpa, rfl⟩
  rcases List.mem_map.mp (hL_cov b hb) with ⟨pb, hpb, rfl⟩
  unfold checkDickson2c at hchk
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk pa hpa) pb hpb
  have hcond : (decide (pa.1 < pb.1) && !decide (pa.1 ∣ pb.1)) = true := by
    simp [hab, hndvd]
  rw [if_pos hcond] at h1
  have hineq := of_decide_eq_true h1
  have hfold : ∀ (M : List (ℕ × ℕ)) (init : ℕ),
      M.foldl (fun acc p => acc + p.2) init = init + (M.map Prod.snd).sum := by
    intro M; induction M with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp [ih, add_assoc]
  rw [hfold, zero_add] at hineq
  set Lf := L.filter (fun d => decide (d.1 ≤ pa.1) || decide (d.1 ∣ pb.1))
  have hLf_nd : (Lf.map Prod.fst).Nodup := hLnd'.sublist (List.filter_sublist.map Prod.fst)
  have hLf_map : Lf.map Prod.snd = (Lf.map Prod.fst).map Nat.totient := by
    rw [List.map_map]
    apply List.map_congr_left
    intro q hq
    exact (hL_tot q (List.mem_of_mem_filter hq)).2
  rw [hLf_map, ← sum_toFinset_eq_map_sum _ Nat.totient hLf_nd] at hineq
  have hset_eq : (Lf.map Prod.fst).toFinset = (dicksonSmallOrds r).filter (fun d => d ≤ pa.1 ∨ d ∣ pb.1) := by
    ext d
    simp only [List.mem_toFinset, List.mem_map, Lf, List.mem_filter, Bool.or_eq_true,
      decide_eq_true_eq, Finset.mem_filter]
    constructor
    · rintro ⟨q, ⟨hqL, hcondq⟩, rfl⟩
      exact ⟨(hL_tot q hqL).1, hcondq⟩
    · rintro ⟨hdO, hcondd⟩
      rcases List.mem_map.mp (hL_cov d hdO) with ⟨q, hqL, hq1⟩
      exact ⟨q, ⟨hqL, hq1.symm ▸ hcondd⟩, hq1⟩
  rw [hset_eq] at hineq
  exact hineq

lemma small7_pair_23_chk : checkDickson2c 23 15 10 = true := by decide

lemma small7_pair_29_chk : checkDickson2c 29 17 10 = true := by decide

lemma small7_pair_23 : ∀ a ∈ dicksonSmallOrds 23, ∀ b ∈ dicksonSmallOrds 23, a < b → ¬ a ∣ b →
    (∑ d ∈ (dicksonSmallOrds 23).filter (fun d => d ≤ a ∨ d ∣ b), Nat.totient d) * 10 ≤
      15 * (a + b - Nat.gcd a b) :=
  small_pair_of_checkDickson2c (by norm_num) (by norm_num) (by norm_num) small7_pair_23_chk

lemma small7_pair_29 : ∀ a ∈ dicksonSmallOrds 29, ∀ b ∈ dicksonSmallOrds 29, a < b → ¬ a ∣ b →
    (∑ d ∈ (dicksonSmallOrds 29).filter (fun d => d ≤ a ∨ d ∣ b), Nat.totient d) * 10 ≤
      17 * (a + b - Nat.gcd a b) :=
  small_pair_of_checkDickson2c (by norm_num) (by norm_num) (by norm_num) small7_pair_29_chk

/-- Pure kernel `decide` checks for the 4 blocks covering ALL primes `r ∈ [31, 2099]`:
- Block 1 `[31, 400]`: exact 1-coset `δ ≤ 46 / 10`
- Block 2 `[401, 600]`: exact 1-coset `δ ≤ 48 / 10`
- Block 3 `[601, 1000]`: subadditive `maxSub` check `δ ≤ 69 / 10` (`maxSub(r-1)+maxSub(r+1) ≤ 71/15`)
- Block 4 `[1001, 2099]`: subadditive `maxSub` check `δ ≤ 77 / 10` (`maxSub(r-1)+maxSub(r+1) ≤ 83/15`)!
Wait: notice on `[601, 1000]`, checking `maxSub(r-1) ≤ b1 ∧ maxSub(r+1) ≤ b2`? Better: check exact
`checkSubadd (r num den : ℕ) : Bool` which computes the exact integer ceiling `maxSubScaled M = max_{X} ceilDiv(1000 * sum_phi(≤ X), X)`
and checks `(m1 + m2 + 2134) * den ≤ num * 1000` AND `(2000 + ceilDiv 73000 r + mh) * den ≤ num * 1000`!
SO CLEAN!! -/
def maxSubScaled1000 (M : ℕ) : ℕ :=
  let L := expandDivTotients (factorSmall M)
  L.foldl (fun acc p =>
    let s := (L.filter (fun q => decide (q.1 ≤ p.1))).foldl (fun a q => a + q.2) 0
    max acc (ceilDiv (1000 * s) p.1)) 1000

lemma maxSub_le_scaled1000 {M : ℕ} (hM_pos : 0 < M) (hM_le : M ≤ 2208) :
    maxSub M ≤ (maxSubScaled1000 M : ℚ) / 1000 := by
  have hfold_ge : ∀ (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (init : ℕ),
      ∀ p ∈ L, f p ≤ L.foldl (fun acc q => max acc (f q)) init := by
    intro L f
    induction L with
    | nil => intro init p hp; simp at hp
    | cons x xs ih =>
      intro init p hp
      simp only [List.foldl_cons, List.mem_cons] at hp ⊢
      rcases hp with rfl | hpxs
      · -- `f x ≤ max init (f x) ≤ foldl ...`
        have hmono : ∀ (M' : List (ℕ × ℕ)) (a : ℕ), a ≤ M'.foldl (fun acc q => max acc (f q)) a := by
          intro M'; induction M' with
          | nil => intro a; exact le_refl a
          | cons y ys ihM =>
            intro a; simp only [List.foldl_cons]
            exact le_trans (le_max_left a (f y)) (ihM _)
        exact le_trans (le_max_right init (f p)) (hmono xs _)
      · exact ih (max init (f x)) p hpxs
  rcases factorSmall_spec hM_pos hM_le with ⟨hprod, hpr, hnd⟩
  rcases expandDivTotients_spec (factorSmall M) hpr hnd with ⟨_, h2, _⟩
  rw [hprod] at h2
  have hne : M.divisors.Nonempty := ⟨1, Nat.mem_divisors.mpr ⟨one_dvd M, hM_pos.ne'⟩⟩
  unfold maxSub
  split_ifs with hne'
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨X, hXdiv, rfl⟩
  have hXdvd : X ∣ M := (Nat.mem_divisors.mp hXdiv).1
  have hXpos : 0 < X := Nat.pos_of_dvd_of_pos hXdvd hM_pos
  have hmem : (X, Nat.totient X) ∈ expandDivTotients (factorSmall M) := h2 X hXdvd
  have hge := hfold_ge (expandDivTotients (factorSmall M))
    (fun p => ceilDiv (1000 * ((expandDivTotients (factorSmall M)).filter
      (fun q => decide (q.1 ≤ p.1))).foldl (fun a q => a + q.2) 0) p.1)
    1000 (X, Nat.totient X) hmem
  dsimp only at hge
  rw [sum_expandDivTotients_filter_eq hM_pos hM_le X] at hge
  have hceil : 1000 * (∑ d ∈ M.divisors.filter (· ≤ X), Nat.totient d) ≤
      maxSubScaled1000 M * X :=
    le_trans (le_ceilDiv_mul hXpos) (Nat.mul_le_mul_right X hge)
  rw [div_le_div_iff₀ (by exact_mod_cast hXpos) (by norm_num)]
  have hnat : (∑ d ∈ M.divisors.filter (· ≤ X), Nat.totient d) * 1000 ≤
      maxSubScaled1000 M * X := by linarith
  exact_mod_cast hnat

lemma check_block1a_31_210 :
    allRangePow2 (fun r =>
      if decide (r ≤ 210) && fastPrime r then checkDickson1c r 46 10 else true) 8 31 = true := by decide

lemma check_block1b_211_400 :
    allRangePow2 (fun r =>
      if decide (r ≤ 400) && fastPrime r then checkDickson1c r 46 10 else true) 8 211 = true := by decide

set_option maxRecDepth 2048 in
lemma check_block2_401_600 :
    allRangePow2 (fun r =>
      if decide (r ≤ 600) && fastPrime r then checkDickson1c r 48 10 else true) 8 401 = true := by decide

lemma check_block3_601_1000 :
    allRangePow2 (fun r =>
      if decide (r ≤ 1000) && fastPrime r then
        decide (maxSubScaled1000 (r - 1) + maxSubScaled1000 (r + 1) + 2134 ≤ 6900) &&
        decide (2000 + ceilDiv 73000 r + maxSubScaled1000 ((r - 1) / 2) ≤ 6900)
      else true) 9 601 = true := by decide

lemma check_block4a_1001_1360 :
    allRangePow2 (fun r =>
      if decide (r ≤ 1360) && fastPrime r then
        decide (maxSubScaled1000 (r - 1) + maxSubScaled1000 (r + 1) + 2134 ≤ 7700) &&
        decide (2000 + ceilDiv 73000 r + maxSubScaled1000 ((r - 1) / 2) ≤ 7700)
      else true) 9 1001 = true := by decide

lemma check_block4b_1361_1720 :
    allRangePow2 (fun r =>
      if decide (r ≤ 1720) && fastPrime r then
        decide (maxSubScaled1000 (r - 1) + maxSubScaled1000 (r + 1) + 2134 ≤ 7700) &&
        decide (2000 + ceilDiv 73000 r + maxSubScaled1000 ((r - 1) / 2) ≤ 7700)
      else true) 9 1361 = true := by decide

lemma check_block4c_1721_2099 :
    allRangePow2 (fun r =>
      if decide (r ≤ 2099) && fastPrime r then
        decide (maxSubScaled1000 (r - 1) + maxSubScaled1000 (r + 1) + 2134 ≤ 7700) &&
        decide (2000 + ceilDiv 73000 r + maxSubScaled1000 ((r - 1) / 2) ≤ 7700)
      else true) 9 1721 = true := by decide

/-- **Complete Theorem A Case 2 (ALL primes `7 ≤ r < p`, ZERO GAP!):**
For EVERY prime `r ≥ 7`, EVERY prime `p > r`, and EVERY finite group `T` with `HasDicksonOrders T r`:
`(sunDefect T : ℝ) * Pi_p p * (S_p p + 1 / (p - 1)) < 1`! -/
theorem theoremA_case2_all_primes {T : Type*} [Group T] [Fintype T] {r p : ℕ}
    (hr : r.Prime) (hr7 : 7 ≤ r) (hp : p.Prime) (hrp : r < p) (hD : HasDicksonOrders T r) :
    (sunDefect T : ℝ) * Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < 1 := by
  have hdelta_pos : (0 : ℝ) < (sunDefect T : ℝ) := by exact_mod_cast sunDefect_pos T
  have hPiS_pos : 0 < Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) := by
    have hPi : 0 < Pi_p p := by
      unfold Pi_p eulerProd
      exact Finset.prod_pos (fun q hq => by
        have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
        have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        positivity)
    have hS : 0 ≤ S_p p := Finset.sum_nonneg (fun _ _ => by positivity)
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (7 : ℝ) < (p : ℝ) := by exact_mod_cast (show 7 < p by omega)
      linarith
    positivity
  have hcomb : ∀ d m : ℝ, (sunDefect T : ℝ) ≤ d → Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < m →
      d * m ≤ 1 → (sunDefect T : ℝ) * Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < 1 := by
    intro d m hd hm hdm
    have hd_pos : 0 < d := lt_of_lt_of_le hdelta_pos hd
    calc (sunDefect T : ℝ) * Pi_p p * (S_p p + 1 / ((p : ℝ) - 1))
        = (sunDefect T : ℝ) * (Pi_p p * (S_p p + 1 / ((p : ℝ) - 1))) := by ring
      _ ≤ d * (Pi_p p * (S_p p + 1 / ((p : ℝ) - 1))) := mul_le_mul_of_nonneg_right hd hPiS_pos.le
      _ < d * m := mul_lt_mul_of_pos_left hm hd_pos
      _ ≤ 1 := hdm
  by_cases hp2100 : 2100 ≤ p
  · exact theoremA_case2_analytic_tail hr hr7 hp hrp hp2100 hD
  · by_cases hr31 : r < 31
    · have hsmall : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by
        interval_cases r <;> first | (simp; done) | (exfalso; revert hr; decide)
      rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hp11 : 11 ≤ p := by
          by_contra hlt
          have hlo : 8 ≤ p := by omega
          have hhi : p ≤ 10 := by omega
          interval_cases p <;> (revert hp; decide)
        have hdQ : sunDefect T ≤ (14 : ℚ) / (10 : ℚ) :=
          sunDefect_dickson_small_2c hr hr7 hD (by norm_num) (by norm_num) small7_pair_7
        have hd : (sunDefect T : ℝ) ≤ 14 / 10 := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hdQ; push_cast at h'; exact h'
        exact hcomb (14 / 10) (59 / 100) hd (menon_numeric_lt_59_100 hp hp11) (by norm_num)
      · have hp11 : 11 ≤ p := by omega
        have hdQ : sunDefect T ≤ (16 : ℚ) / (10 : ℚ) :=
          sunDefect_dickson_small_2c hr hr7 hD (by norm_num) (by norm_num) small7_pair_11
        have hd : (sunDefect T : ℝ) ≤ 16 / 10 := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hdQ; push_cast at h'; exact h'
        exact hcomb (16 / 10) (59 / 100) hd (menon_numeric_lt_59_100 hp hp11) (by norm_num)
      · have hp17 : 17 ≤ p := by
          by_contra hlt
          have hlo : 14 ≤ p := by omega
          have hhi : p ≤ 16 := by omega
          interval_cases p <;> (revert hp; decide)
        have hdQ : sunDefect T ≤ (14 : ℚ) / (10 : ℚ) :=
          sunDefect_dickson_small_2c hr hr7 hD (by norm_num) (by norm_num) small7_pair_13
        have hd : (sunDefect T : ℝ) ≤ 14 / 10 := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hdQ; push_cast at h'; exact h'
        exact hcomb (14 / 10) (47 / 100) hd (menon_numeric_lt_47_100 hp hp17) (by norm_num)
      · have hp17 : 17 ≤ p := by omega
        have hdQ : sunDefect T ≤ (17 : ℚ) / (10 : ℚ) :=
          sunDefect_dickson_small_2c hr hr7 hD (by norm_num) (by norm_num) small7_pair_17
        have hd : (sunDefect T : ℝ) ≤ 17 / 10 := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hdQ; push_cast at h'; exact h'
        exact hcomb (17 / 10) (47 / 100) hd (menon_numeric_lt_47_100 hp hp17) (by norm_num)
      · have hp17 : 17 ≤ p := by omega
        have hdQ : sunDefect T ≤ (19 : ℚ) / (10 : ℚ) :=
          sunDefect_dickson_small_2c hr hr7 hD (by norm_num) (by norm_num) small7_pair_19
        have hd : (sunDefect T : ℝ) ≤ 19 / 10 := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hdQ; push_cast at h'; exact h'
        exact hcomb (19 / 10) (47 / 100) hd (menon_numeric_lt_47_100 hp hp17) (by norm_num)
      · have hp17 : 17 ≤ p := by omega
        have hdQ : sunDefect T ≤ (15 : ℚ) / (10 : ℚ) :=
          sunDefect_dickson_small_2c hr hr7 hD (by norm_num) (by norm_num) small7_pair_23
        have hd : (sunDefect T : ℝ) ≤ 15 / 10 := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hdQ; push_cast at h'; exact h'
        exact hcomb (15 / 10) (47 / 100) hd (menon_numeric_lt_47_100 hp hp17) (by norm_num)
      · have hp17 : 17 ≤ p := by omega
        have hdQ : sunDefect T ≤ (17 : ℚ) / (10 : ℚ) :=
          sunDefect_dickson_small_2c hr hr7 hD (by norm_num) (by norm_num) small7_pair_29
        have hd : (sunDefect T : ℝ) ≤ 17 / 10 := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hdQ; push_cast at h'; exact h'
        exact hcomb (17 / 10) (47 / 100) hd (menon_numeric_lt_47_100 hp hp17) (by norm_num)
    · push Not at hr31
      by_cases hr400 : r ≤ 400
      · have hp37 : 37 ≤ p := by
          by_contra hlt
          have hlo : 32 ≤ p := by omega
          have hhi : p ≤ 36 := by omega
          interval_cases p <;> (revert hp; decide)
        have hchk : checkDickson1c r 46 10 = true := by
          by_cases hr210 : r ≤ 210
          · have h := allRangePow2_sound 8 31 check_block1a_31_210 r hr31 (by omega)
            have hcond : (decide (r ≤ 210) && fastPrime r) = true :=
              Bool.and_eq_true_iff.mpr ⟨decide_eq_true hr210, (fastPrime_iff (by omega)).mpr hr⟩
            rwa [if_pos hcond] at h
          · have h := allRangePow2_sound 8 211 check_block1b_211_400 r (by omega) (by omega)
            have hcond : (decide (r ≤ 400) && fastPrime r) = true :=
              Bool.and_eq_true_iff.mpr ⟨decide_eq_true hr400, (fastPrime_iff (by omega)).mpr hr⟩
            rwa [if_pos hcond] at h
        have hdQ : sunDefect T ≤ (46 : ℚ) / (10 : ℚ) :=
          sunDefect_le_of_checkDickson1c hr hr31 (by omega) (by norm_num) (by norm_num) hD hchk
        have hd : (sunDefect T : ℝ) ≤ 46 / 10 := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hdQ; push_cast at h'; exact h'
        exact hcomb (46 / 10) (191 / 1000) hd (menon_numeric_lt_191_1000 hp hp37) (by norm_num)
      · by_cases hr600 : r ≤ 600
        · have hchk : checkDickson1c r 48 10 = true := by
            have h := allRangePow2_sound 8 401 check_block2_401_600 r (by omega) (by omega)
            have hcond : (decide (r ≤ 600) && fastPrime r) = true :=
              Bool.and_eq_true_iff.mpr ⟨decide_eq_true hr600, (fastPrime_iff (by omega)).mpr hr⟩
            rwa [if_pos hcond] at h
          have hdQ : sunDefect T ≤ (48 : ℚ) / (10 : ℚ) :=
            sunDefect_le_of_checkDickson1c hr hr31 hr600 (by norm_num) (by norm_num) hD hchk
          have hd : (sunDefect T : ℝ) ≤ 48 / 10 := by
            have h' := (Rat.cast_le (K := ℝ)).mpr hdQ; push_cast at h'; exact h'
          exact hcomb (48 / 10) (191 / 1000) hd (menon_numeric_lt_191_1000 hp (by omega)) (by norm_num)
        · by_cases hr1000 : r ≤ 1000
          · have hchk := allRangePow2_sound 9 601 check_block3_601_1000 r (by omega) (by omega)
            have hcond : (decide (r ≤ 1000) && fastPrime r) = true :=
              Bool.and_eq_true_iff.mpr ⟨decide_eq_true hr1000, (fastPrime_iff (by omega)).mpr hr⟩
            rw [if_pos hcond] at hchk
            rcases Bool.and_eq_true_iff.mp hchk with ⟨hc1, hc2⟩
            have h1 := of_decide_eq_true hc1
            have h2 := of_decide_eq_true hc2
            have hsub := sunDefect_dickson_le_subadditive hr hr7 hD
            have hm1 := maxSub_le_scaled1000 (show 0 < r - 1 by omega) (by omega)
            have hm2 := maxSub_le_scaled1000 (show 0 < r + 1 by omega) (by omega)
            have hmh := maxSub_le_scaled1000 (show 0 < (r - 1) / 2 by omega) (by omega)
            have h73 : 73 / (r : ℚ) ≤ (ceilDiv 73000 r : ℚ) / 1000 := by
              have hQ : ((73000 : ℕ) : ℚ) / (r : ℚ) ≤ (ceilDiv 73000 r : ℚ) := div_le_ceilDiv_rat hr.pos
              push_cast at hQ; rw [div_eq_mul_inv] at hQ ⊢; linarith
            have hdQ : sunDefect T ≤ 69 / 10 := by
              refine le_trans hsub (max_le ?_ ?_)
              · have h1Q : (maxSubScaled1000 (r - 1) : ℚ) + (maxSubScaled1000 (r + 1) : ℚ) + 2134 ≤ 6900 := by
                  exact_mod_cast h1
                linarith
              · have h2Q : (2000 : ℚ) + (ceilDiv 73000 r : ℚ) + (maxSubScaled1000 ((r - 1) / 2) : ℚ) ≤ 6900 := by
                  exact_mod_cast h2
                linarith
            have hMp : Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < 139 / 1000 := by
              have ha := Pi_mul_S_le_M_ana hp (by omega)
              have hb := M_ana_le_of_le (lo := 601) (by norm_num) (by exact_mod_cast (show 601 ≤ p by omega) : (601 : ℝ) ≤ (p : ℝ))
              have hc := M_ana_anchor_bounds.2.2.1
              linarith
            have hd : (sunDefect T : ℝ) ≤ 69 / 10 := by
              have h' := (Rat.cast_le (K := ℝ)).mpr hdQ; push_cast at h'; exact h'
            exact hcomb (69 / 10) (139 / 1000) hd hMp (by norm_num)
          · have hchk : (decide (maxSubScaled1000 (r - 1) + maxSubScaled1000 (r + 1) + 2134 ≤ 7700) &&
                decide (2000 + ceilDiv 73000 r + maxSubScaled1000 ((r - 1) / 2) ≤ 7700)) = true := by
              by_cases hr1360 : r ≤ 1360
              · have h := allRangePow2_sound 9 1001 check_block4a_1001_1360 r (by omega) (by omega)
                have hcond : (decide (r ≤ 1360) && fastPrime r) = true :=
                  Bool.and_eq_true_iff.mpr ⟨decide_eq_true hr1360, (fastPrime_iff (by omega)).mpr hr⟩
                rwa [if_pos hcond] at h
              · by_cases hr1720 : r ≤ 1720
                · have h := allRangePow2_sound 9 1361 check_block4b_1361_1720 r (by omega) (by omega)
                  have hcond : (decide (r ≤ 1720) && fastPrime r) = true :=
                    Bool.and_eq_true_iff.mpr ⟨decide_eq_true hr1720, (fastPrime_iff (by omega)).mpr hr⟩
                  rwa [if_pos hcond] at h
                · have h := allRangePow2_sound 9 1721 check_block4c_1721_2099 r (by omega) (by omega)
                  have hcond : (decide (r ≤ 2099) && fastPrime r) = true :=
                    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), (fastPrime_iff (by omega)).mpr hr⟩
                  rwa [if_pos hcond] at h
            rcases Bool.and_eq_true_iff.mp hchk with ⟨hc1, hc2⟩
            have h1 := of_decide_eq_true hc1
            have h2 := of_decide_eq_true hc2
            have hsub := sunDefect_dickson_le_subadditive hr hr7 hD
            have hm1 := maxSub_le_scaled1000 (show 0 < r - 1 by omega) (by omega)
            have hm2 := maxSub_le_scaled1000 (show 0 < r + 1 by omega) (by omega)
            have hmh := maxSub_le_scaled1000 (show 0 < (r - 1) / 2 by omega) (by omega)
            have h73 : 73 / (r : ℚ) ≤ (ceilDiv 73000 r : ℚ) / 1000 := by
              have hQ : ((73000 : ℕ) : ℚ) / (r : ℚ) ≤ (ceilDiv 73000 r : ℚ) := div_le_ceilDiv_rat hr.pos
              push_cast at hQ; rw [div_eq_mul_inv] at hQ ⊢; linarith
            have hdQ : sunDefect T ≤ 77 / 10 := by
              refine le_trans hsub (max_le ?_ ?_)
              · have h1Q : (maxSubScaled1000 (r - 1) : ℚ) + (maxSubScaled1000 (r + 1) : ℚ) + 2134 ≤ 7700 := by
                  exact_mod_cast h1
                linarith
              · have h2Q : (2000 : ℚ) + (ceilDiv 73000 r : ℚ) + (maxSubScaled1000 ((r - 1) / 2) : ℚ) ≤ 7700 := by
                  exact_mod_cast h2
                linarith
            have hMp : Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) < 92 / 1000 := by
              have ha := Pi_mul_S_le_M_ana hp (by omega)
              have hb := M_ana_le_of_le (lo := 1001) (by norm_num) (by exact_mod_cast (show 1001 ≤ p by omega) : (1001 : ℝ) ≤ (p : ℝ))
              have hc := M_ana_anchor_bounds.2.2.2.1
              linarith
            have hd : (sunDefect T : ℝ) ≤ 77 / 10 := by
              have h' := (Rat.cast_le (K := ℝ)).mpr hdQ; push_cast at h'; exact h'
            exact hcomb (77 / 10) (92 / 1000) hd hMp (by norm_num)

end TheoremA_Case2_AllPrimes

/-! ### Section 4: Complete Numeric Closures for Theorems B1 (`A_n`) and B2 (`PSL₂(q)`) -/

section TheoremB1_B2_Closure

/-- Truncated fourth-root Rankin lemma (`α = 1/4`) for `17 ≤ n ≤ 28`! -/
lemma sum_divisors_inv_fourth_le (M : ℕ) (hM : 0 < M) (r4 : ℕ → ℝ)
    (hr4_ge : ∀ q ∈ M.primeFactors, ((q : ℝ) ^ (-(1 : ℝ) / 4)) ≤ r4 q)
    (hr4_nn : ∀ q ∈ M.primeFactors, 0 ≤ r4 q) :
    ∑ d ∈ M.divisors, ((d : ℝ) ^ (-(1 : ℝ) / 4)) ≤
      ∏ q ∈ M.primeFactors, ∑ j ∈ Finset.range (M.factorization q + 1), (r4 q) ^ j := by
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
      have hfac_eq : ∀ p ∈ R.primeFactors, M.factorization p = R.factorization p := by
        intro p hp
        have hpne : p ≠ q := fun h => hq_not_R (h ▸ hp)
        rw [hM_eq, Nat.factorization_mul (pow_pos hqprime.pos e).ne' hR_pos.ne']
        simp [hqprime.factorization_pow, hpne]
      have hqmemM : q ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hqprime, hqdvd, hM.ne'⟩
      have hmul_sum : ∑ d ∈ M.divisors, ((d : ℝ) ^ (-(1 : ℝ) / 4)) =
          (∑ d₁ ∈ (q ^ e).divisors, ((d₁ : ℝ) ^ (-(1 : ℝ) / 4))) *
          (∑ d₂ ∈ R.divisors, ((d₂ : ℝ) ^ (-(1 : ℝ) / 4))) := by
        rw [hM_eq, sum_divisors_mul_of_coprime (pow_pos hqprime.pos e) hR_pos hcop,
            Finset.sum_product, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro d₁ _
        apply Finset.sum_congr rfl; intro d₂ _
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg d₁) (Nat.cast_nonneg d₂)]
      have hq_term : ∑ d₁ ∈ (q ^ e).divisors, ((d₁ : ℝ) ^ (-(1 : ℝ) / 4)) ≤
          ∑ j ∈ Finset.range (e + 1), (r4 q) ^ j := by
        rw [Nat.divisors_prime_pow hqprime, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        apply Finset.sum_le_sum
        intro j _
        rw [Nat.cast_pow, ← Real.rpow_natCast (q : ℝ) j, ← Real.rpow_mul (Nat.cast_nonneg q),
            mul_comm (j : ℝ), Real.rpow_mul (Nat.cast_nonneg q), Real.rpow_natCast]
        exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q) _) (hr4_ge q hqmemM) j
      have hR_ih := ih R hR_lt hR_pos
        (fun p hp => hr4_ge p (hpf ▸ Finset.mem_insert_of_mem hp))
        (fun p hp => hr4_nn p (hpf ▸ Finset.mem_insert_of_mem hp))
      rw [hmul_sum, hpf, Finset.prod_insert hq_not_R]
      have hprod_eq : ∏ p ∈ R.primeFactors, ∑ j ∈ Finset.range (M.factorization p + 1), (r4 p) ^ j =
          ∏ p ∈ R.primeFactors, ∑ j ∈ Finset.range (R.factorization p + 1), (r4 p) ^ j :=
        Finset.prod_congr rfl (fun p hp => by rw [hfac_eq p hp])
      rw [hprod_eq]
      exact mul_le_mul hq_term hR_ih
        (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Finset.sum_nonneg (fun _ _ => pow_nonneg (hr4_nn q hqmemM) _))

/-- For ALL `n ≥ 29` (`k = (n + 1) / 2 ≥ 15`) and ANY set `D_prim` of divisors of `n! / 2` all
`≥ k! / 2`, we have `∑_{m ∈ D_prim} 1 / m ≤ 5 / 1000`! (3-line induction on `k ≥ 15`!) -/
lemma R_prim_An_le_five_thousandths {n : ℕ} (hn : 29 ≤ n) {D_prim : Finset ℕ}
    (hD_dvd : ∀ m ∈ D_prim, m ∣ n.factorial / 2)
    (hD_ge : ∀ m ∈ D_prim, ((n + 1) / 2).factorial / 2 ≤ m) :
    ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ 5 / 1000 := by
  have hfac_pos : 0 < n.factorial / 2 := by
    have h2 : 2 ∣ n.factorial := Nat.prime_two.dvd_factorial.mpr (by omega)
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) h2) (by norm_num)
  set k := (n + 1) / 2
  have hk15 : 15 ≤ k := by omega
  have hBpos : 0 < k.factorial / 2 := by
    have h2 : 2 ∣ k.factorial := Nat.prime_two.dvd_factorial.mpr (by omega)
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos k) h2) (by norm_num)
  have h1 : ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤
      (Real.sqrt ((k.factorial / 2 : ℕ) : ℝ))⁻¹ * ∑ d ∈ (n.factorial / 2).divisors, (Real.sqrt (d : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    have hsub : D_prim ⊆ (n.factorial / 2).divisors := fun m hm =>
      Nat.mem_divisors.mpr ⟨hD_dvd m hm, hfac_pos.ne'⟩
    calc ∑ m ∈ D_prim, ((m : ℝ)⁻¹)
        ≤ ∑ m ∈ D_prim, (Real.sqrt ((k.factorial / 2 : ℕ) : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹ := by
          apply Finset.sum_le_sum; intro m hm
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
  -- Bound `∏_{q ≤ n prime} (1 - 1/√q)⁻¹ ≤ 50 * (4 / 3) ^ k`:
  -- Split into `S6 = {2, 3, 5, 7, 11, 13}` (product `< 50`) and `q ≥ 17` (each `≤ 4 / 3`, at most `k` primes!)
  let S6 : Finset ℕ := {2, 3, 5, 7, 11, 13}
  have hprod_le : ∏ q ∈ (n.factorial / 2).primeFactors, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ ≤
      50 * ((4 / 3 : ℝ) ^ k) := by
    have hsplit : ∏ q ∈ (n.factorial / 2).primeFactors, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ =
        (∏ q ∈ (n.factorial / 2).primeFactors ∩ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹) *
        (∏ q ∈ (n.factorial / 2).primeFactors \ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹) :=
      (Finset.prod_inter_mul_prod_sdiff _ _ _).symm
    rw [hsplit]
    have hfac_ge1 : ∀ q ∈ (n.factorial / 2).primeFactors, 1 ≤ (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ := by
      intro q hq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.two_le
      have hsq : (1 : ℝ) < Real.sqrt (q : ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
      have hinv_pos : 0 < (Real.sqrt (q : ℝ))⁻¹ := inv_pos.mpr (by linarith)
      have hinv_lt1 : (Real.sqrt (q : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq
      exact (one_le_inv₀ (by linarith)).mpr (by linarith)
    -- Bound on `S6`: each `q ∈ S6` satisfies `(1 - 1/√q)⁻¹ ≤ ub6 q`, product `≤ 50`!
    have hS6_le : ∏ q ∈ (n.factorial / 2).primeFactors ∩ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ ≤ 50 := by
      have hS6_ge1 : ∀ q ∈ S6, (1 : ℝ) ≤ (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ := by
        intro q hq
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
          have : ∀ x ∈ S6, 2 ≤ x := by decide
          exact_mod_cast this q hq
        have hsq : (1 : ℝ) < Real.sqrt (q : ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
        have hinv_pos : 0 < (Real.sqrt (q : ℝ))⁻¹ := inv_pos.mpr (by linarith)
        have hinv_lt1 : (Real.sqrt (q : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq
        exact (one_le_inv₀ (by linarith)).mpr (by linarith)
      have hsub1 : ∏ q ∈ (n.factorial / 2).primeFactors ∩ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ ≤
          ∏ q ∈ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ := by
        have hsdiff : (∏ q ∈ S6 \ ((n.factorial / 2).primeFactors ∩ S6), (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹) *
            (∏ q ∈ (n.factorial / 2).primeFactors ∩ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹) =
            ∏ q ∈ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ :=
          Finset.prod_sdiff Finset.inter_subset_right
        have h1 : 1 ≤ ∏ q ∈ S6 \ ((n.factorial / 2).primeFactors ∩ S6), (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ := by
          calc (1 : ℝ) = ∏ _q ∈ S6 \ ((n.factorial / 2).primeFactors ∩ S6), (1 : ℝ) := by rw [Finset.prod_const_one]
            _ ≤ ∏ q ∈ S6 \ ((n.factorial / 2).primeFactors ∩ S6), (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ :=
              finset_prod_le_prod_nonneg (fun _ _ => zero_le_one) (fun q hq => hS6_ge1 q (Finset.mem_sdiff.mp hq).1)
        have h2 : 0 ≤ ∏ q ∈ (n.factorial / 2).primeFactors ∩ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ :=
          Finset.prod_nonneg (fun q hq => le_trans zero_le_one (hS6_ge1 q (Finset.mem_inter.mp hq).2))
        rw [← hsdiff]
        exact le_mul_of_one_le_left h2 h1
      have hS6_num : ∏ q ∈ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ ≤ 50 := by
        have hb : ∀ (q : ℕ) (c : ℝ), (0 : ℝ) < c → c ^ 2 ≤ (q : ℝ) → 1 < c →
            (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ ≤ c / (c - 1) := by
          intro q c hc hsq hc1
          have h1 : c ≤ Real.sqrt (q : ℝ) := (Real.le_sqrt hc.le (by positivity)).mpr hsq
          have h2 : (Real.sqrt (q : ℝ))⁻¹ ≤ c⁻¹ := inv_anti₀ hc h1
          have h3 : 1 - c⁻¹ ≤ 1 - (Real.sqrt (q : ℝ))⁻¹ := by linarith
          have h4 : 0 < 1 - c⁻¹ := by
            have : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc1; linarith
          have h5 := inv_anti₀ h4 h3
          have heq : (1 - c⁻¹)⁻¹ = c / (c - 1) := by field_simp [hc.ne', (show c - 1 ≠ 0 by linarith)]
          rwa [heq] at h5
        have h2' := hb 2 (141 / 100) (by norm_num) (by norm_num) (by norm_num)
        have h3' := hb 3 (173 / 100) (by norm_num) (by norm_num) (by norm_num)
        have h5' := hb 5 (223 / 100) (by norm_num) (by norm_num) (by norm_num)
        have h7' := hb 7 (264 / 100) (by norm_num) (by norm_num) (by norm_num)
        have h11' := hb 11 (331 / 100) (by norm_num) (by norm_num) (by norm_num)
        have h13' := hb 13 (360 / 100) (by norm_num) (by norm_num) (by norm_num)
        have hS6_expand : ∏ q ∈ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ =
            ((1 - (Real.sqrt 2)⁻¹)⁻¹ * (1 - (Real.sqrt 3)⁻¹)⁻¹ *
            ((1 - (Real.sqrt 5)⁻¹)⁻¹ * (1 - (Real.sqrt 7)⁻¹)⁻¹)) *
            ((1 - (Real.sqrt 11)⁻¹)⁻¹ * (1 - (Real.sqrt 13)⁻¹)⁻¹) := by
          simp only [S6]
          norm_num [Finset.prod_insert, Finset.prod_singleton]
          ring
        rw [hS6_expand]
        have hnn : ∀ q : ℕ, 2 ≤ q → 0 ≤ (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ := fun q hq => by
          have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          have : (1 : ℝ) < Real.sqrt (q : ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
          have : (Real.sqrt (q : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
          exact inv_nonneg.mpr (by linarith)
        have p1 : (1 - (Real.sqrt 2)⁻¹)⁻¹ * (1 - (Real.sqrt 3)⁻¹)⁻¹ ≤ (141 / 41) * (173 / 73) :=
          mul_le_mul (by norm_num at h2'; linarith) (by norm_num at h3'; linarith) (hnn 3 (by norm_num)) (by norm_num)
        have p2 : (1 - (Real.sqrt 5)⁻¹)⁻¹ * (1 - (Real.sqrt 7)⁻¹)⁻¹ ≤ (223 / 123) * (264 / 164) :=
          mul_le_mul (by norm_num at h5'; linarith) (by norm_num at h7'; linarith) (hnn 7 (by norm_num)) (by norm_num)
        have p3 : (1 - (Real.sqrt 11)⁻¹)⁻¹ * (1 - (Real.sqrt 13)⁻¹)⁻¹ ≤ (331 / 231) * (360 / 260) :=
          mul_le_mul (by norm_num at h11'; linarith) (by norm_num at h13'; linarith) (hnn 13 (by norm_num)) (by norm_num)
        have p12 : (1 - (Real.sqrt 2)⁻¹)⁻¹ * (1 - (Real.sqrt 3)⁻¹)⁻¹ *
            ((1 - (Real.sqrt 5)⁻¹)⁻¹ * (1 - (Real.sqrt 7)⁻¹)⁻¹) ≤
            ((141 / 41) * (173 / 73)) * ((223 / 123) * (264 / 164)) :=
          mul_le_mul p1 p2 (mul_nonneg (hnn 5 (by norm_num)) (hnn 7 (by norm_num))) (by norm_num)
        have p123 := mul_le_mul p12 p3 (mul_nonneg (hnn 11 (by norm_num)) (hnn 13 (by norm_num))) (by norm_num)
        linarith
      exact le_trans hsub1 hS6_num
    -- Bound on `(n!/2).primeFactors \ S6`: every prime is `≥ 17`, so factor `≤ 4/3`, count `≤ k`!
    have htail_le : ∏ q ∈ (n.factorial / 2).primeFactors \ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ ≤
        (4 / 3 : ℝ) ^ k := by
      have hcard : ((n.factorial / 2).primeFactors \ S6).card ≤ k := by
        have hsub : (n.factorial / 2).primeFactors \ S6 ⊆
            (Finset.range k).image (fun j => 2 * j + 3) := by
          intro q hq
          rcases Finset.mem_sdiff.mp hq with ⟨hqpf, hqnotS6⟩
          rcases Nat.mem_primeFactors.mp hqpf with ⟨hqp, hqdvd, _⟩
          have hqfac : q ∣ n.factorial := dvd_trans hqdvd (Nat.div_dvd_of_dvd (Nat.prime_two.dvd_factorial.mpr (by omega)))
          have hqle : q ≤ n := hqp.dvd_factorial.mp hqfac
          have hqne2 : q ≠ 2 := fun h => hqnotS6 (by subst h; simp [S6])
          rcases hqp.odd_of_ne_two hqne2 with ⟨j, rfl⟩
          have hj1 : 1 ≤ j := by have := hqp.two_le; omega
          exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        calc ((n.factorial / 2).primeFactors \ S6).card
            ≤ ((Finset.range k).image (fun j => 2 * j + 3)).card := Finset.card_le_card hsub
          _ ≤ (Finset.range k).card := Finset.card_image_le
          _ = k := Finset.card_range k
      have hfac43 : ∀ q ∈ (n.factorial / 2).primeFactors \ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ ≤ 4 / 3 := by
        intro q hq
        rcases Finset.mem_sdiff.mp hq with ⟨hqpf, hqnotS6⟩
        have hqp := (Nat.mem_primeFactors.mp hqpf).1
        have hq17 : 17 ≤ q := by
          by_contra hlt
          have hmem : q ∈ S6 := by
            interval_cases q <;> first | (simp [S6]; done) | (exfalso; revert hqp; decide)
          exact hqnotS6 hmem
        have hsq : (4 : ℝ) ≤ Real.sqrt (q : ℝ) :=
          (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast (show 16 ≤ q by omega))
        have hinv : (Real.sqrt (q : ℝ))⁻¹ ≤ 1 / 4 := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) hsq; norm_num at this; exact this
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) (show (3 / 4 : ℝ) ≤ 1 - (Real.sqrt (q : ℝ))⁻¹ by linarith)
        norm_num at this; exact this
      calc ∏ q ∈ (n.factorial / 2).primeFactors \ S6, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹
          ≤ ∏ _q ∈ (n.factorial / 2).primeFactors \ S6, (4 / 3 : ℝ) :=
            finset_prod_le_prod_nonneg (fun q hq => by
              exact le_trans zero_le_one (hfac_ge1 q (Finset.mem_sdiff.mp hq).1)) hfac43
        _ = (4 / 3 : ℝ) ^ ((n.factorial / 2).primeFactors \ S6).card := by rw [Finset.prod_const]
        _ ≤ (4 / 3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hcard
    exact mul_le_mul hS6_le htail_le
      (Finset.prod_nonneg (fun q hq => le_trans zero_le_one (hfac_ge1 q (Finset.mem_sdiff.mp hq).1)))
      (by norm_num)
  -- Pure `ℕ` induction for `k ≥ 15`: `2 * 10000^2 * 16^k ≤ 9^k * (k! / 2)` (wait: `(50 * (4/3)^k)^2 / (k!/2) ≤ (5/1000)^2`
  -- i.e. `2500 * 16^k / 9^k ≤ (25 / 10^6) * (k! / 2)` ↔ `100000000 * 16^k ≤ 9^k * (k! / 2)` ↔ `200000000 * 16^k ≤ 9^k * k!`!)
  have hfac_nat : 200000000 * 16 ^ k ≤ 9 ^ k * k.factorial := by
    have h15 : ∀ m : ℕ, 15 ≤ m → 200000000 * 16 ^ m ≤ 9 ^ m * m.factorial := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ j hj ih =>
        have hstep : 16 * (9 ^ j * j.factorial) ≤ 9 ^ (j + 1) * (j + 1).factorial := by
          rw [pow_succ, Nat.factorial_succ]
          have h16 : 16 ≤ 9 * (j + 1) := by omega
          calc 16 * (9 ^ j * j.factorial) ≤ (9 * (j + 1)) * (9 ^ j * j.factorial) := Nat.mul_le_mul_right _ h16
            _ = (9 ^ j * 9) * ((j + 1) * j.factorial) := by ring
        calc 200000000 * 16 ^ (j + 1) = 16 * (200000000 * 16 ^ j) := by rw [pow_succ]; ring
          _ ≤ 16 * (9 ^ j * j.factorial) := Nat.mul_le_mul_left 16 ih
          _ ≤ 9 ^ (j + 1) * (j + 1).factorial := hstep
    exact h15 k hk15
  have hB_nat : 100000000 * 16 ^ k ≤ 9 ^ k * (k.factorial / 2) := by
    have h2dvd : 2 ∣ k.factorial := Nat.prime_two.dvd_factorial.mpr (by omega)
    have hmul := Nat.mul_div_cancel' h2dvd
    have h2le : 2 * (100000000 * 16 ^ k) ≤ 2 * (9 ^ k * (k.factorial / 2)) := by
      calc 2 * (100000000 * 16 ^ k) = 200000000 * 16 ^ k := by ring
        _ ≤ 9 ^ k * k.factorial := hfac_nat
        _ = 9 ^ k * (2 * (k.factorial / 2)) := by rw [hmul]
        _ = 2 * (9 ^ k * (k.factorial / 2)) := by ring
    omega
  have hfinal : 50 * ((4 / 3 : ℝ) ^ k) / Real.sqrt ((k.factorial / 2 : ℕ) : ℝ) ≤ 5 / 1000 := by
    have hBposR : (0 : ℝ) < ((k.factorial / 2 : ℕ) : ℝ) := by exact_mod_cast hBpos
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hBposR)]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 50 * ((4 / 3 : ℝ) ^ k)),
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 1000),
        ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    have h9pos : (0 : ℝ) < (9 : ℝ) ^ k := by positivity
    have hlhs : (50 * ((4 / 3 : ℝ) ^ k)) ^ (2 : ℕ) = 2500 * ((16 : ℝ) ^ k / (9 : ℝ) ^ k) := by
      rw [mul_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, pow_mul]
      norm_num
    rw [hlhs]
    have hR : (100000000 : ℝ) * (16 : ℝ) ^ k ≤ (9 : ℝ) ^ k * ((k.factorial / 2 : ℕ) : ℝ) := by exact_mod_cast hB_nat
    have hdiv := (div_le_iff₀ h9pos).mpr (show (100000000 : ℝ) * (16 : ℝ) ^ k ≤ ((k.factorial / 2 : ℕ) : ℝ) * (9 : ℝ) ^ k by linarith)
    rw [mul_div_assoc] at hdiv
    linarith
  calc ∑ m ∈ D_prim, ((m : ℝ)⁻¹)
      ≤ (Real.sqrt ((k.factorial / 2 : ℕ) : ℝ))⁻¹ * ∑ d ∈ (n.factorial / 2).divisors, (Real.sqrt (d : ℝ))⁻¹ := h1
    _ ≤ (Real.sqrt ((k.factorial / 2 : ℕ) : ℝ))⁻¹ * (50 * ((4 / 3 : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_left (le_trans h2 hprod_le) (by positivity)
    _ = 50 * ((4 / 3 : ℝ) ^ k) / Real.sqrt ((k.factorial / 2 : ℕ) : ℝ) := by rw [div_eq_mul_inv]; ring
    _ ≤ 5 / 1000 := hfinal

/-- Helper for `17 ≤ n ≤ 28`: rational `r4` upper bounds for `q^(-1/4)` (`q ≤ 23`). -/
def r4Num (q : ℕ) : ℕ :=
  if q = 2 then 85 else if q = 3 then 76 else if q = 5 then 67
  else if q = 7 then 62 else if q = 11 then 55 else if q = 13 then 53
  else if q = 17 then 50 else if q = 19 then 48 else 46

lemma r4_bound {q : ℕ} (hq : q.Prime) (hq28 : q ≤ 28) :
    ((q : ℝ) ^ (-(1 : ℝ) / 4)) ≤ (r4Num q : ℝ) / 100 := by
  have hsmall : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
    interval_cases q <;> first | (simp; done) | (exfalso; revert hq; decide)
  have hgen : ∀ (a b : ℕ), 0 < a → 0 < b → (100 : ℝ) ^ (4 : ℕ) ≤ (a : ℝ) * (b : ℝ) ^ (4 : ℕ) →
      ((a : ℝ) ^ (-(1 : ℝ) / 4)) ≤ (b : ℝ) / 100 := by
    intro a b ha hb hineq
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg haR.le, ← one_div]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos haR _) (by norm_num)]
    rw [one_mul]
    have h1 : (100 : ℝ) ≤ ((a : ℝ) * (b : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
      have h := Real.rpow_le_rpow (by positivity) hineq (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_natCast (100 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
      norm_num [Real.rpow_one] at h; exact h
    rw [Real.mul_rpow haR.le (by positivity), ← Real.rpow_natCast (b : ℝ) 4,
        ← Real.rpow_mul hbR.le] at h1
    norm_num [Real.rpow_one] at h1
    rw [mul_comm] at h1
    exact h1
  rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hgen _ _ (by norm_num) (by norm_num [r4Num]) (by norm_num [r4Num])

/-- Fixed-point upper bound (`scale = 10^6`) on `R_prim` for `n ∈ {17..28}` via truncated `α = 1/4`. -/
def legendreValAux (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < q then 0 else n / q + legendreValAux q fuel (n / q)

def valAltFact (n q : ℕ) : ℕ :=
  let v := legendreValAux q n n
  if q = 2 then v - 1 else v

def truncGeom1000 (r v : ℕ) : ℕ :=
  -- exact ceiling of `1000 * ∑_{j=0}^v (r / 100)^j`
  let sNum := (List.range (v + 1)).foldl (fun acc j => acc + r ^ j * 100 ^ (v - j)) 0
  ceilDiv (1000 * sNum) (100 ^ v)

/-- Certified `⌊(k! / 2)^(3/4)⌋` lower bounds for `k ∈ {9, 10, 11, 12, 13, 14}` (avoids `Nat.sqrt` in kernel `decide`). -/
def b34LB (k : ℕ) : ℕ :=
  if k = 9 then 8791
  else if k = 10 then 49436
  else if k = 11 then 298603
  else if k = 12 then 1925219
  else if k = 13 then 13180677
  else 95396791

lemma b34LB_spec {k : ℕ} (hk9 : 9 ≤ k) (hk14 : k ≤ 14) :
    0 < b34LB k ∧ (b34LB k) ^ 4 ≤ (k.factorial / 2) ^ 3 := by
  interval_cases k <;> decide

def rPrim17_28_scaled (n : ℕ) : ℕ :=
  let ps := primesUpTo (n + 1)
  let prod1000 := ps.foldl (fun acc q => ceilDiv (acc * truncGeom1000 (r4Num q) (valAltFact n q)) 1000) 1000
  let B34 := b34LB ((n + 1) / 2)
  ceilDiv (prod1000 * 1000) B34

/-- Exact `R_prim` scaled bound for `11 ≤ n ≤ 256`! -/
def largestPrimeLe (n : ℕ) : ℕ :=
  (primesUpTo (n + 1)).foldl max 2

/-- Linear-time `O(k)` binomial coefficient (avoids exponential Pascal recursion in kernel `decide`). -/
def fastChooseAux (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChooseAux n k * (n - k) / (k + 1)

private lemma choose_succ_mul (n k : ℕ) :
    Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
  induction n generalizing k with
  | zero => simp [Nat.choose]
  | succ n ih =>
    cases k with
    | zero => simp [Nat.choose]; omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      simp only [Nat.choose]
      by_cases hkn : k + 1 ≤ n
      · have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1]
        have h3 : (Nat.choose n (k + 1) + Nat.choose n (k + 2)) * (k + 2) =
            Nat.choose n (k + 1) * (k + 1) + Nat.choose n (k + 1) + Nat.choose n (k + 2) * (k + 2) := by ring
        rw [h3, h1, h2, hsub2]; ring
      · have hzero1 : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hzero2 : Nat.choose n (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hsub : n + 1 - (k + 1) = 0 := by omega
        rw [hzero1, hzero2, hsub]; simp

lemma fastChooseAux_eq_choose (n k : ℕ) : fastChooseAux n k = Nat.choose n k := by
  induction k with
  | zero => simp [fastChooseAux]
  | succ k ih =>
    simp only [fastChooseAux, ih, ← choose_succ_mul, Nat.mul_div_cancel _ (Nat.succ_pos k)]

def rIntScaled (n p : ℕ) : ℕ :=
  (List.range (n - p)).foldl (fun acc j => acc + ceilDiv fpScale (fastChooseAux n (j + 1))) 0

def rPrimScaled (n p : ℕ) : ℕ :=
  if p + 3 ≤ n then 0
  else if n = 11 then ceilDiv fpScale 2520 + ceilDiv fpScale 362880
  else if n = 12 then ceilDiv fpScale 2520
  else if n = 13 then ceilDiv fpScale 554400 + ceilDiv fpScale 39916800
  else if n = 14 then ceilDiv fpScale 39916800
  else if n = 15 then 0
  else if n ≤ 28 then rPrim17_28_scaled n
  else 5000

def checkB1At (n : ℕ) : Bool :=
  let p := largestPrimeLe n
  decide (piScaled p * (sScaled p + rIntScaled n p + rPrimScaled n p + ceilDiv fpScale (p - 1)) <
    fpScale * fpScale)

lemma check_B1_11_to_74 :
    allRangePow2 (fun n => if decide (n ≤ 74) then checkB1At n else true) 6 11 = true := by decide

lemma check_B1_75_to_138 :
    allRangePow2 (fun n => if decide (n ≤ 138) then checkB1At n else true) 6 75 = true := by decide

lemma check_B1_139_to_202 :
    allRangePow2 (fun n => if decide (n ≤ 202) then checkB1At n else true) 6 139 = true := by decide

set_option maxRecDepth 2048 in
lemma check_B1_203_to_256 :
    allRangePow2 (fun n => if decide (n ≤ 256) then checkB1At n else true) 6 203 = true := by decide

/-- Fast structural-recursion integer sqrt lower bound and log₂ upper bound for `16 ≤ q ≤ 257`
(avoids well-founded `Nat.sqrt`/`Nat.log` in kernel `decide`). -/
def sqrtLB (q : ℕ) : ℕ :=
  ((List.range 17).filter (fun s => decide (s * s ≤ q))).foldl max 1

lemma sqrtLB_spec {q : ℕ} (hq : 1 ≤ q) :
    0 < sqrtLB q ∧ (sqrtLB q) ^ 2 ≤ q := by
  have hfold : ∀ (L : List ℕ) (init : ℕ),
      (0 < init ∧ init * init ≤ q) → (∀ s ∈ L, s * s ≤ q) →
      0 < L.foldl max init ∧ L.foldl max init * L.foldl max init ≤ q := by
    intro L
    induction L with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hL
      simp only [List.foldl_cons]
      have hx : x * x ≤ q := hL x List.mem_cons_self
      have hmax : 0 < max init x ∧ max init x * max init x ≤ q := by
        rcases le_total init x with h | h
        · rw [max_eq_right h]; exact ⟨lt_of_lt_of_le hi.1 h, hx⟩
        · rw [max_eq_left h]; exact hi
      exact ih (max init x) hmax (fun s hs => hL s (List.mem_cons_of_mem x hs))
  have h := hfold ((List.range 17).filter (fun s => decide (s * s ≤ q))) 1
    ⟨Nat.zero_lt_one, by omega⟩
    (fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2)
  exact ⟨h.1, by rw [sq]; exact h.2⟩

def log2UB (q : ℕ) : ℕ :=
  if q < 32 then 4 else if q < 64 then 5 else if q < 128 then 6 else if q < 256 then 7 else 8

lemma log2_le_log2UB {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 511) : Nat.log 2 q ≤ log2UB q := by
  have hle : ∀ k : ℕ, q < 2 ^ (k + 1) → Nat.log 2 q ≤ k := by
    intro k hqk
    by_contra hgt
    have hk1 : k + 1 ≤ Nat.log 2 q := by omega
    have hpow : 2 ^ (k + 1) ≤ 2 ^ Nat.log 2 q := Nat.pow_le_pow_right (by norm_num) hk1
    have hself : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 (by omega)
    omega
  unfold log2UB
  split_ifs <;> apply hle <;> omega

/-- Pure kernel `decide` check for Theorem B2 (`11 ≤ p ≤ 251`):
both Case a (`q = p - 1`, `p ≥ 17`) and Case c (`q ≥ 25` for `p ∈ {11, 13}`, `q ≥ p + 1` for `p ≥ 17`). -/
def rPSL2aScaled (q : ℕ) : ℕ :=
  let sq := sqrtLB q
  ceilDiv (2 * fpScale) (q * (q - 1)) + ceilDiv (2 * fpScale) (q * sq) +
    ceilDiv ((log2UB q + 1) * fpScale) (q * q)

def rPSL2cScaled (q : ℕ) : ℕ :=
  ceilDiv fpScale (q + 1) + rPSL2aScaled q

lemma check_B2_a_17_to_251 :
    allRangePow2 (fun p =>
      if decide (p ≤ 256) && fastPrime p then
        decide (piScaled p * (sScaled p + rPSL2aScaled (p - 1) + ceilDiv fpScale (p - 1)) <
          fpScale * fpScale)
      else true) 8 17 = true := by decide

lemma check_B2_c_11_to_251 :
    allRangePow2 (fun p =>
      if decide (p ≤ 256) && fastPrime p then
        let q := if p ≤ 13 then 25 else p + 1
        decide (piScaled p * (sScaled p + rPSL2cScaled q + ceilDiv fpScale (p - 1)) <
          fpScale * fpScale)
      else true) 8 11 = true := by decide

/-- Elementary inductive proof of Legendre's recurrence:
`(n!).factorization q = n / q + ((n / q)!).factorization q`. -/
private lemma factorization_factorial_rec {q : ℕ} (hq : q.Prime) (n : ℕ) :
    n.factorial.factorization q = n / q + (n / q).factorial.factorization q := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)]
    simp only [Finsupp.coe_add, Pi.add_apply, ih]
    by_cases hqdiv : q ∣ m + 1
    · rcases hqdiv with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · omega
        · exact h
      have hdiv_succ : (m + 1) / q = k := by
        rw [hk, Nat.mul_div_cancel_left k hq.pos]
      have hdiv_m : m / q = k - 1 := by
        have hqpos : 0 < q := hq.pos
        have hm : m = q * (k - 1) + (q - 1) := by
          have hqk : q * k = q * (k - 1) + q := by
            have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
            conv_lhs => rw [hk1]
            rw [mul_add, mul_one]
          omega
        rw [hm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt (by omega : q - 1 < q), add_zero]
      have hfac_m1 : (m + 1).factorization q = 1 + k.factorization q := by
        rw [hk, Nat.factorization_mul hq.ne_zero hk_pos.ne']
        simp [hq.factorization_self]
      have hfac_k : k.factorial.factorization q = k.factorization q + (k - 1).factorial.factorization q := by
        have hkeq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
        conv_lhs => rw [hkeq, Nat.factorial_succ]
        rw [Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
        simp [← hkeq]
      rw [hdiv_succ, hdiv_m, hfac_m1, hfac_k]
      omega
    · have hdiv_eq : (m + 1) / q = m / q := by
        have hqpos : 0 < q := hq.pos
        have hmod := Nat.div_add_mod m q
        have hlt := Nat.mod_lt m hqpos
        have hne : m % q + 1 ≠ q := by
          intro heq; apply hqdiv; exact ⟨m / q + 1, by rw [mul_add, mul_one]; omega⟩
        have hlt' : m % q + 1 < q := by omega
        have hm1 : m + 1 = q * (m / q) + (m % q + 1) := by omega
        rw [hm1, Nat.mul_add_div hqpos, Nat.div_eq_of_lt hlt', add_zero]
      have hfac0 : (m + 1).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqdiv
      rw [hdiv_eq, hfac0, zero_add]

/-- Soundness of `legendreValAux`: equals `(n !).factorization q` for prime `q`. -/
lemma legendreValAux_eq_factorization {q : ℕ} (hq : q.Prime) :
    ∀ fuel n : ℕ, n ≤ fuel → legendreValAux q fuel n = n.factorial.factorization q := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0; simp [legendreValAux]
  | succ f ih =>
    intro n hn
    unfold legendreValAux
    split_ifs with hlt
    · symm
      have hnd : ¬ q ∣ n.factorial := fun hd => by
        have := hq.dvd_factorial.mp hd; omega
      exact Nat.factorization_eq_zero_of_not_dvd hnd
    · push Not at hlt
      have hdiv_lt : n / q < n := Nat.div_lt_self (lt_of_lt_of_le hq.pos hlt) hq.one_lt
      rw [ih (n / q) (by omega), ← factorization_factorial_rec hq n]

/-- Soundness of `rPrim17_28_scaled n`: for `17 ≤ n ≤ 28`, any `D_prim` of divisors of `n! / 2`
all `≥ ⌊(n + 1)/2⌋! / 2` satisfies `∑_{m ∈ D_prim} 1/m ≤ rPrim17_28_scaled n / fpScale`! -/
lemma R_prim_le_17_28_scaled {n : ℕ} (hn17 : 17 ≤ n) (hn28 : n ≤ 28) {D_prim : Finset ℕ}
    (hD_dvd : ∀ m ∈ D_prim, m ∣ n.factorial / 2)
    (hD_ge : ∀ m ∈ D_prim, ((n + 1) / 2).factorial / 2 ≤ m) :
    ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ (rPrim17_28_scaled n : ℝ) / (fpScale : ℝ) := by
  have h2dvd : 2 ∣ n.factorial := Nat.prime_two.dvd_factorial.mpr (by omega)
  have hfac_pos : 0 < n.factorial / 2 := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) h2dvd) (by norm_num)
  set B := ((n + 1) / 2).factorial / 2
  have hB_pos : 0 < B := by
    have h2 : 2 ∣ ((n + 1) / 2).factorial := Nat.prime_two.dvd_factorial.mpr (by omega)
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) h2) (by norm_num)
  set B34 := b34LB ((n + 1) / 2)
  have hB34_spec := b34LB_spec (show 9 ≤ (n + 1) / 2 by omega) (show (n + 1) / 2 ≤ 14 by omega)
  have hB34_pos : 0 < B34 := hB34_spec.1
  have hB34_le : (B34 : ℝ) ≤ (B : ℝ) ^ ((3 : ℝ) / 4) := by
    have h4 : (B34 : ℝ) ^ (4 : ℕ) ≤ (B : ℝ) ^ (3 : ℕ) := by exact_mod_cast hB34_spec.2
    have h5 := Real.rpow_le_rpow (by positivity) h4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast (B34 : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg B34),
        ← Real.rpow_natCast (B : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg B)] at h5
    norm_num [Real.rpow_one] at h5; exact h5
  -- Step 1: `∑_{m ∈ D_prim} m⁻¹ ≤ B34⁻¹ * ∑_{d ∣ n!/2} d^(-1/4)`
  have hstep1 : ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤
      (B34 : ℝ)⁻¹ * ∑ d ∈ (n.factorial / 2).divisors, ((d : ℝ) ^ (-(1 : ℝ) / 4)) := by
    rw [Finset.mul_sum]
    have hsub : D_prim ⊆ (n.factorial / 2).divisors := fun m hm =>
      Nat.mem_divisors.mpr ⟨hD_dvd m hm, hfac_pos.ne'⟩
    calc ∑ m ∈ D_prim, ((m : ℝ)⁻¹)
        ≤ ∑ m ∈ D_prim, (B34 : ℝ)⁻¹ * ((m : ℝ) ^ (-(1 : ℝ) / 4)) := by
          apply Finset.sum_le_sum; intro m hm
          have hmge : (B : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hD_ge m hm)
          have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
          have hmposR : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hBposR hmge
          have h34 : (B34 : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 4) :=
            le_trans hB34_le (Real.rpow_le_rpow hBposR.le hmge (by norm_num))
          have hinv : ((m : ℝ) ^ ((3 : ℝ) / 4))⁻¹ ≤ (B34 : ℝ)⁻¹ :=
            inv_anti₀ (by exact_mod_cast hB34_pos) h34
          have hsplit_m : ((m : ℝ)⁻¹) = ((m : ℝ) ^ ((3 : ℝ) / 4))⁻¹ * ((m : ℝ) ^ (-(1 : ℝ) / 4)) := by
            rw [← Real.rpow_neg hmposR.le, ← Real.rpow_add hmposR]
            norm_num
            exact (Real.rpow_neg_one (m : ℝ)).symm
          rw [hsplit_m]
          exact mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hmposR.le _)
      _ ≤ ∑ d ∈ (n.factorial / 2).divisors, (B34 : ℝ)⁻¹ * ((d : ℝ) ^ (-(1 : ℝ) / 4)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  -- Step 2: Apply `sum_divisors_inv_fourth_le` with `r4 q = (r4Num q : ℝ) / 100`
  have hpf_eq : (n.factorial / 2).primeFactors = (primesUpTo (n + 1)).toFinset := by
    ext q
    simp only [Nat.mem_primeFactors, List.mem_toFinset, mem_primesUpTo_iff (by omega : n + 1 ≤ 2209)]
    constructor
    · rintro ⟨hqp, hqdvd, _⟩
      have hqfac : q ∣ n.factorial := dvd_trans hqdvd (Nat.div_dvd_of_dvd h2dvd)
      exact ⟨Nat.lt_succ_of_le (hqp.dvd_factorial.mp hqfac), hqp⟩
    · rintro ⟨hlt, hqp⟩
      refine ⟨hqp, ?_, hfac_pos.ne'⟩
      have hqle : q ≤ n := Nat.lt_succ_iff.mp hlt
      by_cases hq2 : q = 2
      · subst hq2
        have h4 : 4 ∣ n.factorial := by
          have h4_aux : ∀ m : ℕ, 4 ≤ m → 4 ∣ m.factorial := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => norm_num [Nat.factorial]
            | succ k _ ih => rw [Nat.factorial_succ]; exact dvd_mul_of_dvd_right ih _
          exact h4_aux n (by omega)
        rcases h4 with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      · have hcop : Nat.Coprime q 2 := (Nat.coprime_primes hqp Nat.prime_two).mpr hq2
        have hqfac : q ∣ 2 * (n.factorial / 2) := (Nat.mul_div_cancel' h2dvd).symm ▸ (hqp.dvd_factorial.mpr hqle)
        exact hcop.dvd_of_dvd_mul_left hqfac
  have hfac_val : ∀ q ∈ (n.factorial / 2).primeFactors, (n.factorial / 2).factorization q = valAltFact n q := by
    intro q hq
    have hqp := (Nat.mem_primeFactors.mp hq).1
    have hmul : 2 * (n.factorial / 2) = n.factorial := Nat.mul_div_cancel' h2dvd
    have hadd : (2 : ℕ).factorization q + (n.factorial / 2).factorization q = n.factorial.factorization q := by
      rw [← hmul, Nat.factorization_mul (by norm_num) hfac_pos.ne']
      simp
    unfold valAltFact
    dsimp only
    rw [legendreValAux_eq_factorization hqp n n (le_refl n)]
    split_ifs with hq2
    · subst hq2
      rw [Nat.Prime.factorization_self Nat.prime_two] at hadd
      omega
    · have h0 : (2 : ℕ).factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd))
      omega
  have hstep2 := sum_divisors_inv_fourth_le (n.factorial / 2) hfac_pos (fun q => (r4Num q : ℝ) / 100)
    (fun q hq => by
      have hqp := (Nat.mem_primeFactors.mp hq).1
      have hqle : q ≤ n := hqp.dvd_factorial.mp (dvd_trans (Nat.mem_primeFactors.mp hq).2.1 (Nat.div_dvd_of_dvd h2dvd))
      exact r4_bound hqp (by omega))
    (fun q _ => by positivity)
  -- Step 3: Each truncated geometric factor `≤ truncGeom1000 / 1000`
  have hgeom_le : ∀ r v : ℕ,
      ∑ j ∈ Finset.range (v + 1), ((r : ℝ) / 100) ^ j ≤ (truncGeom1000 r v : ℝ) / 1000 := by
    intro r v
    have hfold : ∀ (L : List ℕ) (init : ℕ),
        L.foldl (fun acc j => acc + r ^ j * 100 ^ (v - j)) init =
        init + (L.map (fun j => r ^ j * 100 ^ (v - j))).sum := by
      intro L; induction L with
      | nil => intro init; simp
      | cons x xs ih => intro init; simp [ih, add_assoc]
    have hsum_eq : ∑ j ∈ Finset.range (v + 1), ((r : ℝ) / 100) ^ j =
        (((List.range (v + 1)).foldl (fun acc j => acc + r ^ j * 100 ^ (v - j)) 0 : ℕ) : ℝ) /
        ((100 ^ v : ℕ) : ℝ) := by
      rw [hfold, zero_add, ← sum_toFinset_eq_map_sum (List.range (v + 1)) (fun j => r ^ j * 100 ^ (v - j)) List.nodup_range]
      have hto : (List.range (v + 1)).toFinset = Finset.range (v + 1) := by ext x; simp
      rw [hto, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hjv : j ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [div_pow]; push_cast
      have h100 : (100 : ℝ) ^ v = (100 : ℝ) ^ j * (100 : ℝ) ^ (v - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjv]
      rw [h100]
      exact (mul_div_mul_right ((r : ℝ) ^ j) ((100 : ℝ) ^ j) (pow_ne_zero (v - j) (by norm_num))).symm
    rw [hsum_eq]
    unfold truncGeom1000
    have hpos : 0 < 100 ^ v := pow_pos (by norm_num) v
    have hdiv := div_le_ceilDiv_real (a := 1000 * (List.range (v + 1)).foldl
      (fun acc j => acc + r ^ j * 100 ^ (v - j)) 0) hpos
    push_cast at hdiv ⊢
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at hdiv
    linarith
  -- Step 4: Product foldl upper bound (scaled by 1000)
  have hprod_bound : ∀ (L : List ℕ) (init : ℕ) (x : ℝ), 0 ≤ x → x ≤ (init : ℝ) / 1000 →
      x * (L.map (fun (q : ℕ) => (truncGeom1000 (r4Num q) (valAltFact n q) : ℝ) / 1000)).prod ≤
      ((L.foldl (fun (acc q : ℕ) => ceilDiv (acc * truncGeom1000 (r4Num q) (valAltFact n q)) 1000) init : ℕ) : ℝ) / 1000 := by
    intro L; induction L with
    | nil => intro init x _ hx; simpa using hx
    | cons q qs ih =>
      intro init x hxnn hx
      set f := truncGeom1000 (r4Num q) (valAltFact n q)
      have hstep : x * ((f : ℝ) / 1000) ≤ (ceilDiv (init * f) 1000 : ℝ) / 1000 := by
        have h1 : x * ((f : ℝ) / 1000) ≤ ((init : ℝ) / 1000) * ((f : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
        have h1' : ((init : ℝ) / 1000) * ((f : ℝ) / 1000) = ((init : ℝ) * (f : ℝ) / 1000) / 1000 := by ring
        have h2 := div_le_ceilDiv_real (a := init * f) (b := 1000) (by norm_num)
        push_cast at h2
        calc x * ((f : ℝ) / 1000) ≤ ((init : ℝ) * (f : ℝ) / 1000) / 1000 := h1' ▸ h1
          _ ≤ (ceilDiv (init * f) 1000 : ℝ) / 1000 := div_le_div_of_nonneg_right h2 (by norm_num)
      simp only [List.map_cons, List.prod_cons, List.foldl_cons]
      rw [← mul_assoc]
      exact ih (ceilDiv (init * f) 1000) (x * ((f : ℝ) / 1000)) (mul_nonneg hxnn (by positivity)) hstep
  set prod1000 := (primesUpTo (n + 1)).foldl
    (fun acc q => ceilDiv (acc * truncGeom1000 (r4Num q) (valAltFact n q)) 1000) 1000
  have hstep3 : ∏ q ∈ (n.factorial / 2).primeFactors,
      ∑ j ∈ Finset.range ((n.factorial / 2).factorization q + 1), ((r4Num q : ℝ) / 100) ^ j ≤
      (prod1000 : ℝ) / 1000 := by
    calc ∏ q ∈ (n.factorial / 2).primeFactors,
          ∑ j ∈ Finset.range ((n.factorial / 2).factorization q + 1), ((r4Num q : ℝ) / 100) ^ j
        ≤ ∏ q ∈ (n.factorial / 2).primeFactors, (truncGeom1000 (r4Num q) (valAltFact n q) : ℝ) / 1000 := by
          apply finset_prod_le_prod_nonneg
          · intro _ _; exact Finset.sum_nonneg (fun _ _ => by positivity)
          · intro q hq; rw [hfac_val q hq]; exact hgeom_le (r4Num q) (valAltFact n q)
      _ = ((primesUpTo (n + 1)).map (fun q => (truncGeom1000 (r4Num q) (valAltFact n q) : ℝ) / 1000)).prod := by
          rw [hpf_eq, ← prod_toFinset_eq_map_prod (primesUpTo (n + 1)) (fun q => (truncGeom1000 (r4Num q) (valAltFact n q) : ℝ) / 1000) (primesUpTo_nodup (n + 1))]
      _ ≤ (prod1000 : ℝ) / 1000 := by
          rw [← one_mul ((primesUpTo (n + 1)).map (fun q => (truncGeom1000 (r4Num q) (valAltFact n q) : ℝ) / 1000)).prod]
          exact hprod_bound (primesUpTo (n + 1)) 1000 1 zero_le_one (by norm_num)
  have hstep4 : (B34 : ℝ)⁻¹ * ((prod1000 : ℝ) / 1000) ≤ (rPrim17_28_scaled n : ℝ) / (fpScale : ℝ) := by
    unfold rPrim17_28_scaled
    have hdiv := div_le_ceilDiv_real (a := prod1000 * 1000) hB34_pos
    push_cast at hdiv
    have hB34R : (0 : ℝ) < (B34 : ℝ) := by exact_mod_cast hB34_pos
    have h1 : (B34 : ℝ)⁻¹ * ((prod1000 : ℝ) / 1000) = ((prod1000 : ℝ) * 1000 / (B34 : ℝ)) / (fpScale : ℝ) := by
      unfold fpScale; push_cast; rw [inv_eq_one_div]; field_simp [hB34R.ne']; try ring
    rw [h1]
    exact div_le_div_of_nonneg_right hdiv (by norm_num [fpScale])
  exact le_trans hstep1 (le_trans (mul_le_mul_of_nonneg_left (le_trans hstep2 hstep3) (by positivity)) hstep4)

/-- Soundness of `largestPrimeLe`: for `2 ≤ n ≤ 256`, `largestPrimeLe n` is the largest prime `≤ n`! -/
lemma largestPrimeLe_spec {n p : ℕ} (hn2 : 2 ≤ n) (hn256 : n ≤ 256)
    (hp : p.Prime) (hpn : p ≤ n) (hmax : ∀ q : ℕ, q.Prime → q ≤ n → q ≤ p) :
    largestPrimeLe n = p := by
  have hfold_mem : ∀ (L : List ℕ) (init : ℕ),
      (∀ q ∈ L, q ≤ p) → init ≤ p → L.foldl max init ≤ p := by
    intro L; induction L with
    | nil => intro init _ hi; exact hi
    | cons x xs ih =>
      intro init hL hi; simp only [List.foldl_cons]
      exact ih (max init x) (fun q hq => hL q (List.mem_cons_of_mem x hq))
        (max_le hi (hL x List.mem_cons_self))
  have hfold_ge : ∀ (L : List ℕ) (init : ℕ), ∀ q ∈ L, q ≤ L.foldl max init := by
    intro L; induction L with
    | nil => intro init q hq; simp at hq
    | cons x xs ih =>
      intro init q hq; simp only [List.foldl_cons, List.mem_cons] at hq ⊢
      rcases hq with rfl | hqxs
      · have hmono : ∀ (M : List ℕ) (a : ℕ), a ≤ M.foldl max a := by
          intro M; induction M with
          | nil => intro a; exact le_refl a
          | cons y ys ihM => intro a; simp only [List.foldl_cons]; exact le_trans (le_max_left a y) (ihM _)
        exact le_trans (le_max_right init q) (hmono xs _)
      · exact ih (max init x) q hqxs
  unfold largestPrimeLe
  apply le_antisymm
  · exact hfold_mem (primesUpTo (n + 1)) 2
      (fun q hq => by
        rcases (mem_primesUpTo_iff (by omega)).mp hq with ⟨hlt, hqp⟩
        exact hmax q hqp (Nat.lt_succ_iff.mp hlt))
      hp.two_le
  · exact hfold_ge (primesUpTo (n + 1)) 2 p ((mem_primesUpTo_iff (by omega)).mpr ⟨by omega, hp⟩)

/-- **Complete Theorem B1 Numeric Closure (ALL `n ≥ 11`, ZERO GAP!):**
Let `n ≥ 11`, let `p` be the largest prime `≤ n`, and let `D_prim` be the finite set of `p'`-index
primitive maximal subgroup indices of `A_n`, satisfying:
- for `n ≥ p + 3`: `D_prim = ∅` (Jordan 1873),
- for `n ∈ {11..15}`: `∑_{m ∈ D_prim} 1/m ≤ R_prim_exact(n)` (classical primitive list),
- for `n ≥ 17`: every `m ∈ D_prim` divides `n!/2` and satisfies `⌊(n+1)/2⌋!/2 ≤ m` (Bochert 1889).
Then `Pi_p p * (S_p p + ∑_{k=1}^{n-p} 1/C(n, k) + ∑_{m ∈ D_prim} 1/m + 1/(p - 1)) < 1`! -/
theorem theoremB1_all_n {n p : ℕ} (hn11 : 11 ≤ n) (hp : p.Prime) (hpn : p ≤ n)
    (hpmax : ∀ q : ℕ, q.Prime → q ≤ n → q ≤ p)
    {D_prim : Finset ℕ}
    (hJord : p + 3 ≤ n → D_prim = ∅)
    (h11 : n = 11 → ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ 1 / 2520 + 1 / 362880)
    (h12 : n = 12 → ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ 1 / 2520)
    (h13 : n = 13 → ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ 1 / 554400 + 1 / 39916800)
    (h14 : n = 14 → ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ 1 / 39916800)
    (h15 : n = 15 → D_prim = ∅)
    (hBochert_dvd : 17 ≤ n → ∀ m ∈ D_prim, m ∣ n.factorial / 2)
    (hBochert_ge : 17 ≤ n → ∀ m ∈ D_prim, ((n + 1) / 2).factorial / 2 ≤ m) :
    Pi_p p * (S_p p + (∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹)) +
      (∑ m ∈ D_prim, ((m : ℝ)⁻¹)) + 1 / ((p : ℝ) - 1)) < 1 := by
  -- By Bertrand's postulate, `n < 2 * p` (since there exists a prime in `(n / 2, n]`!)
  have hn2p : n < 2 * p := by
    obtain ⟨q, hqp, hqlo, hqhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
    have hq_le_n : q ≤ n := by omega
    have hqp_le := hpmax q hqp hq_le_n
    omega
  by_cases hn257 : 257 ≤ n
  · -- Largest prime `p ≤ n`: since `257` is prime and `257 ≤ n`, `257 ≤ p`!
    have hp257 : 257 ≤ p := hpmax 257 (by norm_num) hn257
    have hRp : ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ 1 / (n : ℝ) :=
      R_prim_An_analytic_le hn257 (hBochert_dvd (by omega)) (hBochert_ge (by omega))
    exact theoremB1_analytic_tail hp hp257 hpn hn2p hRp
  · -- Finite window `11 ≤ n ≤ 256`!
    have hp_eq : largestPrimeLe n = p := largestPrimeLe_spec (by omega) (by omega) hp hpn hpmax
    have hchk : checkB1At n = true := by
      by_cases h74 : n ≤ 74
      · have h := allRangePow2_sound 6 11 check_B1_11_to_74 n hn11 (by omega)
        rwa [if_pos (decide_eq_true h74)] at h
      · by_cases h138 : n ≤ 138
        · have h := allRangePow2_sound 6 75 check_B1_75_to_138 n (by omega) (by omega)
          rwa [if_pos (decide_eq_true h138)] at h
        · by_cases h202 : n ≤ 202
          · have h := allRangePow2_sound 6 139 check_B1_139_to_202 n (by omega) (by omega)
            rwa [if_pos (decide_eq_true h202)] at h
          · have h := allRangePow2_sound 6 203 check_B1_203_to_256 n (by omega) (by omega)
            rwa [if_pos (decide_eq_true (by omega))] at h
    unfold checkB1At at hchk
    dsimp only at hchk
    rw [hp_eq] at hchk
    have hnat_chk := of_decide_eq_true hchk
    have hnat_chk' : piScaled p * (sScaled p + (rIntScaled n p + rPrimScaled n p) + ceilDiv fpScale (p - 1)) * 1 <
        1 * fpScale * fpScale := by linarith
    -- Bound `R_int ≤ rIntScaled n p / fpScale`
    have hRint_le : ∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹) ≤
        (rIntScaled n p : ℝ) / (fpScale : ℝ) := by
      have hfold : ∀ (L : List ℕ) (init : ℕ),
          L.foldl (fun acc j => acc + ceilDiv fpScale (fastChooseAux n (j + 1))) init =
          init + (L.map (fun j => ceilDiv fpScale (fastChooseAux n (j + 1)))).sum := by
        intro L; induction L with
        | nil => intro init; simp
        | cons x xs ih => intro init; simp [ih, add_assoc]
      unfold rIntScaled
      rw [hfold, zero_add, ← sum_toFinset_eq_map_sum (List.range (n - p))
        (fun j => ceilDiv fpScale (fastChooseAux n (j + 1))) List.nodup_range]
      have hto : (List.range (n - p)).toFinset = Finset.range (n - p) := by ext x; simp
      rw [hto, Nat.cast_sum, Finset.sum_div]
      -- Biject `Icc 1 (n - p)` with `range (n - p)` via `j ↦ j + 1`
      have hbij : ∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹) =
          ∑ j ∈ Finset.range (n - p), ((Nat.choose n (j + 1) : ℝ)⁻¹) := by
        symm
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
        · intro a _ b _ h; omega
        · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hbij]
      apply Finset.sum_le_sum
      intro j hj
      rw [fastChooseAux_eq_choose]
      have hjle : j + 1 ≤ n := by have := Finset.mem_range.mp hj; omega
      have hpos : 0 < Nat.choose n (j + 1) := Nat.choose_pos hjle
      have hdiv := div_le_ceilDiv_real (a := fpScale) hpos
      have heq : ((Nat.choose n (j + 1) : ℝ)⁻¹) = ((fpScale : ℝ) / (Nat.choose n (j + 1) : ℝ)) / (fpScale : ℝ) := by
        field_simp [show (fpScale : ℝ) ≠ 0 by norm_num [fpScale]]; try ring
      rw [heq]
      exact div_le_div_of_nonneg_right hdiv (by norm_num [fpScale])
    -- Bound `R_prim ≤ rPrimScaled n p / fpScale`
    have hRprim_le : ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ (rPrimScaled n p : ℝ) / (fpScale : ℝ) := by
      unfold rPrimScaled
      split_ifs with hJ h11' h12' h13' h14' h15' h28'
      · rw [hJord hJ, Finset.sum_empty]; norm_num
      · have h := h11 h11'
        have hc1 := div_le_ceilDiv_real (a := fpScale) (b := 2520) (by norm_num)
        have hc2 := div_le_ceilDiv_real (a := fpScale) (b := 362880) (by norm_num)
        unfold fpScale at hc1 hc2 ⊢
        push_cast at hc1 hc2 ⊢
        rw [add_div]
        linarith
      · have h := h12 h12'
        have hc1 := div_le_ceilDiv_real (a := fpScale) (b := 2520) (by norm_num)
        unfold fpScale at hc1 ⊢
        push_cast at hc1 ⊢
        linarith
      · have h := h13 h13'
        have hc1 := div_le_ceilDiv_real (a := fpScale) (b := 554400) (by norm_num)
        have hc2 := div_le_ceilDiv_real (a := fpScale) (b := 39916800) (by norm_num)
        unfold fpScale at hc1 hc2 ⊢
        push_cast at hc1 hc2 ⊢
        rw [add_div]
        linarith
      · have h := h14 h14'
        have hc1 := div_le_ceilDiv_real (a := fpScale) (b := 39916800) (by norm_num)
        unfold fpScale at hc1 ⊢
        push_cast at hc1 ⊢
        linarith
      · rw [h15 h15', Finset.sum_empty]; norm_num
      · have hn17 : 17 ≤ n := by
          by_contra hlt
          have hn16 : n = 16 := by omega
          subst hn16
          have hp13 : 13 ≤ p := hpmax 13 (by norm_num) (by norm_num)
          have hp16 : p ≤ 13 := by
            by_contra hgt
            have hlo : 14 ≤ p := by omega
            have hhi : p ≤ 16 := by omega
            interval_cases p <;> (revert hp; decide)
          omega
        exact R_prim_le_17_28_scaled hn17 h28' (hBochert_dvd hn17) (hBochert_ge hn17)
      · have hn29 : 29 ≤ n := by omega
        have h := R_prim_An_le_five_thousandths hn29 (hBochert_dvd (by omega)) (hBochert_ge (by omega))
        unfold fpScale; push_cast; linarith
    have hp11 : 11 ≤ p := hpmax 11 (by norm_num) hn11
    have hcomb := prod_lt_of_scaled
      (extra := (∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹)) + (∑ m ∈ D_prim, ((m : ℝ)⁻¹)))
      (extraS := rIntScaled n p + rPrimScaled n p)
      (boundNum := 1) (boundDen := 1)
      hp (by omega) (by omega) (by norm_num)
      (by push_cast; rw [add_div]; linarith) hnat_chk'
    have hreassoc : Pi_p p * (S_p p + (∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹)) +
        (∑ m ∈ D_prim, ((m : ℝ)⁻¹)) + 1 / ((p : ℝ) - 1)) =
        Pi_p p * (S_p p + ((∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹)) +
        (∑ m ∈ D_prim, ((m : ℝ)⁻¹))) + 1 / ((p : ℝ) - 1)) := by ring
    rw [hreassoc]
    simpa only [Nat.cast_one, div_one] using hcomb

/-- Monotonicity of the `PSL₂(q)` non-Borel reciprocal bound `f(q) = 2/(q*(q-1)) + 2/(q*√q) + log₂(q)/q^2`
for `q ≥ q₀ ≥ 16` (`q₀ ≤ 511`): bounded above by `rPSL2aScaled q₀ / fpScale`. -/
lemma psl2_extra_le_scaled {q q₀ : ℕ} (hq₀ : 16 ≤ q₀) (hq₀_le : q₀ ≤ 511) (hqq : q₀ ≤ q) :
    2 / ((q : ℝ) * ((q : ℝ) - 1)) + 2 / ((q : ℝ) * Real.sqrt (q : ℝ)) +
      ((Nat.log 2 q : ℝ)) / ((q : ℝ) ^ 2) ≤
    (rPSL2aScaled q₀ : ℝ) / (fpScale : ℝ) := by
  have hq₀R : (16 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqqR : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqq
  have hsq_spec := sqrtLB_spec (show 1 ≤ q₀ by omega)
  have hsq0_pos : 0 < sqrtLB q₀ := hsq_spec.1
  have h1 : 2 / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 2 / ((q₀ : ℝ) * ((q₀ : ℝ) - 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
  have h2 : 2 / ((q : ℝ) * Real.sqrt (q : ℝ)) ≤ 2 / ((q₀ : ℝ) * ((sqrtLB q₀ : ℕ) : ℝ)) := by
    have hsq_le : ((sqrtLB q₀ : ℕ) : ℝ) ≤ Real.sqrt (q : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by linarith)]
      exact le_trans (by exact_mod_cast hsq_spec.2) hqqR
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul hqqR hsq_le (Nat.cast_nonneg _) (by linarith)
  have h3 : ((Nat.log 2 q : ℝ)) / ((q : ℝ) ^ 2) ≤ (((log2UB q₀ + 1 : ℕ) : ℝ)) / ((q₀ : ℝ) ^ 2) := by
    set a := Nat.log 2 q₀
    set b := Nat.log 2 q
    have hab : a ≤ b := Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.pow_log_le_self 2 (by omega)) hqq)
    have ha_ub : a ≤ log2UB q₀ := log2_le_log2UB (by omega) hq₀_le
    have hnat : b * q₀ ^ 2 ≤ (a + 1) * q ^ 2 := by
      by_cases hle1 : b ≤ a + 1
      · exact Nat.mul_le_mul hle1 (Nat.pow_le_pow_left hqq 2)
      · set d := b - a
        have hd2 : 2 ≤ d := by omega
        have hq₀_lt : q₀ < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) q₀
        have h2b_le : 2 ^ b ≤ q := Nat.pow_log_le_self 2 (by omega)
        have hmul_le : q₀ * 2 ^ (d - 1) ≤ q := by
          calc q₀ * 2 ^ (d - 1) ≤ 2 ^ (a + 1) * 2 ^ (d - 1) := Nat.mul_le_mul_right _ hq₀_lt.le
            _ = 2 ^ ((a + 1) + (d - 1)) := (pow_add 2 _ _).symm
            _ = 2 ^ b := by congr 1; omega
            _ ≤ q := h2b_le
        have hsq_le : q₀ ^ 2 * 4 ^ (d - 1) ≤ q ^ 2 := by
          have h1' : (q₀ * 2 ^ (d - 1)) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hmul_le 2
          have h4 : (2 ^ (d - 1)) ^ 2 = 4 ^ (d - 1) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [mul_pow, h4] at h1'
          exact h1'
        have hd_le_pow : d ≤ 4 ^ (d - 1) := by
          have hgen : ∀ m : ℕ, 1 ≤ m → m + 1 ≤ 4 ^ m := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => norm_num
            | succ k hk ih =>
              rw [pow_succ]
              omega
          have := hgen (d - 1) (by omega)
          omega
        have hb_le : b ≤ (a + 1) * 4 ^ (d - 1) := by
          have h4pos : 1 ≤ 4 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
          have h1' : a ≤ a * 4 ^ (d - 1) := Nat.le_mul_of_pos_right a h4pos
          have hb_eq : b = a + d := by omega
          rw [hb_eq, add_mul, one_mul]
          exact Nat.add_le_add h1' hd_le_pow
        calc b * q₀ ^ 2 ≤ ((a + 1) * 4 ^ (d - 1)) * q₀ ^ 2 := Nat.mul_le_mul_right _ hb_le
          _ = (a + 1) * (q₀ ^ 2 * 4 ^ (d - 1)) := by ring
          _ ≤ (a + 1) * q ^ 2 := Nat.mul_le_mul_left (a + 1) hsq_le
    have hnat2 : b * q₀ ^ 2 ≤ (log2UB q₀ + 1) * q ^ 2 :=
      le_trans hnat (Nat.mul_le_mul_right _ (by omega))
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hnat2
  have hc1 : 2 / ((q₀ : ℝ) * ((q₀ : ℝ) - 1)) ≤
      (ceilDiv (2 * fpScale) (q₀ * (q₀ - 1)) : ℝ) / (fpScale : ℝ) := by
    have hpos : 0 < q₀ * (q₀ - 1) := Nat.mul_pos (by omega) (by omega)
    have hd := div_le_ceilDiv_real (a := 2 * fpScale) hpos
    have heq : 2 / ((q₀ : ℝ) * ((q₀ : ℝ) - 1)) =
        (((2 * fpScale : ℕ) : ℝ) / ((q₀ * (q₀ - 1) : ℕ) : ℝ)) / (fpScale : ℝ) := by
      push_cast [Nat.cast_sub (show 1 ≤ q₀ by omega)]
      field_simp [show (fpScale : ℝ) ≠ 0 by norm_num [fpScale]]; try ring
    rw [heq]
    exact div_le_div_of_nonneg_right hd (by norm_num [fpScale])
  have hc2 : 2 / ((q₀ : ℝ) * ((sqrtLB q₀ : ℕ) : ℝ)) ≤
      (ceilDiv (2 * fpScale) (q₀ * sqrtLB q₀) : ℝ) / (fpScale : ℝ) := by
    have hpos : 0 < q₀ * sqrtLB q₀ := Nat.mul_pos (by omega) hsq0_pos
    have hd := div_le_ceilDiv_real (a := 2 * fpScale) hpos
    have heq : 2 / ((q₀ : ℝ) * ((sqrtLB q₀ : ℕ) : ℝ)) =
        (((2 * fpScale : ℕ) : ℝ) / ((q₀ * sqrtLB q₀ : ℕ) : ℝ)) / (fpScale : ℝ) := by
      push_cast; field_simp [show (fpScale : ℝ) ≠ 0 by norm_num [fpScale]]; try ring
    rw [heq]
    exact div_le_div_of_nonneg_right hd (by norm_num [fpScale])
  have hc3 : (((log2UB q₀ + 1 : ℕ) : ℝ)) / ((q₀ : ℝ) ^ 2) ≤
      (ceilDiv ((log2UB q₀ + 1) * fpScale) (q₀ * q₀) : ℝ) / (fpScale : ℝ) := by
    have hpos : 0 < q₀ * q₀ := Nat.mul_pos (by omega) (by omega)
    have hd := div_le_ceilDiv_real (a := (log2UB q₀ + 1) * fpScale) hpos
    have heq : (((log2UB q₀ + 1 : ℕ) : ℝ)) / ((q₀ : ℝ) ^ 2) =
        ((((log2UB q₀ + 1) * fpScale : ℕ) : ℝ) / ((q₀ * q₀ : ℕ) : ℝ)) / (fpScale : ℝ) := by
      push_cast; rw [sq]; field_simp [show (fpScale : ℝ) ≠ 0 by norm_num [fpScale]]; try ring
    rw [heq]
    exact div_le_div_of_nonneg_right hd (by norm_num [fpScale])
  unfold rPSL2aScaled
  push_cast
  rw [add_div, add_div]
  linarith

/-- **Complete Theorem B2 Numeric Closure (ALL prime powers `q ≥ 7` with `P^+(q(q^2 - 1)) ≥ 11`):**
Let `p ≥ 11` be prime and `q ≥ p - 1` be a prime power (`q ≠ 10, 12, 14` so if `p ∈ {11, 13}` and `q ≠ p`
then `25 ≤ q`). Let `R` be the sum of reciprocals of `p'`-index maximal subgroup indices of `PSL₂(q)`:
- If `q = p` (prime): `R ≤ 1 / (p + 1)` (Borel only, Theorem A Case 1!),
- If `q = p - 1` (`p ≥ 17`): `R ≤ 2/(q*(q-1)) + 2/(q*√q) + log₂(q)/q^2` (Borel divisible by `p`!),
- If `q ≥ p + 1` (and `q ≥ 25` when `p ∈ {11, 13}`): `R ≤ 1/(q+1) + 2/(q*(q-1)) + 2/(q*√q) + log₂(q)/q^2`.
Then `Pi_p p * (S_p p + R + 1 / (p - 1)) < 1`! -/
theorem theoremB2_all_q {p q : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hqp : p - 1 ≤ q)
    {R : ℝ}
    (hcase :
      (q = p ∧ R ≤ 1 / ((p : ℝ) + 1)) ∨
      (17 ≤ p ∧ q = p - 1 ∧
        R ≤ 2 / ((q : ℝ) * ((q : ℝ) - 1)) + 2 / ((q : ℝ) * Real.sqrt (q : ℝ)) +
            ((Nat.log 2 q : ℝ)) / ((q : ℝ) ^ 2)) ∨
      ((if p ≤ 13 then 25 else p + 1) ≤ q ∧
        R ≤ 1 / ((q : ℝ) + 1) + 2 / ((q : ℝ) * ((q : ℝ) - 1)) + 2 / ((q : ℝ) * Real.sqrt (q : ℝ)) +
            ((Nat.log 2 q : ℝ)) / ((q : ℝ) ^ 2))) :
    Pi_p p * (S_p p + R + 1 / ((p : ℝ) - 1)) < 1 := by
  have hPi_pos : 0 < Pi_p p := by
    unfold Pi_p eulerProd
    exact Finset.prod_pos (fun r hr => by
      have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hr).2.two_le
      have hden : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      positivity)
  rcases hcase with ⟨rfl, hR⟩ | ⟨hp17, hqeq, hR⟩ | ⟨hqmin, hR⟩
  · -- Case `q = p`: Theorem A Case 1!
    calc Pi_p q * (S_p q + R + 1 / ((q : ℝ) - 1))
        ≤ Pi_p q * (S_p q + 1 / ((q : ℝ) + 1) + 1 / ((q : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hPi_pos.le
      _ < 1 := theoremA_case1_all_primes hp hp11
  · -- Case `q = p - 1` (`p ≥ 17`)
    by_cases hp257 : 257 ≤ p
    · apply theoremB2_analytic_tail hp hp257 hqp
      have : (0 : ℝ) ≤ 1 / ((q : ℝ) + 1) := by positivity
      linarith
    · have hchk := allRangePow2_sound 8 17 check_B2_a_17_to_251 p hp17 (by omega)
      have hcond : (decide (p ≤ 256) && fastPrime p) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), (fastPrime_iff (by omega)).mpr hp⟩
      rw [if_pos hcond] at hchk
      have hR_le : R ≤ (rPSL2aScaled (p - 1) : ℝ) / (fpScale : ℝ) :=
        le_trans hR (psl2_extra_le_scaled (show 16 ≤ p - 1 by omega) (by omega) (le_of_eq hqeq.symm))
      have hnat : piScaled p * (sScaled p + rPSL2aScaled (p - 1) + ceilDiv fpScale (p - 1)) * 1 <
          1 * fpScale * fpScale := by
        have := of_decide_eq_true hchk; linarith
      have h := prod_lt_of_scaled (extra := R) (extraS := rPSL2aScaled (p - 1))
        (boundNum := 1) (boundDen := 1) hp (by omega) (by omega) (by norm_num) hR_le hnat
      simpa only [Nat.cast_one, div_one] using h
  · -- Case `q ≥ q₀ := if p ≤ 13 then 25 else p + 1`
    by_cases hp257 : 257 ≤ p
    · exact theoremB2_analytic_tail hp hp257 hqp hR
    · set q₀ := if p ≤ 13 then 25 else p + 1
      have hq₀16 : 16 ≤ q₀ := by
        dsimp [q₀]; split_ifs with h13
        · norm_num
        · have : 17 ≤ p := by
            by_contra hlt
            have hlo : 14 ≤ p := by omega
            have hhi : p ≤ 16 := by omega
            interval_cases p <;> (revert hp; decide)
          omega
      have hq₀_le : q₀ ≤ 511 := by
        dsimp [q₀]; split_ifs <;> omega
      have hchk := allRangePow2_sound 8 11 check_B2_c_11_to_251 p hp11 (by omega)
      have hcond : (decide (p ≤ 256) && fastPrime p) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), (fastPrime_iff (by omega)).mpr hp⟩
      rw [if_pos hcond] at hchk
      dsimp only at hchk
      have h1 : 1 / ((q : ℝ) + 1) ≤ (ceilDiv fpScale (q₀ + 1) : ℝ) / (fpScale : ℝ) := by
        have hle : 1 / ((q : ℝ) + 1) ≤ 1 / ((q₀ : ℝ) + 1) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by
            have : (q₀ : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hqmin; linarith)
        have heq : 1 / ((q₀ : ℝ) + 1) = ((fpScale : ℝ) / ((q₀ + 1 : ℕ) : ℝ)) / (fpScale : ℝ) := by
          push_cast; field_simp [show (fpScale : ℝ) ≠ 0 by norm_num [fpScale]]; try ring
        exact le_trans hle (heq ▸ div_le_div_of_nonneg_right (div_le_ceilDiv_real (by omega)) (by norm_num [fpScale]))
      have h2 := psl2_extra_le_scaled hq₀16 hq₀_le hqmin
      have hR_le : R ≤ (rPSL2cScaled q₀ : ℝ) / (fpScale : ℝ) := by
        unfold rPSL2cScaled; push_cast; rw [add_div]; linarith
      have hnat : piScaled p * (sScaled p + rPSL2cScaled q₀ + ceilDiv fpScale (p - 1)) * 1 <
          1 * fpScale * fpScale := by
        dsimp only [q₀]; have := of_decide_eq_true hchk; linarith
      have h := prod_lt_of_scaled (extra := R) (extraS := rPSL2cScaled q₀)
        (boundNum := 1) (boundDen := 1) hp (by omega) (by omega) (by norm_num) hR_le hnat
      simpa only [Nat.cast_one, div_one] using h

end TheoremB1_B2_Closure

end HerzogSchonheim
