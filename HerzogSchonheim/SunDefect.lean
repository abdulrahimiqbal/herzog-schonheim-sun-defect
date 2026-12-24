module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Engine 1: Submultiplicativity of the Sun Defect

This module introduces the finite **Sun defect** `sunDefect G : ℚ` of an arbitrary finite
group `G`, defined via the divisor-totient sum (proved equivalent to the `Fin |G|` and
`ZMod |G|` divisibility counts) and establishes the complete zero-CFSG, zero-`MeasureTheory`
theory of Engine 1:

1. `sunLHS_eq_card_fin` and `sunLHS_eq_card_zmod`: Equivalence between the totient divisor sum
   `∑_{d ∈ ⋃_i D(|H_i|)} φ(d)` and the cardinality of `{x ∈ ZMod |G| | ∃ i, [G : H_i] ∣ x}`.
2. `truncGeom_conv_le`: The 6-line **Finite Truncated Geometric Convolution Lemma** in pure `ℕ`
   via `Finset.sum_comm`.
3. `sunDefect_mul_le` (**Theorem 1**): `sunDefect G ≤ sunDefect N * sunDefect (G ⧸ N)` for
   every finite group `G` and normal subgroup `N ◁ G`.
4. `sunDefect_solvable`: A 3-line new proof of Z.-W. Sun's 2004 theorem (`sunDefect G = 1`
   for every finite solvable group `G`).
5. `two_coset_union_card_ge`, `three_coset_union_card_ge`, `sunDefect_le_oneCoset`,
   `sunDefect_le_twoCoset`, `sunDefect_le_threeCoset`: Elementary 1-, 2-, and 3-coset bounds.
6. `sunDefect_alternatingGroup_five`: First exact non-solvable Sun defect,
   `sunDefect (alternatingGroup (Fin 5)) = 8 / 7`.
7. `sunDefect_unbounded`: Unboundedness `sup_G δ(G) = ∞` via explicit Bertram prime-triple
   cycle stitching in `∏_j A_{r_j}` and Euler's `∑ 1/p = ∞`.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace HerzogSchonheim

section Definitions

variable (G : Type*) [Group G] [Fintype G]

/-- The finite set of positive divisors of subgroup orders appearing in a coset family `S`. -/
noncomputable def sunDivisors (S : Finset (G × Subgroup G)) : Finset ℕ :=
  S.biUnion (fun p => (Nat.card p.2).divisors)

/-- The Sun lower-bound numerator `∑_{d ∈ ⋃_{(g,H) ∈ S} D(|H|)} φ(d)`. -/
noncomputable def sunLHS (S : Finset (G × Subgroup G)) : ℕ :=
  ∑ d ∈ sunDivisors G S, Nat.totient d

open scoped Classical in
/-- The union of the left cosets `g • H` for `(g, H) ∈ S`, as a `Finset G`. -/
noncomputable def unionSet (S : Finset (G × Subgroup G)) : Finset G :=
  Finset.univ.filter (fun x : G => ∃ p ∈ S, x ∈ p.1 • (p.2 : Set G))

/-- The cardinality of the union of the left cosets in `S`. -/
noncomputable def unionCard (S : Finset (G × Subgroup G)) : ℕ :=
  (unionSet G S).card

lemma mem_sunDivisors {S : Finset (G × Subgroup G)} {d : ℕ} :
    d ∈ sunDivisors G S ↔ ∃ p ∈ S, d ∣ Nat.card p.2 := by
  simp only [sunDivisors, Finset.mem_biUnion, Nat.mem_divisors]
  constructor
  · rintro ⟨p, hp, hd, _⟩
    exact ⟨p, hp, hd⟩
  · rintro ⟨p, hp, hd⟩
    refine ⟨p, hp, hd, Nat.ne_of_gt ?_⟩
    exact Nat.card_pos

lemma sunDivisors_subset_card_divisors (S : Finset (G × Subgroup G)) :
    sunDivisors G S ⊆ (Fintype.card G).divisors := by
  intro d hd
  rw [mem_sunDivisors] at hd
  rcases hd with ⟨p, _, hdp⟩
  rw [Nat.mem_divisors]
  refine ⟨dvd_trans hdp ?_, Fintype.card_ne_zero⟩
  rw [← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card p.2

lemma unionCard_pos_of_nonempty {S : Finset (G × Subgroup G)} (hS : S.Nonempty) :
    0 < unionCard G S := by
  rcases hS with ⟨⟨g, H⟩, hp⟩
  refine Finset.card_pos.mpr ⟨g, ?_⟩
  simp only [unionSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨(g, H), hp, ⟨1, H.one_mem, mul_one g⟩⟩

lemma sunLHS_empty : sunLHS G ∅ = 0 := by
  simp [sunLHS, sunDivisors]

lemma sunLHS_mono {S T : Finset (G × Subgroup G)} (hST : S ⊆ T) :
    sunLHS G S ≤ sunLHS G T := by
  apply Finset.sum_le_sum_of_subset
  intro d hd
  rw [mem_sunDivisors] at hd ⊢
  rcases hd with ⟨p, hp, hdp⟩
  exact ⟨p, hST hp, hdp⟩

lemma unionCard_mono {S T : Finset (G × Subgroup G)} (hST : S ⊆ T) :
    unionCard G S ≤ unionCard G T := by
  apply Finset.card_le_card
  intro x hx
  simp only [unionSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨p, hp, hxp⟩
  exact ⟨p, hST hp, hxp⟩

/-- The **Sun defect** `δ(G) ∈ ℚ` of a finite group `G`: the supremum of
`sunLHS G S / unionCard G S` over all nonempty finite families `S` of left cosets in `G`. -/
noncomputable def sunDefect : ℚ :=
  letI : Fintype (Subgroup G) := Fintype.ofFinite _
  letI := Classical.decEq G
  letI := Classical.decEq (Subgroup G)
  ((Finset.univ : Finset (Finset (G × Subgroup G))).filter Finset.Nonempty).sup'
    ⟨{(1, ⊤)}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _⟩⟩
    (fun S => (sunLHS G S : ℚ) / (unionCard G S : ℚ))

lemma sunLHS_singleton_top : sunLHS G {(1, ⊤)} = Fintype.card G := by
  have hcard : Nat.card (⊤ : Subgroup G) = Fintype.card G := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card]
  simp only [sunLHS, sunDivisors, Finset.singleton_biUnion, hcard]
  exact Nat.sum_totient (Fintype.card G)

lemma unionCard_singleton_top : unionCard G {(1, ⊤)} = Fintype.card G := by
  have h : unionSet G {(1, ⊤)} = Finset.univ := by
    ext x
    simp only [unionSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      exists_eq_left, iff_true]
    exact ⟨x, Subgroup.mem_top x, one_mul x⟩
  simp [unionCard, h]

lemma sunDefect_ge_ratio {S : Finset (G × Subgroup G)} (hS : S.Nonempty) :
    (sunLHS G S : ℚ) / (unionCard G S : ℚ) ≤ sunDefect G := by
  classical
  unfold sunDefect
  letI : Fintype (Subgroup G) := Fintype.ofFinite _
  apply Finset.le_sup' (f := fun T : Finset (G × Subgroup G) => (sunLHS G T : ℚ) / (unionCard G T : ℚ))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩

lemma one_le_sunDefect : (1 : ℚ) ≤ sunDefect G := by
  have h := sunDefect_ge_ratio G (S := {(1, ⊤)}) (Finset.singleton_nonempty _)
  rw [sunLHS_singleton_top, unionCard_singleton_top] at h
  have hpos : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rwa [div_self hpos] at h

lemma sunDefect_pos : (0 : ℚ) < sunDefect G :=
  lt_of_lt_of_le zero_lt_one (one_le_sunDefect G)

lemma sunDefect_le_iff {δ : ℚ} :
    sunDefect G ≤ δ ↔
      ∀ S : Finset (G × Subgroup G), S.Nonempty → (sunLHS G S : ℚ) ≤ δ * (unionCard G S : ℚ) := by
  classical
  constructor
  · intro hδ S hS
    have hpos : (0 : ℚ) < (unionCard G S : ℚ) := Nat.cast_pos.mpr (unionCard_pos_of_nonempty G hS)
    have hle := le_trans (sunDefect_ge_ratio G hS) hδ
    exact (div_le_iff₀ hpos).mp hle
  · intro h
    unfold sunDefect
    letI : Fintype (Subgroup G) := Fintype.ofFinite _
    apply Finset.sup'_le
    intro S hS
    have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
    have hpos : (0 : ℚ) < (unionCard G S : ℚ) := Nat.cast_pos.mpr (unionCard_pos_of_nonempty G hSne)
    exact (div_le_iff₀ hpos).mpr (h S hSne)

lemma sunLHS_le_sunDefect_mul_unionCard (S : Finset (G × Subgroup G)) :
    (sunLHS G S : ℚ) ≤ sunDefect G * (unionCard G S : ℚ) := by
  by_cases hS : S.Nonempty
  · exact (sunDefect_le_iff G).mp le_rfl S hS
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, sunLHS_empty]
    simp only [Nat.cast_zero]
    exact mul_nonneg (le_of_lt (sunDefect_pos G)) (Nat.cast_nonneg _)

private lemma sunDefect_le_of_mulEquiv {A B : Type*} [Group A] [Fintype A] [Group B] [Fintype B]
    (φ : A ≃* B) : sunDefect A ≤ sunDefect B := by
  classical
  rw [sunDefect_le_iff]
  intro S hS
  let S' : Finset (B × Subgroup B) := S.image (fun p => (φ p.1, p.2.map φ.toMonoidHom))
  have hS'ne : S'.Nonempty := hS.image _
  have hLHS : sunLHS A S = sunLHS B S' := by
    unfold sunLHS
    congr 1
    ext d
    simp only [mem_sunDivisors, S', Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hdp⟩
      refine ⟨(φ p.1, p.2.map φ.toMonoidHom), ⟨p, hp, rfl⟩, ?_⟩
      have hc : Nat.card (p.2.map φ.toMonoidHom) = Nat.card p.2 :=
        Nat.card_congr (φ.subgroupMap p.2).toEquiv.symm
      rwa [hc]
    · rintro ⟨q, ⟨p, hp, rfl⟩, hdq⟩
      have hc : Nat.card (p.2.map φ.toMonoidHom) = Nat.card p.2 :=
        Nat.card_congr (φ.subgroupMap p.2).toEquiv.symm
      exact ⟨p, hp, hc ▸ hdq⟩
  have hU : unionCard A S = unionCard B S' := by
    unfold unionCard
    refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
    · intro x hx
      simp only [unionSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨p, hp, h, hh, hmul⟩
      simp only [smul_eq_mul] at hmul
      refine ⟨(φ p.1, p.2.map φ.toMonoidHom), Finset.mem_image_of_mem _ hp,
        φ h, ⟨h, hh, rfl⟩, ?_⟩
      simp only [smul_eq_mul]
      rw [← map_mul, hmul]
    · intro x₁ _ x₂ _ h
      exact φ.injective h
    · intro y hy
      simp only [unionSet, Finset.mem_filter, Finset.mem_univ, true_and, S', Finset.mem_image] at hy ⊢
      rcases hy with ⟨q, ⟨p, hp, rfl⟩, b, ⟨a, ha, rfl⟩, hba⟩
      simp only [smul_eq_mul] at hba
      refine ⟨p.1 * a, ⟨p, hp, a, ha, rfl⟩, ?_⟩
      rw [map_mul]
      exact hba
  rw [hLHS, hU]
  exact (sunDefect_le_iff B).mp le_rfl S' hS'ne

/-- Invariance of `sunDefect` under group isomorphism. -/
lemma sunDefect_congr {H : Type*} [Group H] [Fintype H] (e : G ≃* H) :
    sunDefect G = sunDefect H :=
  le_antisymm (sunDefect_le_of_mulEquiv e) (sunDefect_le_of_mulEquiv e.symm)

end Definitions

/-! ### Equivalence with `Fin |G|` and `ZMod |G|` divisibility counts -/

section ZModEquivalence

variable (G : Type*) [Group G] [Fintype G]

lemma card_range_gcd_eq {M d : ℕ} (hM : 0 < M) (hd : d ∣ M) :
    ((Finset.range M).filter (fun x => M / Nat.gcd x M = d)).card = Nat.totient d := by
  rcases hd with ⟨q, hq⟩
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul] at hq
    omega
  have hqpos : 0 < q := by
    by_contra h
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun x _ => x / q) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    rcases hx with ⟨hxlt, hdiv⟩
    have hg : Nat.gcd x M = q := by
      have hg_dvd : Nat.gcd x M ∣ M := Nat.gcd_dvd_right x M
      have h1 : d * Nat.gcd x M = d * q := by
        calc d * Nat.gcd x M = (M / Nat.gcd x M) * Nat.gcd x M := by rw [hdiv]
          _ = M := Nat.div_mul_cancel hg_dvd
          _ = d * q := hq
      exact Nat.eq_of_mul_eq_mul_left hdpos h1
    have hqx : q ∣ x := hg ▸ Nat.gcd_dvd_left x M
    refine ⟨?_, ?_⟩
    · have : q * (x / q) < q * d := by
        rw [Nat.mul_div_cancel' hqx, mul_comm, ← hq]
        exact hxlt
      exact Nat.lt_of_mul_lt_mul_left this
    · have hc : Nat.Coprime (x / q) (M / q) := by
        have hMdiv : M / q = d := by rw [hq, mul_div_cancel_right₀ d (Nat.ne_of_gt hqpos)]
        rw [← hg]
        exact Nat.coprime_div_gcd_div_gcd (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right x M) hM)
      have hMdiv : M / q = d := by rw [hq, mul_div_cancel_right₀ d (Nat.ne_of_gt hqpos)]
      rwa [hMdiv, Nat.coprime_comm] at hc
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have hg₁ : Nat.gcd x₁ M = q := by
      have h1 : d * Nat.gcd x₁ M = d * q := by
        calc d * Nat.gcd x₁ M = (M / Nat.gcd x₁ M) * Nat.gcd x₁ M := by rw [hx₁.2]
          _ = M := Nat.div_mul_cancel (Nat.gcd_dvd_right x₁ M)
          _ = d * q := hq
      exact Nat.eq_of_mul_eq_mul_left hdpos h1
    have hg₂ : Nat.gcd x₂ M = q := by
      have h2 : d * Nat.gcd x₂ M = d * q := by
        calc d * Nat.gcd x₂ M = (M / Nat.gcd x₂ M) * Nat.gcd x₂ M := by rw [hx₂.2]
          _ = M := Nat.div_mul_cancel (Nat.gcd_dvd_right x₂ M)
          _ = d * q := hq
      exact Nat.eq_of_mul_eq_mul_left hdpos h2
    have hq₁ : q ∣ x₁ := hg₁ ▸ Nat.gcd_dvd_left x₁ M
    have hq₂ : q ∣ x₂ := hg₂ ▸ Nat.gcd_dvd_left x₂ M
    calc x₁ = q * (x₁ / q) := (Nat.mul_div_cancel' hq₁).symm
      _ = q * (x₂ / q) := by rw [heq]
      _ = x₂ := Nat.mul_div_cancel' hq₂
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    rcases hk with ⟨hklt, hcop⟩
    refine ⟨q * k, ⟨?_, ?_⟩, Nat.mul_div_cancel_left k hqpos⟩
    · rw [hq, mul_comm d q]
      exact Nat.mul_lt_mul_of_pos_left hklt hqpos
    · have hg : Nat.gcd (q * k) M = q := by
        rw [hq, mul_comm d q, Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
      rw [hg, hq, mul_div_cancel_right₀ d (Nat.ne_of_gt hqpos)]

/-- Arithmetic-progression equivalence: `sunLHS G S` equals the number of residues
`x ∈ {0, ..., |G| - 1}` divisible by `[G : H]` for some `(g, H) ∈ S`. -/
theorem sunLHS_eq_card_fin (S : Finset (G × Subgroup G)) :
    sunLHS G S = ((Finset.range (Fintype.card G)).filter
      (fun x => ∃ p ∈ S, p.2.index ∣ x)).card := by
  classical
  set M := Fintype.card G
  have hM : 0 < M := Fintype.card_pos
  have hchar : ∀ x ∈ Finset.range M,
      (∃ p ∈ S, p.2.index ∣ x) ↔ M / Nat.gcd x M ∈ sunDivisors G S := by
    intro x _
    rw [mem_sunDivisors]
    constructor <;> rintro ⟨p, hp, h⟩ <;> refine ⟨p, hp, ?_⟩
    · have hmul : p.2.index * Nat.card p.2 = M := by
        dsimp [M]
        rw [← Nat.card_eq_fintype_card]
        exact Subgroup.index_mul_card p.2
      have hdvd : p.2.index ∣ Nat.gcd x M := Nat.dvd_gcd h ⟨Nat.card p.2, hmul.symm⟩
      rcases hdvd with ⟨t, ht⟩
      have hgt : Nat.gcd x M ∣ M := Nat.gcd_dvd_right x M
      have h1 : (M / Nat.gcd x M) * (p.2.index * t) = p.2.index * Nat.card p.2 := by
        calc (M / Nat.gcd x M) * (p.2.index * t) = (M / Nat.gcd x M) * Nat.gcd x M := by rw [← ht]
          _ = M := Nat.div_mul_cancel hgt
          _ = p.2.index * Nat.card p.2 := hmul.symm
      have hpos : 0 < p.2.index := by
        have : p.2.index ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmul; omega
        omega
      refine ⟨t, ?_⟩
      have h2 : p.2.index * ((M / Nat.gcd x M) * t) = p.2.index * Nat.card p.2 := by
        calc p.2.index * ((M / Nat.gcd x M) * t)
            = (M / Nat.gcd x M) * (p.2.index * t) := by ring
          _ = p.2.index * Nat.card p.2 := h1
      exact (Nat.eq_of_mul_eq_mul_left hpos h2).symm
    · have hmul : p.2.index * Nat.card p.2 = M := by
        dsimp [M]
        rw [← Nat.card_eq_fintype_card]
        exact Subgroup.index_mul_card p.2
      rcases h with ⟨t, ht⟩
      have hgt : Nat.gcd x M ∣ M := Nat.gcd_dvd_right x M
      have h1 : (M / Nat.gcd x M) * Nat.gcd x M = M := Nat.div_mul_cancel hgt
      have hdivpos : 0 < M / Nat.gcd x M :=
        Nat.div_pos (Nat.le_of_dvd hM hgt) (Nat.pos_of_dvd_of_pos hgt hM)
      have h2 : (M / Nat.gcd x M) * (p.2.index * t) = (M / Nat.gcd x M) * Nat.gcd x M := by
        calc (M / Nat.gcd x M) * (p.2.index * t)
            = p.2.index * ((M / Nat.gcd x M) * t) := by ring
          _ = p.2.index * Nat.card p.2 := by rw [← ht]
          _ = M := hmul
          _ = (M / Nat.gcd x M) * Nat.gcd x M := h1.symm
      have hg : Nat.gcd x M = p.2.index * t := (Nat.eq_of_mul_eq_mul_left hdivpos h2).symm
      exact dvd_trans ⟨t, hg⟩ (Nat.gcd_dvd_left x M)
  have hfilt : (Finset.range M).filter (fun x => ∃ p ∈ S, p.2.index ∣ x) =
      (Finset.range M).filter (fun x => M / Nat.gcd x M ∈ sunDivisors G S) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, (hchar x hx).mp h⟩, fun ⟨hx, h⟩ => ⟨hx, (hchar x hx).mpr h⟩⟩
  rw [hfilt]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => M / Nat.gcd x M) (t := sunDivisors G S)]
  · unfold sunLHS
    apply Finset.sum_congr rfl
    intro d hd
    have hdM : d ∣ M := (Nat.mem_divisors.mp (sunDivisors_subset_card_divisors G S hd)).1
    have hsub : ((Finset.range M).filter (fun x => M / Nat.gcd x M ∈ sunDivisors G S)).filter
        (fun x => M / Nat.gcd x M = d) = (Finset.range M).filter (fun x => M / Nat.gcd x M = d) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hx, _⟩, heq⟩ => ⟨hx, heq⟩, fun ⟨hx, heq⟩ => ⟨⟨hx, heq ▸ hd⟩, heq⟩⟩
    rw [hsub]
    exact (card_range_gcd_eq hM hdM).symm
  · intro x hx
    exact (Finset.mem_filter.mp hx).2

open scoped Classical in
/-- `ZMod |G|` divisibility equivalence for `sunLHS`. -/
theorem sunLHS_eq_card_zmod (S : Finset (G × Subgroup G)) :
    sunLHS G S =
      (Finset.univ.filter (fun x : ZMod (Fintype.card G) =>
        ∃ p ∈ S, (p.2.index : ZMod (Fintype.card G)) ∣ x)).card := by
  classical
  haveI : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  rw [sunLHS_eq_card_fin]
  refine Finset.card_bij (fun x _ => (x : ZMod (Fintype.card G))) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hx ⊢
    rcases hx.2 with ⟨p, hp, ⟨k, rfl⟩⟩
    exact ⟨p, hp, ⟨(k : ZMod (Fintype.card G)), by push_cast; rfl⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁ < Fintype.card G := (Finset.mem_filter.mp hx₁).1 |> Finset.mem_range.mp
    have h2 : x₂ < Fintype.card G := (Finset.mem_filter.mp hx₂).1 |> Finset.mem_range.mp
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt y, ?_⟩
    rcases hy with ⟨p, hp, ⟨z, hz⟩⟩
    refine ⟨p, hp, ?_⟩
    have hdM : p.2.index ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      exact ⟨Nat.card p.2, (Subgroup.index_mul_card p.2).symm⟩
    have hv : y.val = (p.2.index * z.val) % Fintype.card G := by
      rw [hz, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    rw [hv]
    exact (Nat.dvd_mod_iff hdM).mpr (dvd_mul_right _ _)

end ZModEquivalence

/-! ### Finite Truncated Geometric Convolution Lemma & Theorem 1 -/

section TruncatedGeometricConvolution

/-- Finite truncated geometric weight `w(p, e, x) = φ(p^{e - x})`. -/
def truncGeomWeight (p e x : ℕ) : ℕ :=
  if x < e then (p - 1) * p ^ (e - 1 - x) else 1

lemma truncGeomWeight_eq_totient {p e x : ℕ} (hp : p.Prime) (hx : x ≤ e) :
    truncGeomWeight p e x = Nat.totient (p ^ (e - x)) := by
  unfold truncGeomWeight
  split_ifs with h
  · have hsub : e - x = (e - 1 - x) + 1 := by omega
    rw [hsub, Nat.totient_prime_pow hp (Nat.succ_pos _), mul_comm]
    simp
  · have hsub : e - x = 0 := by omega
    simp [hsub]

lemma sum_truncGeomWeight_ge {p e u : ℕ} (hp : 1 ≤ p) (hu : u ≤ e) :
    ∑ x ∈ (Finset.range (e + 1)).filter (u ≤ ·), truncGeomWeight p e x = p ^ (e - u) := by
  obtain ⟨k, hk⟩ : ∃ k, e - u = k := ⟨e - u, rfl⟩
  induction k generalizing u with
  | zero =>
    have hue : u = e := by omega
    rw [hue]
    have hfilt : (Finset.range (e + 1)).filter (e ≤ ·) = {e} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [hfilt, Finset.sum_singleton]
    simp [truncGeomWeight]
  | succ k ih =>
    have hu1 : u + 1 ≤ e := by omega
    have hfilt : (Finset.range (e + 1)).filter (u ≤ ·) =
        insert u ((Finset.range (e + 1)).filter (u + 1 ≤ ·)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      omega
    have hnotmem : u ∉ (Finset.range (e + 1)).filter (u + 1 ≤ ·) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.sum_insert hnotmem, ih hu1 (by omega)]
    have hult : u < e := by omega
    have hexp : e - 1 - u = k := by omega
    have hexp2 : e - (u + 1) = k := by omega
    simp only [truncGeomWeight, hult, ↓reduceIte, hexp, hexp2]
    have h1 : (p - 1) * p ^ k + p ^ k = p * p ^ k := by
      have : (p - 1 + 1) * p ^ k = p * p ^ k := by rw [Nat.sub_add_cancel hp]
      linarith
    rw [h1, hk, pow_succ']

/-- 1D single-prime truncated geometric convolution inequality in pure `ℕ`. -/
lemma truncGeom_conv_1d {ι : Type*} (I : Finset ι) (u v : ι → ℕ)
    {p a b : ℕ} (hp : 1 ≤ p) (huv : ∀ i ∈ I, u i ≤ a ∧ v i ≤ b) :
    ∑ z ∈ Finset.range (a + b + 1),
        (if ∃ i ∈ I, u i + v i ≤ z then truncGeomWeight p (a + b) z else 0) ≤
      ∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1),
        (if ∃ i ∈ I, u i ≤ x ∧ v i ≤ y then truncGeomWeight p a x * truncGeomWeight p b y else 0) := by
  classical
  by_cases hI : I.Nonempty
  · obtain ⟨i₀, hi₀, hmin⟩ := I.exists_min_image (fun i => u i + v i) hI
    have hu₀ : u i₀ ≤ a := (huv i₀ hi₀).1
    have hv₀ : v i₀ ≤ b := (huv i₀ hi₀).2
    have hLHS : ∑ z ∈ Finset.range (a + b + 1),
        (if ∃ i ∈ I, u i + v i ≤ z then truncGeomWeight p (a + b) z else 0) =
        p ^ (a + b - (u i₀ + v i₀)) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range (a + b + 1)).filter (fun z => ∃ i ∈ I, u i + v i ≤ z) =
          (Finset.range (a + b + 1)).filter (u i₀ + v i₀ ≤ ·) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hz, i, hi, hle⟩
          exact ⟨hz, le_trans (hmin i hi) hle⟩
        · rintro ⟨hz, hle⟩
          exact ⟨hz, i₀, hi₀, hle⟩
      rw [hf]
      exact sum_truncGeomWeight_ge hp (by omega)
    rw [hLHS]
    have hpow : p ^ (a + b - (u i₀ + v i₀)) = p ^ (a - u i₀) * p ^ (b - v i₀) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← sum_truncGeomWeight_ge hp hu₀, ← sum_truncGeomWeight_ge hp hv₀, Finset.sum_mul_sum]
    calc ∑ x ∈ (Finset.range (a + 1)).filter (u i₀ ≤ ·),
          ∑ y ∈ (Finset.range (b + 1)).filter (v i₀ ≤ ·),
            truncGeomWeight p a x * truncGeomWeight p b y
        = ∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1),
            (if u i₀ ≤ x ∧ v i₀ ≤ y then truncGeomWeight p a x * truncGeomWeight p b y else 0) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_filter]
          by_cases hx : u i₀ ≤ x
          · simp [hx]
          · simp [hx]
      _ ≤ ∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1),
            (if ∃ i ∈ I, u i ≤ x ∧ v i ≤ y then truncGeomWeight p a x * truncGeomWeight p b y else 0) := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro y _
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ⟨i₀, hi₀, h1⟩
          · exact Nat.zero_le _
          · exact le_rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    simp

/-- Product weight on the finite truncated geometric box `P.pi (fun p => range (e p + 1))`. -/
def boxWeight (P : Finset ℕ) (e : ℕ → ℕ) (x : ∀ p ∈ P, ℕ) : ℕ :=
  ∏ p ∈ P.attach, truncGeomWeight p.1 (e p.1) (x p.1 p.2)

/-- **Finite Truncated Geometric Convolution Lemma** (multi-prime, pure `ℕ`, using `Finset.sum_comm`). -/
theorem truncGeom_conv_le {ι : Type*} (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p)
    (a b : ℕ → ℕ) (I : Finset ι) (u v : ι → ℕ → ℕ)
    (huv : ∀ i ∈ I, ∀ p ∈ P, u i p ≤ a p ∧ v i p ≤ b p) :
    ∑ z ∈ P.pi (fun p => Finset.range (a p + b p + 1)),
        (if ∃ i ∈ I, ∀ p (hp : p ∈ P), u i p + v i p ≤ z p hp then
          boxWeight P (fun p => a p + b p) z else 0) ≤
      ∑ x ∈ P.pi (fun p => Finset.range (a p + 1)),
      ∑ y ∈ P.pi (fun p => Finset.range (b p + 1)),
        (if ∃ i ∈ I, ∀ p (hp : p ∈ P), u i p ≤ x p hp ∧ v i p ≤ y p hp then
          boxWeight P a x * boxWeight P b y else 0) := by
  classical
  induction P using Finset.induction_on generalizing I with
  | empty =>
    by_cases hI : I.Nonempty
    · simp [boxWeight, hI]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hI]
  | @insert p P₀ hpP₀ ih =>
    have hp1 : 1 ≤ p := hP p (Finset.mem_insert_self p P₀)
    have hP₀ : ∀ q ∈ P₀, 1 ≤ q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    -- Helper: decompose `insert p P₀` product sum into coordinate `p` and `P₀`
    have hdecomp : ∀ (e : ℕ → ℕ) (F : (∀ q ∈ insert p P₀, ℕ) → ℕ),
        ∑ w ∈ (insert p P₀).pi (fun q => Finset.range (e q + 1)), F w =
          ∑ w₀ ∈ Finset.range (e p + 1),
          ∑ w' ∈ P₀.pi (fun q => Finset.range (e q + 1)),
            F (fun q hq => if h : q = p then w₀ else w' q (Finset.mem_of_mem_insert_of_ne hq h)) := by
      intro e F
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun w _ => (w p (Finset.mem_insert_self p P₀),
          fun q hq => w q (Finset.mem_insert_of_mem hq))) ?_ ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_product, Finset.mem_pi]
        rw [Finset.mem_pi] at hw
        exact ⟨hw p (Finset.mem_insert_self p P₀), fun q hq => hw q (Finset.mem_insert_of_mem hq)⟩
      · intro w₁ _ w₂ _ heq
        rcases Prod.mk.inj heq with ⟨hp_eq, hrest⟩
        funext q hq
        by_cases hqp : q = p
        · subst hqp; exact hp_eq
        · exact congrFun (congrFun hrest q) (Finset.mem_of_mem_insert_of_ne hq hqp)
      · intro ⟨w₀, w'⟩ hmem
        rw [Finset.mem_product, Finset.mem_pi] at hmem
        refine ⟨fun q hq => if h : q = p then w₀ else w' q (Finset.mem_of_mem_insert_of_ne hq h), ?_, ?_⟩
        · rw [Finset.mem_pi]
          intro q hq
          split_ifs with h
          · subst h; exact hmem.1
          · exact hmem.2 q (Finset.mem_of_mem_insert_of_ne hq h)
        · apply Prod.ext
          · simp
          · funext q hq
            have hne : q ≠ p := fun h => hpP₀ (h ▸ hq)
            simp [hne]
      · intro w _
        congr 1
        funext q hq
        split_ifs with h
        · subst h; rfl
        · rfl
    have hbw : ∀ (e : ℕ → ℕ) (w₀ : ℕ) (w' : ∀ q ∈ P₀, ℕ),
        boxWeight (insert p P₀) e
          (fun q hq => if h : q = p then w₀ else w' q (Finset.mem_of_mem_insert_of_ne hq h)) =
        truncGeomWeight p (e p) w₀ * boxWeight P₀ e w' := by
      intro e w₀ w'
      unfold boxWeight
      rw [Finset.attach_insert, Finset.prod_insert]
      · simp only [↓reduceDIte]
        congr 1
        rw [Finset.prod_image]
        · apply Finset.prod_congr rfl
          intro ⟨q, hq⟩ _
          have hne : q ≠ p := fun h => hpP₀ (h ▸ hq)
          simp [hne]
        · intro a _ b _ h
          exact Subtype.ext (by simpa using congrArg Subtype.val h)
      · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        rintro ⟨q, hq, heq⟩
        have hqp : q = p := by simpa using congrArg Subtype.val heq
        exact hpP₀ (hqp ▸ hq)
    -- Rewrite both sides using `hdecomp` and `hbw`
    rw [hdecomp (fun q => a q + b q)]
    rw [hdecomp a]
    have hRHS_eq :
        ∑ x₀ ∈ Finset.range (a p + 1),
        ∑ x' ∈ P₀.pi (fun q => Finset.range (a q + 1)),
        ∑ y ∈ (insert p P₀).pi (fun q => Finset.range (b q + 1)),
          (if ∃ i ∈ I, ∀ q (hq : q ∈ insert p P₀),
              u i q ≤ (if h : q = p then x₀ else x' q (Finset.mem_of_mem_insert_of_ne hq h)) ∧
              v i q ≤ y q hq
            then boxWeight (insert p P₀) a
              (fun q hq => if h : q = p then x₀ else x' q (Finset.mem_of_mem_insert_of_ne hq h)) *
              boxWeight (insert p P₀) b y
            else 0) =
        ∑ x' ∈ P₀.pi (fun q => Finset.range (a q + 1)),
        ∑ y' ∈ P₀.pi (fun q => Finset.range (b q + 1)),
          (boxWeight P₀ a x' * boxWeight P₀ b y') *
          (∑ x₀ ∈ Finset.range (a p + 1), ∑ y₀ ∈ Finset.range (b p + 1),
            if ∃ i ∈ I.filter (fun i => ∀ q (hq : q ∈ P₀), u i q ≤ x' q hq ∧ v i q ≤ y' q hq),
                u i p ≤ x₀ ∧ v i p ≤ y₀
            then truncGeomWeight p (a p) x₀ * truncGeomWeight p (b p) y₀ else 0) := by
      conv_lhs =>
        arg 2; ext x₀; arg 2; ext x'
        rw [hdecomp b]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x' _
      conv_lhs =>
        arg 2; ext x₀
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x₀ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y₀ _
      rw [hbw a x₀ x', hbw b y₀ y']
      have hcond : (∃ i ∈ I, ∀ q (hq : q ∈ insert p P₀),
          u i q ≤ (if h : q = p then x₀ else x' q (Finset.mem_of_mem_insert_of_ne hq h)) ∧
          v i q ≤ (if h : q = p then y₀ else y' q (Finset.mem_of_mem_insert_of_ne hq h))) ↔
        (∃ i ∈ I.filter (fun i => ∀ q (hq : q ∈ P₀), u i q ≤ x' q hq ∧ v i q ≤ y' q hq),
          u i p ≤ x₀ ∧ v i p ≤ y₀) := by
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨i, hi, hall⟩
          refine ⟨i, ⟨hi, fun q hq => ?_⟩, ?_⟩
          · have hne : q ≠ p := fun h => hpP₀ (h ▸ hq)
            simpa [hne] using hall q (Finset.mem_insert_of_mem hq)
          · simpa using hall p (Finset.mem_insert_self p P₀)
        · rintro ⟨i, ⟨hi, hall'⟩, hpcond⟩
          refine ⟨i, hi, fun q hq => ?_⟩
          by_cases hqp : q = p
          · subst hqp; simpa using hpcond
          · simpa [hqp] using hall' q (Finset.mem_of_mem_insert_of_ne hq hqp)
      by_cases hc : ∃ i ∈ I.filter (fun i => ∀ q (hq : q ∈ P₀), u i q ≤ x' q hq ∧ v i q ≤ y' q hq),
          u i p ≤ x₀ ∧ v i p ≤ y₀
      · rw [if_pos (hcond.mpr hc), if_pos hc]; ring
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]
    rw [hRHS_eq]
    -- Step 1: Apply IH on `P₀` for each fixed `z₀`!
    calc ∑ z₀ ∈ Finset.range (a p + b p + 1),
          ∑ z' ∈ P₀.pi (fun q => Finset.range (a q + b q + 1)),
            (if ∃ i ∈ I, ∀ q (hq : q ∈ insert p P₀),
                u i q + v i q ≤
                  (if h : q = p then z₀ else z' q (Finset.mem_of_mem_insert_of_ne hq h))
              then boxWeight (insert p P₀) (fun q => a q + b q)
                (fun q hq => if h : q = p then z₀ else z' q (Finset.mem_of_mem_insert_of_ne hq h))
              else 0)
        = ∑ z₀ ∈ Finset.range (a p + b p + 1),
          truncGeomWeight p (a p + b p) z₀ *
          (∑ z' ∈ P₀.pi (fun q => Finset.range (a q + b q + 1)),
            if ∃ i ∈ I.filter (fun i => u i p + v i p ≤ z₀),
                ∀ q (hq : q ∈ P₀), u i q + v i q ≤ z' q hq
            then boxWeight P₀ (fun q => a q + b q) z' else 0) := by
          apply Finset.sum_congr rfl
          intro z₀ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z' _
          rw [hbw (fun q => a q + b q) z₀ z']
          have hcond : (∃ i ∈ I, ∀ q (hq : q ∈ insert p P₀),
              u i q + v i q ≤
                (if h : q = p then z₀ else z' q (Finset.mem_of_mem_insert_of_ne hq h))) ↔
            (∃ i ∈ I.filter (fun i => u i p + v i p ≤ z₀),
              ∀ q (hq : q ∈ P₀), u i q + v i q ≤ z' q hq) := by
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨i, hi, hall⟩
              refine ⟨i, ⟨hi, by simpa using hall p (Finset.mem_insert_self p P₀)⟩, fun q hq => ?_⟩
              have hne : q ≠ p := fun h => hpP₀ (h ▸ hq)
              simpa [hne] using hall q (Finset.mem_insert_of_mem hq)
            · rintro ⟨i, ⟨hi, hzp⟩, hall'⟩
              refine ⟨i, hi, fun q hq => ?_⟩
              by_cases hqp : q = p
              · subst hqp; simpa using hzp
              · simpa [hqp] using hall' q (Finset.mem_of_mem_insert_of_ne hq hqp)
          by_cases hc : ∃ i ∈ I.filter (fun i => u i p + v i p ≤ z₀),
              ∀ q (hq : q ∈ P₀), u i q + v i q ≤ z' q hq
          · rw [if_pos (hcond.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]
      _ ≤ ∑ z₀ ∈ Finset.range (a p + b p + 1),
          truncGeomWeight p (a p + b p) z₀ *
          (∑ x' ∈ P₀.pi (fun q => Finset.range (a q + 1)),
           ∑ y' ∈ P₀.pi (fun q => Finset.range (b q + 1)),
            if ∃ i ∈ I.filter (fun i => u i p + v i p ≤ z₀),
                ∀ q (hq : q ∈ P₀), u i q ≤ x' q hq ∧ v i q ≤ y' q hq
            then boxWeight P₀ a x' * boxWeight P₀ b y' else 0) := by
          apply Finset.sum_le_sum
          intro z₀ _
          apply Nat.mul_le_mul_left
          exact ih hP₀ (I.filter (fun i => u i p + v i p ≤ z₀))
            (fun i hi q hq => huv i (Finset.mem_filter.mp hi).1 q (Finset.mem_insert_of_mem hq))
      -- Step 2: Swap `∑ z₀` inside `∑ x', ∑ y'` via `Finset.sum_comm`!
      _ = ∑ x' ∈ P₀.pi (fun q => Finset.range (a q + 1)),
          ∑ y' ∈ P₀.pi (fun q => Finset.range (b q + 1)),
          (boxWeight P₀ a x' * boxWeight P₀ b y') *
          (∑ z₀ ∈ Finset.range (a p + b p + 1),
            if ∃ i ∈ I.filter (fun i => ∀ q (hq : q ∈ P₀), u i q ≤ x' q hq ∧ v i q ≤ y' q hq),
                u i p + v i p ≤ z₀
            then truncGeomWeight p (a p + b p) z₀ else 0) := by
          conv_lhs =>
            arg 2; ext z₀
            rw [Finset.mul_sum]
            arg 2; ext x'
            rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x' _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z₀ _
          have hcond : (∃ i ∈ I.filter (fun i => u i p + v i p ≤ z₀),
              ∀ q (hq : q ∈ P₀), u i q ≤ x' q hq ∧ v i q ≤ y' q hq) ↔
            (∃ i ∈ I.filter (fun i => ∀ q (hq : q ∈ P₀), u i q ≤ x' q hq ∧ v i q ≤ y' q hq),
              u i p + v i p ≤ z₀) := by
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨i, ⟨hi, h1⟩, h2⟩ => ⟨i, ⟨hi, h2⟩, h1⟩,
              fun ⟨i, ⟨hi, h2⟩, h1⟩ => ⟨i, ⟨hi, h1⟩, h2⟩⟩
          by_cases hc : ∃ i ∈ I.filter (fun i => ∀ q (hq : q ∈ P₀), u i q ≤ x' q hq ∧ v i q ≤ y' q hq),
              u i p + v i p ≤ z₀
          · rw [if_pos (hcond.mpr hc), if_pos hc]; ring
          · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero, mul_zero]
      -- Step 3: Apply the 1D lemma at prime `p`!
      _ ≤ ∑ x' ∈ P₀.pi (fun q => Finset.range (a q + 1)),
          ∑ y' ∈ P₀.pi (fun q => Finset.range (b q + 1)),
          (boxWeight P₀ a x' * boxWeight P₀ b y') *
          (∑ x₀ ∈ Finset.range (a p + 1), ∑ y₀ ∈ Finset.range (b p + 1),
            if ∃ i ∈ I.filter (fun i => ∀ q (hq : q ∈ P₀), u i q ≤ x' q hq ∧ v i q ≤ y' q hq),
                u i p ≤ x₀ ∧ v i p ≤ y₀
            then truncGeomWeight p (a p) x₀ * truncGeomWeight p (b p) y₀ else 0) := by
          apply Finset.sum_le_sum
          intro x' _
          apply Finset.sum_le_sum
          intro y' _
          apply Nat.mul_le_mul_left
          exact truncGeom_conv_1d _ (fun i => u i p) (fun i => v i p) hp1
            (fun i hi => huv i (Finset.mem_filter.mp hi).1 p (Finset.mem_insert_self p P₀))

lemma finsupp_finset_sum_apply {α β γ : Type*} [AddCommMonoid β]
    (s : Finset γ) (f : γ → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, Finsupp.add_apply, ih]

lemma finset_prod_le_prod_nonneg {ι α : Type*} [CommSemiring α] [LinearOrder α] [IsStrictOrderedRing α]
    {s : Finset ι} {f g : ι → α} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih hfs hfgs)
      (Finset.prod_nonneg hfs) hga

/-- Divisor-totient dictionary: parameterize divisors of `M` by `P.pi (fun p => range (v_p(M) + 1))`. -/
lemma sum_divisors_totient_eq_box {M : ℕ} (hM : 0 < M) (P : Finset ℕ)
    (hPprime : ∀ p ∈ P, p.Prime) (hPsub : M.primeFactors ⊆ P)
    (pred : ℕ → Prop) [DecidablePred pred] :
    ∑ d ∈ M.divisors.filter pred, Nat.totient d =
      ∑ x ∈ P.pi (fun p => Finset.range (M.factorization p + 1)),
        if pred (∏ p ∈ P.attach, p.1 ^ (M.factorization p.1 - x p.1 p.2))
        then boxWeight P (fun p => M.factorization p) x else 0 := by
  classical
  let e := fun p => M.factorization p
  let f : (∀ p ∈ P, ℕ) → ℕ := fun x => ∏ p ∈ P.attach, p.1 ^ (e p.1 - x p.1 p.2)
  have hf_dvd : ∀ x ∈ P.pi (fun p => Finset.range (e p + 1)), f x ∣ M := by
    intro x hx
    have hMprod : M = ∏ p ∈ P, p ^ e p := by
      have h1 := (Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hM)).symm
      rw [Finsupp.prod] at h1
      have hsupp : M.factorization.support = M.primeFactors := Nat.support_factorization M
      rw [hsupp] at h1
      rw [h1]
      apply Finset.prod_subset hPsub
      intro p _ hpnot
      rw [← hsupp, Finsupp.notMem_support_iff] at hpnot
      simp [e, hpnot]
    rw [hMprod]
    unfold f
    rw [← Finset.prod_attach (s := P) (f := fun p => p ^ e p)]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.pow_dvd_pow p.1 (Nat.sub_le _ _))
  have hf_tot : ∀ x ∈ P.pi (fun p => Finset.range (e p + 1)),
      Nat.totient (f x) = boxWeight P e x := by
    intro x hx
    rw [Finset.mem_pi] at hx
    unfold f boxWeight
    have hcop : Pairwise (fun a b : {p // p ∈ P} =>
        Nat.Coprime (a.1 ^ (e a.1 - x a.1 a.2)) (b.1 ^ (e b.1 - x b.1 b.2))) := by
      intro a b hab
      have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      exact ((Nat.coprime_primes (hPprime a.1 a.2) (hPprime b.1 b.2)).mpr hne).pow _ _
    have htot_prod : ∀ (s : Finset {p // p ∈ P}),
        Nat.totient (∏ a ∈ s, a.1 ^ (e a.1 - x a.1 a.2)) =
          ∏ a ∈ s, Nat.totient (a.1 ^ (e a.1 - x a.1 a.2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' has' ih =>
        rw [Finset.prod_insert has', Finset.prod_insert has', ← ih]
        apply Nat.totient_mul
        exact Nat.Coprime.prod_right (fun b hb => hcop (fun h => has' (h ▸ hb)))
    rw [htot_prod]
    apply Finset.prod_congr rfl
    intro a _
    have hle : x a.1 a.2 ≤ e a.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hx a.1 a.2))
    exact (truncGeomWeight_eq_totient (hPprime a.1 a.2) hle).symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun d _ => fun p _ => e p - d.factorization p) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdM, _⟩, hpred⟩
    have hdpos : d ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hM) hdM
    have hle : ∀ p, d.factorization p ≤ e p := fun p =>
      (Nat.factorization_le_iff_dvd hdpos (Nat.ne_of_gt hM)).mpr hdM p
    have hfd : f (fun p _ => e p - d.factorization p) = d := by
      unfold f
      have h1 : ∏ p ∈ P.attach, p.1 ^ (e p.1 - (e p.1 - d.factorization p.1)) =
          ∏ p ∈ P, p ^ d.factorization p := by
        rw [← Finset.prod_attach (s := P) (f := fun p => p ^ d.factorization p)]
        apply Finset.prod_congr rfl
        intro a _
        rw [Nat.sub_sub_self (hle a.1)]
      rw [h1]
      have hsub : d.primeFactors ⊆ P := subset_trans (Nat.primeFactors_mono hdM (Nat.ne_of_gt hM)) hPsub
      have h2 := Nat.prod_factorization_pow_eq_self hdpos
      rw [Finsupp.prod, Nat.support_factorization] at h2
      calc ∏ p ∈ P, p ^ d.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
            symm
            exact Finset.prod_subset hsub (fun p _ hpnot => by
              have h0 : d.factorization p = 0 :=
                Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
              rw [h0, pow_zero])
        _ = d := h2
    simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_range]
    refine ⟨fun p _ => Nat.lt_succ_of_le (Nat.sub_le _ _), ?_⟩
    change pred (f (fun p _ => e p - d.factorization p))
    rwa [hfd]
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
    have h1pos : d₁ ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hM) hd₁.1.1
    have h2pos : d₂ ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hM) hd₂.1.1
    have hle1 : ∀ p, d₁.factorization p ≤ e p := fun p =>
      (Nat.factorization_le_iff_dvd h1pos (Nat.ne_of_gt hM)).mpr hd₁.1.1 p
    have hle2 : ∀ p, d₂.factorization p ≤ e p := fun p =>
      (Nat.factorization_le_iff_dvd h2pos (Nat.ne_of_gt hM)).mpr hd₂.1.1 p
    apply Nat.eq_of_factorization_eq h1pos h2pos
    intro p
    by_cases hp : p ∈ P
    · have hsub := congrFun (congrFun heq p) hp
      have := hle1 p; have := hle2 p
      omega
    · have hnotM : p ∉ M.primeFactors := fun h => hp (hPsub h)
      have he0 : e p = 0 := by
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hnotM
        exact hnotM
      have := hle1 p; have := hle2 p
      omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_range] at hx
    rcases hx with ⟨hxbox, hpred⟩
    have hfx_dvd : f x ∣ M :=
      hf_dvd x (Finset.mem_pi.mpr (fun p hp => Finset.mem_range.mpr (hxbox p hp)))
    have hfx_pos : f x ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hM) hfx_dvd
    refine ⟨f x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hfx_dvd, Nat.ne_of_gt hM⟩, hpred⟩
    · funext p hp
      have hfac : (f x).factorization p = e p - x p hp := by
        unfold f
        rw [Nat.factorization_prod (fun a _ => pow_ne_zero _ (hPprime a.1 a.2).ne_zero)]
        rw [finsupp_finset_sum_apply]
        have hsingle : ∀ a ∈ P.attach,
            (a.1 ^ (e a.1 - x a.1 a.2)).factorization p =
              if a = ⟨p, hp⟩ then e p - x p hp else 0 := by
          intro a _
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (hPprime a.1 a.2).factorization]
          by_cases ha : a = ⟨p, hp⟩
          · subst ha; simp
          · have hne : p ≠ a.1 := fun h => ha (Subtype.ext h.symm)
            rw [Finsupp.single_eq_of_ne hne, mul_zero, if_neg ha]
        rw [Finset.sum_congr rfl hsingle]
        simp
      rw [hfac]
      have hle : x p hp ≤ e p := Nat.lt_succ_iff.mp (hxbox p hp)
      omega
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    have hdpos : d ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hM) hd.1.1
    have hle : ∀ p, d.factorization p ≤ e p := fun p =>
      (Nat.factorization_le_iff_dvd hdpos (Nat.ne_of_gt hM)).mpr hd.1.1 p
    have hbox : (fun p (_ : p ∈ P) => e p - d.factorization p) ∈
        P.pi (fun p => Finset.range (e p + 1)) := by
      rw [Finset.mem_pi]
      intro p _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
    rw [← hf_tot _ hbox]
    congr 1
    unfold f
    have h1 : ∏ p ∈ P.attach, p.1 ^ (e p.1 - (e p.1 - d.factorization p.1)) =
        ∏ p ∈ P, p ^ d.factorization p := by
      rw [← Finset.prod_attach (s := P) (f := fun p => p ^ d.factorization p)]
      apply Finset.prod_congr rfl
      intro a _
      rw [Nat.sub_sub_self (hle a.1)]
    rw [h1]
    have hsub : d.primeFactors ⊆ P := subset_trans (Nat.primeFactors_mono hd.1.1 (Nat.ne_of_gt hM)) hPsub
    have h2 := Nat.prod_factorization_pow_eq_self hdpos
    rw [Finsupp.prod, Nat.support_factorization] at h2
    calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := h2.symm
      _ = ∏ p ∈ P, p ^ d.factorization p :=
          Finset.prod_subset hsub (fun p _ hpnot => by
            have h0 : d.factorization p = 0 :=
              Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
            rw [h0, pow_zero])

/-- Core divisor-totient convolution inequality connecting `sunLHS` across an extension `N ◁ G`. -/
lemma double_sunLHS_ge_sunLHS {ι : Type*} (I : Finset ι) {q n : ℕ} (hq : 0 < q) (hn : 0 < n)
    (a b : ι → ℕ) (ha : ∀ i ∈ I, a i ∣ q) (hb : ∀ i ∈ I, b i ∣ n) :
    ∑ m ∈ (I.biUnion (fun i => (a i * b i).divisors)), Nat.totient m ≤
      ∑ d ∈ n.divisors, Nat.totient d *
        (∑ c ∈ ((I.filter (fun i => d ∣ b i)).biUnion (fun i => (a i).divisors)), Nat.totient c) := by
  classical
  set P := (q * n).primeFactors
  have hqn : 0 < q * n := Nat.mul_pos hq hn
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => le_of_lt (hPprime p hp).one_lt
  have hPq : q.primeFactors ⊆ P := Nat.primeFactors_mono (dvd_mul_right q n) (Nat.ne_of_gt hqn)
  have hPn : n.primeFactors ⊆ P := Nat.primeFactors_mono (dvd_mul_left n q) (Nat.ne_of_gt hqn)
  let ea := fun p => q.factorization p
  let eb := fun p => n.factorization p
  have heab : ∀ p, (q * n).factorization p = ea p + eb p := fun p => by
    rw [Nat.factorization_mul (Nat.ne_of_gt hq) (Nat.ne_of_gt hn), Finsupp.add_apply]
  let u : ι → ℕ → ℕ := fun i p => ea p - (a i).factorization p
  let v : ι → ℕ → ℕ := fun i p => eb p - (b i).factorization p
  have huv : ∀ i ∈ I, ∀ p ∈ P, u i p ≤ ea p ∧ v i p ≤ eb p := fun _ _ _ _ =>
    ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
  -- Rewrite LHS as box sum over `P`
  have hLHS_filt : I.biUnion (fun i => (a i * b i).divisors) =
      (q * n).divisors.filter (fun m => ∃ i ∈ I, m ∣ a i * b i) := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨i, hi, hm, _⟩
      exact ⟨⟨dvd_trans hm (Nat.mul_dvd_mul (ha i hi) (hb i hi)), Nat.ne_of_gt hqn⟩, i, hi, hm⟩
    · rintro ⟨_, i, hi, hm⟩
      have ha0 : a i ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hq) (ha i hi)
      have hb0 : b i ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hn) (hb i hi)
      exact ⟨i, hi, hm, mul_ne_zero ha0 hb0⟩
  rw [hLHS_filt, sum_divisors_totient_eq_box hqn P hPprime subset_rfl]
  -- Rewrite RHS as double box sum over `P`
  have hRHS_eq :
      ∑ d ∈ n.divisors, Nat.totient d *
        (∑ c ∈ ((I.filter (fun i => d ∣ b i)).biUnion (fun i => (a i).divisors)), Nat.totient c) =
      ∑ x ∈ P.pi (fun p => Finset.range (ea p + 1)),
      ∑ y ∈ P.pi (fun p => Finset.range (eb p + 1)),
        (if ∃ i ∈ I, ∀ p (hp : p ∈ P), u i p ≤ x p hp ∧ v i p ≤ y p hp
          then boxWeight P ea x * boxWeight P eb y else 0) := by
    -- Express inner sum as box sum over `x`
    have hinner : ∀ d ∈ n.divisors,
        ∑ c ∈ ((I.filter (fun i => d ∣ b i)).biUnion (fun i => (a i).divisors)), Nat.totient c =
          ∑ x ∈ P.pi (fun p => Finset.range (ea p + 1)),
            if ∃ i ∈ I, d ∣ b i ∧
                (∏ p ∈ P.attach, p.1 ^ (ea p.1 - x p.1 p.2)) ∣ a i
            then boxWeight P ea x else 0 := by
      intro d _
      have hf : (I.filter (fun i => d ∣ b i)).biUnion (fun i => (a i).divisors) =
          q.divisors.filter (fun c => ∃ i ∈ I, d ∣ b i ∧ c ∣ a i) := by
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨i, ⟨hi, hdb⟩, hca, _⟩
          exact ⟨⟨dvd_trans hca (ha i hi), Nat.ne_of_gt hq⟩, i, hi, hdb, hca⟩
        · rintro ⟨_, i, hi, hdb, hca⟩
          exact ⟨i, ⟨hi, hdb⟩, hca, ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hq) (ha i hi)⟩
      rw [hf, sum_divisors_totient_eq_box hq P hPprime hPq]
    calc ∑ d ∈ n.divisors, Nat.totient d *
            (∑ c ∈ ((I.filter (fun i => d ∣ b i)).biUnion (fun i => (a i).divisors)), Nat.totient c)
        = ∑ d ∈ n.divisors, Nat.totient d *
            (∑ x ∈ P.pi (fun p => Finset.range (ea p + 1)),
              if ∃ i ∈ I, d ∣ b i ∧ (∏ p ∈ P.attach, p.1 ^ (ea p.1 - x p.1 p.2)) ∣ a i
              then boxWeight P ea x else 0) :=
          Finset.sum_congr rfl (fun d hd => by rw [hinner d hd])
      _ = ∑ x ∈ P.pi (fun p => Finset.range (ea p + 1)),
            boxWeight P ea x *
            (∑ d ∈ n.divisors.filter (fun d => ∃ i ∈ I, d ∣ b i ∧
                (∏ p ∈ P.attach, p.1 ^ (ea p.1 - x p.1 p.2)) ∣ a i), Nat.totient d) := by
          conv_lhs =>
            arg 2; ext d; rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d _
          split_ifs <;> ring
      _ = ∑ x ∈ P.pi (fun p => Finset.range (ea p + 1)),
            ∑ y ∈ P.pi (fun p => Finset.range (eb p + 1)),
              (if ∃ i ∈ I, ∀ p (hp : p ∈ P), u i p ≤ x p hp ∧ v i p ≤ y p hp
                then boxWeight P ea x * boxWeight P eb y else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [sum_divisors_totient_eq_box hn P hPprime hPn, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy
          rw [Finset.mem_pi] at hx hy
          have hcond : (∃ i ∈ I,
              (∏ p ∈ P.attach, p.1 ^ (eb p.1 - y p.1 p.2)) ∣ b i ∧
              (∏ p ∈ P.attach, p.1 ^ (ea p.1 - x p.1 p.2)) ∣ a i) ↔
              (∃ i ∈ I, ∀ p (hp : p ∈ P), u i p ≤ x p hp ∧ v i p ≤ y p hp) := by
            constructor <;> rintro ⟨i, hi, h⟩ <;> refine ⟨i, hi, ?_⟩
            · intro p hp
              have hax : (∏ p ∈ P.attach, p.1 ^ (ea p.1 - x p.1 p.2)) ∣ a i := h.2
              have hby : (∏ p ∈ P.attach, p.1 ^ (eb p.1 - y p.1 p.2)) ∣ b i := h.1
              have ha0 : a i ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hq) (ha i hi)
              have hb0 : b i ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hn) (hb i hi)
              have hpx_dvd : p ^ (ea p - x p hp) ∣ a i :=
                dvd_trans (Finset.dvd_prod_of_mem
                  (f := fun q : {r // r ∈ P} => q.1 ^ (ea q.1 - x q.1 q.2))
                  (Finset.mem_attach P ⟨p, hp⟩)) hax
              have hpy_dvd : p ^ (eb p - y p hp) ∣ b i :=
                dvd_trans (Finset.dvd_prod_of_mem
                  (f := fun q : {r // r ∈ P} => q.1 ^ (eb q.1 - y q.1 q.2))
                  (Finset.mem_attach P ⟨p, hp⟩)) hby
              have hle1 : ea p - x p hp ≤ (a i).factorization p :=
                ((hPprime p hp).pow_dvd_iff_le_factorization ha0).mp hpx_dvd
              have hle2 : eb p - y p hp ≤ (b i).factorization p :=
                ((hPprime p hp).pow_dvd_iff_le_factorization hb0).mp hpy_dvd
              have hxle : x p hp ≤ ea p := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hx p hp))
              have hyle : y p hp ≤ eb p := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hy p hp))
              dsimp only [u, v]
              exact ⟨by omega, by omega⟩
            · have ha0 : a i ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hq) (ha i hi)
              have hb0 : b i ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hn) (hb i hi)
              have hdvd_gen : ∀ (m : ℕ) (hm : m ≠ 0) (em : ℕ → ℕ) (w : ∀ p ∈ P, ℕ),
                  (∀ p (hp : p ∈ P), em p - w p hp ≤ m.factorization p) →
                  (∏ p ∈ P.attach, p.1 ^ (em p.1 - w p.1 p.2)) ∣ m := by
                intro m hm em w hle
                rw [← Nat.factorization_le_iff_dvd
                  (Finset.prod_ne_zero_iff.mpr (fun a _ => pow_ne_zero _ (hPprime a.1 a.2).ne_zero)) hm]
                intro p
                rw [Nat.factorization_prod (fun a _ => pow_ne_zero _ (hPprime a.1 a.2).ne_zero),
                  finsupp_finset_sum_apply]
                by_cases hp : p ∈ P
                · have hsingle : ∀ a ∈ P.attach,
                      (a.1 ^ (em a.1 - w a.1 a.2)).factorization p =
                        if a = ⟨p, hp⟩ then em p - w p hp else 0 := by
                    intro a _
                    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                      (hPprime a.1 a.2).factorization]
                    by_cases ha' : a = ⟨p, hp⟩
                    · subst ha'; simp
                    · rw [Finsupp.single_eq_of_ne (fun h' : p = a.1 => ha' (Subtype.ext h'.symm)),
                        mul_zero, if_neg ha']
                  rw [Finset.sum_congr rfl hsingle]; simp [hle p hp]
                · have hzero : ∀ a ∈ P.attach, (a.1 ^ (em a.1 - w a.1 a.2)).factorization p = 0 := by
                    intro a _
                    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                      (hPprime a.1 a.2).factorization,
                      Finsupp.single_eq_of_ne (fun h' : p = a.1 => hp (h'.symm ▸ a.2)), mul_zero]
                  rw [Finset.sum_eq_zero hzero]; exact Nat.zero_le _
              refine ⟨hdvd_gen (b i) hb0 eb y (fun p hp => ?_),
                      hdvd_gen (a i) ha0 ea x (fun p hp => ?_)⟩
              · have hvi := (h p hp).2
                dsimp only [v] at hvi
                have hble : (b i).factorization p ≤ eb p :=
                  (Nat.factorization_le_iff_dvd hb0 (Nat.ne_of_gt hn)).mpr (hb i hi) p
                omega
              · have hui := (h p hp).1
                dsimp only [u] at hui
                have hale : (a i).factorization p ≤ ea p :=
                  (Nat.factorization_le_iff_dvd ha0 (Nat.ne_of_gt hq)).mpr (ha i hi) p
                omega
          rw [mul_ite, mul_zero]
          change (if ∃ i ∈ I,
              (∏ p ∈ P.attach, p.1 ^ (eb p.1 - y p.1 p.2)) ∣ b i ∧
              (∏ p ∈ P.attach, p.1 ^ (ea p.1 - x p.1 p.2)) ∣ a i
            then boxWeight P ea x * boxWeight P eb y else 0) = _
          by_cases hc : ∃ i ∈ I,
              (∏ p ∈ P.attach, p.1 ^ (eb p.1 - y p.1 p.2)) ∣ b i ∧
              (∏ p ∈ P.attach, p.1 ^ (ea p.1 - x p.1 p.2)) ∣ a i
          · rw [if_pos hc, if_pos (hcond.mp hc)]
          · rw [if_neg hc, if_neg (fun h => hc (hcond.mpr h))]
  rw [hRHS_eq]
  -- Match LHS box sum with `truncGeom_conv_le`
  have hLHS_eq :
      ∑ z ∈ P.pi (fun p => Finset.range ((q * n).factorization p + 1)),
        (if ∃ i ∈ I, (∏ p ∈ P.attach, p.1 ^ ((q * n).factorization p.1 - z p.1 p.2)) ∣ a i * b i
          then boxWeight P (fun p => (q * n).factorization p) z else 0) =
      ∑ z ∈ P.pi (fun p => Finset.range (ea p + eb p + 1)),
        (if ∃ i ∈ I, ∀ p (hp : p ∈ P), u i p + v i p ≤ z p hp
          then boxWeight P (fun p => ea p + eb p) z else 0) := by
    simp_rw [heab]
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.mem_pi] at hz
    have hcond : (∃ i ∈ I,
        (∏ p ∈ P.attach, p.1 ^ (ea p.1 + eb p.1 - z p.1 p.2)) ∣ a i * b i) ↔
        (∃ i ∈ I, ∀ p (hp : p ∈ P), u i p + v i p ≤ z p hp) := by
      constructor <;> rintro ⟨i, hi, h⟩ <;> refine ⟨i, hi, ?_⟩
      · intro p hp
        have ha0 : a i ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hq) (ha i hi)
        have hb0 : b i ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hn) (hb i hi)
        have hpz : p ^ (ea p + eb p - z p hp) ∣ a i * b i :=
          dvd_trans (Finset.dvd_prod_of_mem
            (f := fun q : {r // r ∈ P} => q.1 ^ (ea q.1 + eb q.1 - z q.1 q.2))
            (Finset.mem_attach P ⟨p, hp⟩)) h
        have hle : ea p + eb p - z p hp ≤ (a i * b i).factorization p :=
          ((hPprime p hp).pow_dvd_iff_le_factorization (mul_ne_zero ha0 hb0)).mp hpz
        rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply] at hle
        have hale : (a i).factorization p ≤ ea p :=
          (Nat.factorization_le_iff_dvd ha0 (Nat.ne_of_gt hq)).mpr (ha i hi) p
        have hble : (b i).factorization p ≤ eb p :=
          (Nat.factorization_le_iff_dvd hb0 (Nat.ne_of_gt hn)).mpr (hb i hi) p
        have hzle : z p hp ≤ ea p + eb p := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hz p hp))
        change (ea p - (a i).factorization p) + (eb p - (b i).factorization p) ≤ z p hp
        omega
      · have ha0 : a i ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hq) (ha i hi)
        have hb0 : b i ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hn) (hb i hi)
        rw [← Nat.factorization_le_iff_dvd
          (Finset.prod_ne_zero_iff.mpr (fun x _ => pow_ne_zero _ (hPprime x.1 x.2).ne_zero))
          (mul_ne_zero ha0 hb0)]
        intro p
        rw [Nat.factorization_prod (fun x _ => pow_ne_zero _ (hPprime x.1 x.2).ne_zero),
          finsupp_finset_sum_apply, Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
        by_cases hp : p ∈ P
        · have hsingle : ∀ x ∈ P.attach,
              (x.1 ^ (ea x.1 + eb x.1 - z x.1 x.2)).factorization p =
                if x = ⟨p, hp⟩ then ea p + eb p - z p hp else 0 := by
            intro x _
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (hPprime x.1 x.2).factorization]
            by_cases hx' : x = ⟨p, hp⟩
            · subst hx'; simp
            · rw [Finsupp.single_eq_of_ne (fun h' : p = x.1 => hx' (Subtype.ext h'.symm)),
                mul_zero, if_neg hx']
          rw [Finset.sum_congr rfl hsingle]
          simp only [Finset.sum_ite_eq', Finset.mem_attach, ↓reduceIte]
          have hle := h p hp
          have hale : (a i).factorization p ≤ ea p :=
            (Nat.factorization_le_iff_dvd ha0 (Nat.ne_of_gt hq)).mpr (ha i hi) p
          have hble : (b i).factorization p ≤ eb p :=
            (Nat.factorization_le_iff_dvd hb0 (Nat.ne_of_gt hn)).mpr (hb i hi) p
          change (ea p - (a i).factorization p) + (eb p - (b i).factorization p) ≤ z p hp at hle
          omega
        · have hzero : ∀ x ∈ P.attach, (x.1 ^ (ea x.1 + eb x.1 - z x.1 x.2)).factorization p = 0 := by
            intro x _
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (hPprime x.1 x.2).factorization,
              Finsupp.single_eq_of_ne (fun h' : p = x.1 => hp (h'.symm ▸ x.2)), mul_zero]
          rw [Finset.sum_eq_zero hzero]
          exact Nat.zero_le _
    by_cases hc : ∃ i ∈ I, ∀ p (hp : p ∈ P), u i p + v i p ≤ z p hp
    · rw [if_pos (hcond.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
  rw [hLHS_eq]
  exact truncGeom_conv_le P hP1 ea eb I u v huv

end TruncatedGeometricConvolution

/-! ### Theorem 1: Submultiplicativity of the Sun Defect & 3-Line Proof of Sun (2004) -/

section Submultiplicativity

variable {G : Type*} [Group G] [Fintype G]

/-- Subgroup cardinality factorization across a normal subgroup `N ◁ G`:
`|H N / N| * |H ∩ N| = |H|`. -/
lemma card_map_mul_card_inf (N : Subgroup G) [N.Normal] (H : Subgroup G) :
    Nat.card (H.map (QuotientGroup.mk' N)) * Nat.card (H.subgroupOf N) = Nat.card H := by
  let φ : H →* H.map (QuotientGroup.mk' N) := (QuotientGroup.mk' N).subgroupMap H
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩
  have hker : Nat.card φ.ker = Nat.card (H.subgroupOf N) := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨h, hh⟩, hker⟩ =>
          ⟨⟨h, (QuotientGroup.eq_one_iff h).mp (congrArg Subtype.val hker)⟩, hh⟩
        invFun := fun ⟨⟨h, hn⟩, hh⟩ =>
          ⟨⟨h, hh⟩, Subtype.ext ((QuotientGroup.eq_one_iff h).mpr hn)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hfirst := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  have hlag := Subgroup.index_mul_card φ.ker
  rw [Subgroup.index_eq_card, hfirst, hker] at hlag
  exact hlag

/-- **Theorem 1 (Submultiplicativity of the Sun Defect, Zero CFSG):**
For every finite group `G` and normal subgroup `N ◁ G`,
`sunDefect G ≤ sunDefect N * sunDefect (G ⧸ N)`. -/
theorem sunDefect_mul_le (N : Subgroup G) [N.Normal] [Fintype N] [Fintype (G ⧸ N)] :
    sunDefect G ≤ sunDefect N * sunDefect (G ⧸ N) := by
  classical
  rw [sunDefect_le_iff]
  intro S hS
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  -- Step 1: Decompose `unionCard G S` by fibers over `y : G ⧸ N`
  have hfiber_sum : unionCard G S =
      ∑ y : G ⧸ N, ((unionSet G S).filter (fun x => π x = y)).card := by
    unfold unionCard
    rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  -- Step 2: For each fiber `y : G ⧸ N`, bound the fiber size from below via `sunDefect N`
  have hfiber_bound : ∀ y : G ⧸ N,
      (∑ d ∈ (Nat.card N).divisors,
        if ∃ p ∈ S, d ∣ Nat.card (p.2.subgroupOf N) ∧ y ∈ π p.1 • (p.2.map π : Set (G ⧸ N))
        then (Nat.totient d : ℚ) else 0) ≤
      sunDefect N * (((unionSet G S).filter (fun x => π x = y)).card : ℚ) := by
    intro y
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective N y
    -- Collect cosets meeting `g₀ • N`
    let Iy := S.filter (fun p => ∃ x : G, x ∈ p.1 • (p.2 : Set G) ∧ π x = π g₀)
    -- For each `p ∈ Iy`, choose an element `n_p ∈ N` such that `g₀ * n_p ∈ p.1 • p.2`
    let pickN : (G × Subgroup G) → N := fun p =>
      if h : ∃ n : N, g₀ * (n : G) ∈ p.1 • (p.2 : Set G) then Classical.choose h else 1
    let Sy : Finset (N × Subgroup N) := Iy.image (fun p => (pickN p, p.2.subgroupOf N))
    have hcard_eq : (unionCard N Sy : ℕ) ≤ ((unionSet G S).filter (fun x => π x = π g₀)).card := by
      unfold unionCard
      refine Finset.card_le_card_of_injOn (fun n : N => g₀ * (n : G)) ?_ ?_
      · intro n hn
        simp only [Finset.mem_coe, unionSet, Finset.mem_filter, Finset.mem_univ, true_and, Sy, Finset.mem_image] at hn ⊢
        rcases hn with ⟨q, ⟨p, hpIy, rfl⟩, ⟨k, hk, hkn⟩⟩
        have hpS : p ∈ S := (Finset.mem_filter.mp hpIy).1
        have hex_x : ∃ x : G, x ∈ p.1 • (p.2 : Set G) ∧ π x = π g₀ := (Finset.mem_filter.mp hpIy).2
        have hex_n : ∃ m : N, g₀ * (m : G) ∈ p.1 • (p.2 : Set G) := by
          rcases hex_x with ⟨x, hxp, hπx⟩
          have hmemN : g₀⁻¹ * x ∈ N := by
            rw [← QuotientGroup.eq_one_iff]
            change π (g₀⁻¹ * x) = 1
            rw [map_mul, map_inv, hπx, inv_mul_cancel]
          exact ⟨⟨g₀⁻¹ * x, hmemN⟩, by simpa [mul_assoc] using hxp⟩
        have hpick : g₀ * (pickN p : G) ∈ p.1 • (p.2 : Set G) := by
          simp only [pickN, hex_n, ↓reduceDIte]
          exact Classical.choose_spec hex_n
        rcases hpick with ⟨h₁, hh₁, hmul₁⟩
        simp only [smul_eq_mul] at hmul₁ hkn
        refine ⟨⟨p, hpS, h₁ * (k : G), p.2.mul_mem hh₁ hk, ?_⟩, ?_⟩
        · simp only [smul_eq_mul]
          rw [← mul_assoc, hmul₁, ← hkn, Submonoid.coe_mul, mul_assoc]
        · rw [map_mul]
          have hn1 : π (n : G) = 1 := (QuotientGroup.eq_one_iff (n : G)).mpr n.2
          rw [hn1, mul_one]
      · intro n₁ _ n₂ _ heq
        exact Subtype.ext (mul_left_cancel heq)
    have hsun_le : (sunLHS N Sy : ℚ) ≤ sunDefect N * (unionCard N Sy : ℚ) :=
      sunLHS_le_sunDefect_mul_unionCard N Sy
    have hdiv_sub :
        (Nat.card N).divisors.filter (fun d =>
          ∃ p ∈ S, d ∣ Nat.card (p.2.subgroupOf N) ∧ π g₀ ∈ π p.1 • (p.2.map π : Set (G ⧸ N))) ⊆
        sunDivisors N Sy := by
      intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd.2 with ⟨p, hpS, hdp, hmemy⟩
      rw [mem_sunDivisors]
      rcases hmemy with ⟨q, ⟨h, hh, rfl⟩, hqeq⟩
      have hpIy : p ∈ Iy := by
        simp only [Iy, Finset.mem_filter]
        simp only [smul_eq_mul] at hqeq
        refine ⟨hpS, p.1 * h, ⟨h, hh, rfl⟩, ?_⟩
        rw [map_mul, hqeq]
      exact ⟨(pickN p, p.2.subgroupOf N), Finset.mem_image_of_mem _ hpIy, hdp⟩
    calc (∑ d ∈ (Nat.card N).divisors,
            if ∃ p ∈ S, d ∣ Nat.card (p.2.subgroupOf N) ∧ π g₀ ∈ π p.1 • (p.2.map π : Set (G ⧸ N))
            then (Nat.totient d : ℚ) else 0)
        = ((∑ d ∈ (Nat.card N).divisors.filter (fun d =>
            ∃ p ∈ S, d ∣ Nat.card (p.2.subgroupOf N) ∧ π g₀ ∈ π p.1 • (p.2.map π : Set (G ⧸ N))),
              Nat.totient d : ℕ) : ℚ) := by
          rw [← Finset.sum_filter, Nat.cast_sum]
      _ ≤ (sunLHS N Sy : ℚ) := by
          exact_mod_cast Finset.sum_le_sum_of_subset hdiv_sub
      _ ≤ sunDefect N * (unionCard N Sy : ℚ) := hsun_le
      _ ≤ sunDefect N * (((unionSet G S).filter (fun x => π x = π g₀)).card : ℚ) := by
          apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_eq) (le_of_lt (sunDefect_pos N))
  -- Step 3: Sum over `y : G ⧸ N`, swap sums, and apply `sunDefect (G ⧸ N)` on each `d ∣ |N|`
  have hsum_y :
      ∑ d ∈ (Nat.card N).divisors,
        (Nat.totient d : ℚ) *
          (unionCard (G ⧸ N) ((S.filter (fun p => d ∣ Nat.card (p.2.subgroupOf N))).image
            (fun p => (π p.1, p.2.map π))) : ℚ) ≤
      sunDefect N * (unionCard G S : ℚ) := by
    calc ∑ d ∈ (Nat.card N).divisors,
          (Nat.totient d : ℚ) *
            (unionCard (G ⧸ N) ((S.filter (fun p => d ∣ Nat.card (p.2.subgroupOf N))).image
              (fun p => (π p.1, p.2.map π))) : ℚ)
        = ∑ d ∈ (Nat.card N).divisors, ∑ y : G ⧸ N,
            if ∃ p ∈ S, d ∣ Nat.card (p.2.subgroupOf N) ∧ y ∈ π p.1 • (p.2.map π : Set (G ⧸ N))
            then (Nat.totient d : ℚ) else 0 := by
          apply Finset.sum_congr rfl
          intro d _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          norm_cast
          unfold unionCard unionSet
          congr 1
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨q, ⟨p, ⟨hpS, hdp⟩, rfl⟩, hyq⟩
            exact ⟨p, hpS, hdp, hyq⟩
          · rintro ⟨p, hpS, hdp, hyp⟩
            exact ⟨(π p.1, p.2.map π), ⟨p, ⟨hpS, hdp⟩, rfl⟩, hyp⟩
      _ = ∑ y : G ⧸ N, ∑ d ∈ (Nat.card N).divisors,
            if ∃ p ∈ S, d ∣ Nat.card (p.2.subgroupOf N) ∧ y ∈ π p.1 • (p.2.map π : Set (G ⧸ N))
            then (Nat.totient d : ℚ) else 0 := Finset.sum_comm
      _ ≤ ∑ y : G ⧸ N, sunDefect N * (((unionSet G S).filter (fun x => π x = y)).card : ℚ) :=
          Finset.sum_le_sum (fun y _ => hfiber_bound y)
      _ = sunDefect N * (unionCard G S : ℚ) := by
          rw [← Finset.mul_sum, hfiber_sum, Nat.cast_sum]
  -- Step 4: Bound each quotient union by `sunDefect (G ⧸ N)` and apply `double_sunLHS_ge_sunLHS`!
  have hstep4 :
      ((∑ d ∈ (Nat.card N).divisors, Nat.totient d *
        ∑ c ∈ ((S.filter (fun p => d ∣ Nat.card (p.2.subgroupOf N))).biUnion
          (fun p => (Nat.card (p.2.map π)).divisors)), Nat.totient c : ℕ) : ℚ) ≤
      sunDefect N * sunDefect (G ⧸ N) * (unionCard G S : ℚ) := by
    have hq_bound : ∀ d ∈ (Nat.card N).divisors,
        ((∑ c ∈ ((S.filter (fun p => d ∣ Nat.card (p.2.subgroupOf N))).biUnion
          (fun p => (Nat.card (p.2.map π)).divisors)), Nat.totient c : ℕ) : ℚ) ≤
        sunDefect (G ⧸ N) *
          (unionCard (G ⧸ N) ((S.filter (fun p => d ∣ Nat.card (p.2.subgroupOf N))).image
            (fun p => (π p.1, p.2.map π))) : ℚ) := by
      intro d _
      have hbi : (S.filter (fun p => d ∣ Nat.card (p.2.subgroupOf N))).biUnion
            (fun p => (Nat.card (p.2.map π)).divisors) =
          sunDivisors (G ⧸ N) ((S.filter (fun p => d ∣ Nat.card (p.2.subgroupOf N))).image
            (fun p => (π p.1, p.2.map π))) := by
        ext c
        simp only [sunDivisors, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨p, hp, hc⟩
          exact ⟨(π p.1, p.2.map π), ⟨p, hp, rfl⟩, hc⟩
        · rintro ⟨q, ⟨p, hp, rfl⟩, hc⟩
          exact ⟨p, hp, hc⟩
      rw [hbi]
      exact sunLHS_le_sunDefect_mul_unionCard (G ⧸ N) _
    calc ((∑ d ∈ (Nat.card N).divisors, Nat.totient d *
            ∑ c ∈ ((S.filter (fun p => d ∣ Nat.card (p.2.subgroupOf N))).biUnion
              (fun p => (Nat.card (p.2.map π)).divisors)), Nat.totient c : ℕ) : ℚ)
        = ∑ d ∈ (Nat.card N).divisors, (Nat.totient d : ℚ) *
            ((∑ c ∈ ((S.filter (fun p => d ∣ Nat.card (p.2.subgroupOf N))).biUnion
              (fun p => (Nat.card (p.2.map π)).divisors)), Nat.totient c : ℕ) : ℚ) := by
          push_cast; rfl
      _ ≤ ∑ d ∈ (Nat.card N).divisors, (Nat.totient d : ℚ) *
            (sunDefect (G ⧸ N) *
              (unionCard (G ⧸ N) ((S.filter (fun p => d ∣ Nat.card (p.2.subgroupOf N))).image
                (fun p => (π p.1, p.2.map π))) : ℚ)) :=
          Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (hq_bound d hd) (Nat.cast_nonneg _))
      _ = sunDefect (G ⧸ N) * ∑ d ∈ (Nat.card N).divisors, (Nat.totient d : ℚ) *
            (unionCard (G ⧸ N) ((S.filter (fun p => d ∣ Nat.card (p.2.subgroupOf N))).image
              (fun p => (π p.1, p.2.map π))) : ℚ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _; ring
      _ ≤ sunDefect (G ⧸ N) * (sunDefect N * (unionCard G S : ℚ)) :=
          mul_le_mul_of_nonneg_left hsum_y (le_of_lt (sunDefect_pos (G ⧸ N)))
      _ = sunDefect N * sunDefect (G ⧸ N) * (unionCard G S : ℚ) := by ring
  have hconv := double_sunLHS_ge_sunLHS S (q := Nat.card (G ⧸ N)) (n := Nat.card N)
    Nat.card_pos Nat.card_pos
    (fun p => Nat.card (p.2.map π)) (fun p => Nat.card (p.2.subgroupOf N))
    (fun p _ => Subgroup.card_subgroup_dvd_card (p.2.map π))
    (fun p _ => Subgroup.card_subgroup_dvd_card (p.2.subgroupOf N))
  have hLHS_match : sunLHS G S =
      ∑ m ∈ S.biUnion (fun p => (Nat.card (p.2.map π) * Nat.card (p.2.subgroupOf N)).divisors),
        Nat.totient m := by
    unfold sunLHS sunDivisors
    congr 1
    apply Finset.biUnion_congr rfl
    intro p _
    rw [card_map_mul_card_inf N p.2]
  rw [hLHS_match]
  exact le_trans (Nat.cast_le.mpr hconv) hstep4

/-- Every group of prime order has Sun defect `1`. -/
lemma sunDefect_of_card_prime {p : ℕ} (hp : p.Prime) (hcard : Fintype.card G = p) :
    sunDefect G = 1 := by
  apply le_antisymm _ (one_le_sunDefect G)
  rw [sunDefect_le_iff]
  intro S hS
  rw [one_mul]
  norm_cast
  by_cases htop : ∃ q ∈ S, Nat.card q.2 = p
  · rcases htop with ⟨q, hqS, hqcard⟩
    have hqtop : q.2 = ⊤ :=
      Subgroup.eq_top_of_card_eq q.2 (by rw [hqcard, Nat.card_eq_fintype_card, hcard])
    have hu : unionCard G S = p := by
      have h1 : unionSet G S = Finset.univ := by
        ext x
        simp only [unionSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨q, hqS, q.1⁻¹ * x, ?_, mul_inv_cancel_left q.1 x⟩
        rw [hqtop]; trivial
      simp [unionCard, h1, hcard]
    rw [hu]
    calc sunLHS G S ≤ ∑ d ∈ (Fintype.card G).divisors, Nat.totient d :=
          Finset.sum_le_sum_of_subset (sunDivisors_subset_card_divisors G S)
      _ = p := by rw [Nat.sum_totient, hcard]
  · have hsub : sunDivisors G S ⊆ {1} := by
      intro d hd
      rw [mem_sunDivisors] at hd
      rcases hd with ⟨q, hqS, hdq⟩
      have hdvd : Nat.card q.2 ∣ p := by
        rw [← hcard, ← Nat.card_eq_fintype_card]
        exact Subgroup.card_subgroup_dvd_card q.2
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · rw [h1] at hdq
        exact Finset.mem_singleton.mpr (Nat.eq_one_of_dvd_one hdq)
      · exfalso; exact htop ⟨q, hqS, hp'⟩
    calc sunLHS G S ≤ ∑ d ∈ ({1} : Finset ℕ), Nat.totient d := Finset.sum_le_sum_of_subset hsub
      _ = 1 := by simp
      _ ≤ unionCard G S := unionCard_pos_of_nonempty G hS

/-- Every trivial group has Sun defect `1`. -/
lemma sunDefect_of_card_one (hcard : Fintype.card G = 1) : sunDefect G = 1 := by
  apply le_antisymm _ (one_le_sunDefect G)
  rw [sunDefect_le_iff]
  intro S hS
  rw [one_mul]
  norm_cast
  calc sunLHS G S ≤ ∑ d ∈ (Fintype.card G).divisors, Nat.totient d :=
        Finset.sum_le_sum_of_subset (sunDivisors_subset_card_divisors G S)
    _ = 1 := by rw [Nat.sum_totient, hcard]
    _ ≤ unionCard G S := unionCard_pos_of_nonempty G hS

/-- Strict subgroup cardinality drop for finite groups (immune to Mathlib API renames). -/
lemma subgroup_card_lt_card_of_ne_top {H : Type*} [Group H] [Finite H]
    {K : Subgroup H} (hK : K ≠ ⊤) : Nat.card K < Nat.card H := by
  have hlag := Subgroup.index_mul_card K
  have hne1 : K.index ≠ 1 := fun h1 => hK (Subgroup.index_eq_one.mp h1)
  have hpos : 0 < Nat.card K := Nat.card_pos
  have hipos : 0 < K.index := by
    by_contra h0
    have : K.index = 0 := by omega
    rw [this, zero_mul] at hlag
    have := Nat.card_pos (α := H)
    omega
  have h2 : 2 ≤ K.index := by omega
  nlinarith

lemma subgroup_card_lt_of_lt {H : Type*} [Group H] [Finite H]
    {K L : Subgroup H} (h : K < L) : Nat.card K < Nat.card L := by
  have hle : K ≤ L := le_of_lt h
  have hne : K.subgroupOf L ≠ ⊤ := by
    intro htop
    apply ne_of_lt h
    exact le_antisymm hle (fun x hx => (htop.symm ▸ Subgroup.mem_top (⟨x, hx⟩ : L) : (⟨x, hx⟩ : L) ∈ K.subgroupOf L))
  have hcard : Nat.card (K.subgroupOf L) = Nat.card K :=
    Nat.card_congr
      { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, hle hx⟩, hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← hcard]
  exact subgroup_card_lt_card_of_ne_top hne

lemma card_alternatingGroup_fin (n : ℕ) (hn : 2 ≤ n) :
    2 * Fintype.card (alternatingGroup (Fin n)) = n.factorial := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩,
        Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)⟩
  have hker : (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ).ker = alternatingGroup (Fin n) := by
    ext g; exact Equiv.Perm.mem_alternatingGroup.symm
  have h1 := Subgroup.index_mul_card (alternatingGroup (Fin n))
  have h2 : (alternatingGroup (Fin n)).index = 2 := by
    rw [Subgroup.index_eq_card, ← hker]
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv]
    rw [Nat.card_eq_fintype_card]; decide
  rw [h2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h1
  exact h1

/-- **New 3-Line Proof of Z.-W. Sun's 2004 Theorem:**
Every finite solvable group `G` satisfies `sunDefect G = 1`. -/
theorem sunDefect_solvable [Group.IsSolvable G] : sunDefect G = 1 := by
  -- Strong induction on `n = Fintype.card G`
  suffices ∀ n : ℕ, ∀ (H : Type _) [Group H] [Fintype H] [Group.IsSolvable H],
      Fintype.card H = n → sunDefect H = 1 from this (Fintype.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ _ hcard
    by_cases hn1 : n ≤ 1
    · have h1 : Fintype.card H = 1 := le_antisymm (hcard.symm ▸ hn1) Fintype.card_pos
      exact sunDefect_of_card_one h1
    · push Not at hn1
      haveI : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp (hcard.symm ▸ hn1)
      -- First handle the case where `H` is abelian (pick a prime-order cyclic subgroup via Cauchy)
      by_cases hab : commutator H = ⊥
      · have hcomm : ∀ x y : H, x * y = y * x := by
          intro x y
          letI : Bracket H H := commutatorElement
          have hmem : ⁅x, y⁆ ∈ (⊥ : Subgroup H) :=
            hab ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
          rw [Subgroup.mem_bot] at hmem
          change x * y * x⁻¹ * y⁻¹ = 1 at hmem
          calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
            _ = 1 * (y * x) := by rw [hmem]
            _ = y * x := one_mul _
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt (hcard.symm ▸ hn1))
        haveI : Fact p.Prime := ⟨hp⟩
        obtain ⟨x, hxord⟩ := exists_prime_orderOf_dvd_card p hpdvd
        let K : Subgroup H := Subgroup.zpowers x
        haveI hKnorm : K.Normal := ⟨fun a ha g => by
          rw [show g * a * g⁻¹ = a from by rw [hcomm g a, mul_inv_cancel_right]]
          exact ha⟩
        letI : Fintype K := Fintype.ofFinite K
        letI : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
        have hKcard : Fintype.card K = p := by
          rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hxord]
        have hKdelta : sunDefect K = 1 := sunDefect_of_card_prime hp hKcard
        have hQlt : Fintype.card (H ⧸ K) < n := by
          have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup K
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            hcard, hKcard] at hlag
          have hQpos : 0 < Fintype.card (H ⧸ K) := Fintype.card_pos
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        have hQdelta : sunDefect (H ⧸ K) = 1 := ih _ hQlt (H ⧸ K) rfl
        have hle := sunDefect_mul_le K
        rw [hKdelta, hQdelta, one_mul] at hle
        exact le_antisymm hle (one_le_sunDefect H)
      · -- Non-abelian solvable: `⊥ < commutator H < ⊤`, so BOTH `commutator H` and `H ⧸ commutator H` are strictly smaller!
        let D : Subgroup H := commutator H
        have hDne : D ≠ ⊤ := by
          intro htop
          have hder : ∀ k : ℕ, Subgroup.derivedSeries H k = ⊤ := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [Subgroup.derivedSeries_succ, ihk]
              exact htop
          obtain ⟨k, hk⟩ := (inferInstance : Group.IsSolvable H).solvable
          have : (⊤ : Subgroup H) = ⊥ := (hder k).symm.trans hk
          exact bot_ne_top this.symm
        letI : Fintype D := Fintype.ofFinite D
        letI : Fintype (H ⧸ D) := Fintype.ofFinite (H ⧸ D)
        have hDcard_lt : Fintype.card D < n := by
          rw [← hcard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
          exact subgroup_card_lt_card_of_ne_top hDne
        have hQcard_lt : Fintype.card (H ⧸ D) < n := by
          have hDgt1 : 1 < Fintype.card D := by
            have hne : D ≠ ⊥ := hab
            have hpos := Fintype.card_pos (α := D)
            by_contra hle
            have h1 : Fintype.card D = 1 := by omega
            apply hne
            rw [Subgroup.eq_bot_iff_forall]
            intro x hx
            haveI : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp (by omega)
            exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : D) 1)
          have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup D
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at hlag
          have hQpos : 0 < Fintype.card (H ⧸ D) := Fintype.card_pos
          nlinarith
        have hDdelta : sunDefect D = 1 := ih _ hDcard_lt D rfl
        have hQdelta : sunDefect (H ⧸ D) = 1 := ih _ hQcard_lt (H ⧸ D) rfl
        have hle := sunDefect_mul_le D
        rw [hDdelta, hQdelta, one_mul] at hle
        exact le_antisymm hle (one_le_sunDefect H)

end Submultiplicativity

/-! ### Elementary 1-, 2-, and 3-Coset Bounds & Exact `δ(A₅) = 8/7` -/

section ElementaryCosetBounds

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
lemma card_coset_eq (g : G) (H : Subgroup G) :
    (Finset.univ.filter (fun x : G => x ∈ g • (H : Set G))).card = Nat.card H := by
  letI : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  refine Finset.card_bij (fun x hx => (⟨g⁻¹ * x, ?_⟩ : H)) ?_ ?_ ?_
  · rcases (Finset.mem_filter.mp hx).2 with ⟨h, hh, hmul⟩
    simp only [smul_eq_mul] at hmul
    rw [← hmul, inv_mul_cancel_left]
    exact hh
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ _ x₂ _ heq
    exact mul_left_cancel (congrArg Subtype.val heq)
  · intro h _
    refine ⟨g * h.1, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h.1, h.2, rfl⟩

open scoped Classical in
lemma card_inter_cosets_le_gcd (g₁ g₂ : G) (H₁ H₂ : Subgroup G) :
    (Finset.univ.filter (fun x : G => x ∈ g₁ • (H₁ : Set G) ∧ x ∈ g₂ • (H₂ : Set G))).card ≤
      Nat.gcd (Nat.card H₁) (Nat.card H₂) := by
  by_cases hne : ∃ x₀ : G, x₀ ∈ g₁ • (H₁ : Set G) ∧ x₀ ∈ g₂ • (H₂ : Set G)
  · rcases hne with ⟨x₀, hx₁, hx₂⟩
    have hcard : (Finset.univ.filter (fun x : G => x ∈ g₁ • (H₁ : Set G) ∧ x ∈ g₂ • (H₂ : Set G))).card =
        Nat.card (H₁ ⊓ H₂ : Subgroup G) := by
      letI : Fintype (H₁ ⊓ H₂ : Subgroup G) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      refine Finset.card_bij (fun x hx => (⟨x₀⁻¹ * x, ?_⟩ : (H₁ ⊓ H₂ : Subgroup G))) ?_ ?_ ?_
      · rcases (Finset.mem_filter.mp hx).2 with ⟨hx1, hx2⟩
        rcases hx₁ with ⟨a₁, ha₁, ha₁eq⟩
        rcases hx1 with ⟨b₁, hb₁, h1⟩
        rcases hx₂ with ⟨a₂, ha₂, h2⟩
        rcases hx2 with ⟨b₂, hb₂, h3⟩
        simp only [smul_eq_mul] at ha₁eq h1 h2 h3
        refine ⟨?_, ?_⟩
        · have : x₀⁻¹ * x = a₁⁻¹ * b₁ := by
            rw [← ha₁eq, ← h1, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
          rw [this]; exact H₁.mul_mem (H₁.inv_mem ha₁) hb₁
        · have : x₀⁻¹ * x = a₂⁻¹ * b₂ := by
            rw [← h2, ← h3, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
          rw [this]; exact H₂.mul_mem (H₂.inv_mem ha₂) hb₂
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ heq
        exact mul_left_cancel (congrArg Subtype.val heq)
      · intro ⟨k, hk₁, hk₂⟩ _
        refine ⟨x₀ * k, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx₁ with ⟨a₁, ha₁, ha₁eq⟩
        rcases hx₂ with ⟨a₂, ha₂, h2⟩
        simp only [smul_eq_mul] at ha₁eq h2
        refine ⟨⟨a₁ * k, H₁.mul_mem ha₁ hk₁, ?_⟩, ⟨a₂ * k, H₂.mul_mem ha₂ hk₂, ?_⟩⟩
        · simp only [smul_eq_mul]; rw [← mul_assoc, ha₁eq]
        · simp only [smul_eq_mul]; rw [← mul_assoc, h2]
    rw [hcard]
    have hd1 : Nat.card (H₁ ⊓ H₂ : Subgroup G) ∣ Nat.card H₁ :=
      Subgroup.card_dvd_of_le inf_le_left
    have hd2 : Nat.card (H₁ ⊓ H₂ : Subgroup G) ∣ Nat.card H₂ :=
      Subgroup.card_dvd_of_le inf_le_right
    have hd : Nat.card (H₁ ⊓ H₂ : Subgroup G) ∣ Nat.gcd (Nat.card H₁) (Nat.card H₂) :=
      Nat.dvd_gcd hd1 hd2
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ Nat.card_pos) hd
  · push Not at hne
    have hempty : Finset.univ.filter (fun x : G => x ∈ g₁ • (H₁ : Set G) ∧ x ∈ g₂ • (H₂ : Set G)) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun ⟨h1, h2⟩ => hne x h1 h2
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Elementary 1-coset lower bound on `unionCard`. -/
lemma one_coset_union_card_ge {S : Finset (G × Subgroup G)} {p : G × Subgroup G} (hp : p ∈ S) :
    Nat.card p.2 ≤ unionCard G S := by
  classical
  rw [← card_coset_eq p.1 p.2]
  apply Finset.card_le_card
  intro x hx
  simp only [unionSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨p, hp, hx⟩

/-- Elementary 2-coset lower bound on `unionCard`:
`|H₁| + |H₂| - gcd(|H₁|, |H₂|) ≤ |⋃ S|`. -/
lemma two_coset_union_card_ge {S : Finset (G × Subgroup G)} {p₁ p₂ : G × Subgroup G}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) :
    Nat.card p₁.2 + Nat.card p₂.2 - Nat.gcd (Nat.card p₁.2) (Nat.card p₂.2) ≤ unionCard G S := by
  classical
  let C₁ := Finset.univ.filter (fun x : G => x ∈ p₁.1 • (p₁.2 : Set G))
  let C₂ := Finset.univ.filter (fun x : G => x ∈ p₂.1 • (p₂.2 : Set G))
  have hsub : C₁ ∪ C₂ ⊆ unionSet G S := by
    intro x hx
    simp only [Finset.mem_union, C₁, C₂, unionSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with h | h
    · exact ⟨p₁, hp₁, h⟩
    · exact ⟨p₂, hp₂, h⟩
  have hiu := Finset.card_union_add_card_inter C₁ C₂
  have hc1 : C₁.card = Nat.card p₁.2 := card_coset_eq p₁.1 p₁.2
  have hc2 : C₂.card = Nat.card p₂.2 := card_coset_eq p₂.1 p₂.2
  have hinter : (C₁ ∩ C₂).card ≤ Nat.gcd (Nat.card p₁.2) (Nat.card p₂.2) := by
    have : C₁ ∩ C₂ = Finset.univ.filter (fun x : G => x ∈ p₁.1 • (p₁.2 : Set G) ∧ x ∈ p₂.1 • (p₂.2 : Set G)) := by
      ext x; simp [C₁, C₂]
    rw [this]
    exact card_inter_cosets_le_gcd p₁.1 p₂.1 p₁.2 p₂.2
  have hle : (C₁ ∪ C₂).card ≤ unionCard G S := Finset.card_le_card hsub
  omega

/-- Elementary 3-coset lower bound on `unionCard`:
`(b + c - gcd(b, c)) + (a - gcd(a, b) - gcd(a, c)) ≤ |⋃ S|`. -/
lemma three_coset_union_card_ge {S : Finset (G × Subgroup G)} {p₁ p₂ p₃ : G × Subgroup G}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp₃ : p₃ ∈ S) :
    (Nat.card p₂.2 + Nat.card p₃.2 - Nat.gcd (Nat.card p₂.2) (Nat.card p₃.2)) +
      (Nat.card p₁.2 - Nat.gcd (Nat.card p₁.2) (Nat.card p₂.2) -
        Nat.gcd (Nat.card p₁.2) (Nat.card p₃.2)) ≤ unionCard G S := by
  classical
  let C₁ := Finset.univ.filter (fun x : G => x ∈ p₁.1 • (p₁.2 : Set G))
  let C₂ := Finset.univ.filter (fun x : G => x ∈ p₂.1 • (p₂.2 : Set G))
  let C₃ := Finset.univ.filter (fun x : G => x ∈ p₃.1 • (p₃.2 : Set G))
  have hsub : C₁ ∪ (C₂ ∪ C₃) ⊆ unionSet G S := by
    intro x hx
    simp only [Finset.mem_union, C₁, C₂, C₃, unionSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with h | h | h
    · exact ⟨p₁, hp₁, h⟩
    · exact ⟨p₂, hp₂, h⟩
    · exact ⟨p₃, hp₃, h⟩
  have hiu23 := Finset.card_union_add_card_inter C₂ C₃
  have hiu1 := Finset.card_union_add_card_inter C₁ (C₂ ∪ C₃)
  have hc1 : C₁.card = Nat.card p₁.2 := card_coset_eq p₁.1 p₁.2
  have hc2 : C₂.card = Nat.card p₂.2 := card_coset_eq p₂.1 p₂.2
  have hc3 : C₃.card = Nat.card p₃.2 := card_coset_eq p₃.1 p₃.2
  have hi23 : (C₂ ∩ C₃).card ≤ Nat.gcd (Nat.card p₂.2) (Nat.card p₃.2) := by
    have : C₂ ∩ C₃ = Finset.univ.filter (fun x : G => x ∈ p₂.1 • (p₂.2 : Set G) ∧ x ∈ p₃.1 • (p₃.2 : Set G)) := by
      ext x; simp [C₂, C₃]
    rw [this]; exact card_inter_cosets_le_gcd p₂.1 p₃.1 p₂.2 p₃.2
  have hi12 : (C₁ ∩ C₂).card ≤ Nat.gcd (Nat.card p₁.2) (Nat.card p₂.2) := by
    have : C₁ ∩ C₂ = Finset.univ.filter (fun x : G => x ∈ p₁.1 • (p₁.2 : Set G) ∧ x ∈ p₂.1 • (p₂.2 : Set G)) := by
      ext x; simp [C₁, C₂]
    rw [this]; exact card_inter_cosets_le_gcd p₁.1 p₂.1 p₁.2 p₂.2
  have hi13 : (C₁ ∩ C₃).card ≤ Nat.gcd (Nat.card p₁.2) (Nat.card p₃.2) := by
    have : C₁ ∩ C₃ = Finset.univ.filter (fun x : G => x ∈ p₁.1 • (p₁.2 : Set G) ∧ x ∈ p₃.1 • (p₃.2 : Set G)) := by
      ext x; simp [C₁, C₃]
    rw [this]; exact card_inter_cosets_le_gcd p₁.1 p₃.1 p₁.2 p₃.2
  have hi1_23 : (C₁ ∩ (C₂ ∪ C₃)).card ≤ (C₁ ∩ C₂).card + (C₁ ∩ C₃).card := by
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_le _ _
  have hle : (C₁ ∪ (C₂ ∪ C₃)).card ≤ unionCard G S := Finset.card_le_card hsub
  have h23_le : (C₂ ∪ C₃).card ≤ (C₁ ∪ (C₂ ∪ C₃)).card := Finset.card_le_card Finset.subset_union_right
  omega

/-- Sun divisor-totient sum of a finite set of subgroup orders `A`. -/
def sunOrderSum (A : Finset ℕ) : ℕ :=
  ∑ d ∈ A.biUnion Nat.divisors, Nat.totient d

lemma sunOrderSum_two (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    sunOrderSum {a, b} = a + b - Nat.gcd a b := by
  unfold sunOrderSum
  have hunion : ({a, b} : Finset ℕ).biUnion Nat.divisors = a.divisors ∪ b.divisors := by
    simp [Finset.biUnion_insert]
  rw [hunion]
  have hinter : a.divisors ∩ b.divisors = (Nat.gcd a b).divisors := by
    ext d
    simp only [Finset.mem_inter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨⟨h1, h2⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left b ha)⟩,
      fun ⟨⟨h1, h2⟩, _⟩ => ⟨⟨h1, Nat.ne_of_gt ha⟩, ⟨h2, Nat.ne_of_gt hb⟩⟩⟩
  have hiu := Finset.sum_union_inter (s₁ := a.divisors) (s₂ := b.divisors) (f := Nat.totient)
  rw [hinter, Nat.sum_totient, Nat.sum_totient, Nat.sum_totient] at hiu
  have hle : Nat.gcd a b ≤ a + b := le_trans (Nat.gcd_le_left b ha) (Nat.le_add_right a b)
  omega

/-- Maximal elements of a `Finset ℕ` under divisibility (an antichain with the same divisor union). -/
def maxUnderDvd (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun a => ∀ b ∈ A, a ∣ b → b = a)

lemma sunOrderSum_maxUnderDvd {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) :
    sunOrderSum (maxUnderDvd A) = sunOrderSum A := by
  unfold sunOrderSum
  congr 1
  ext d
  simp only [Finset.mem_biUnion, Nat.mem_divisors, maxUnderDvd, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, _⟩, hda, ha0⟩
    exact ⟨a, ha, hda, ha0⟩
  · rintro ⟨a, ha, hda, ha0⟩
    -- Pick the largest multiple of `a` in `A`
    let M := A.filter (fun b => a ∣ b)
    have hMne : M.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, dvd_refl a⟩⟩
    obtain ⟨m, hm, hmax⟩ := M.exists_max_image id hMne
    have hmA : m ∈ A := (Finset.mem_filter.mp hm).1
    have ham : a ∣ m := (Finset.mem_filter.mp hm).2
    refine ⟨m, ⟨hmA, fun b hb hmb => ?_⟩, dvd_trans hda ham, Nat.ne_of_gt (hpos m hmA)⟩
    have hbM : b ∈ M := Finset.mem_filter.mpr ⟨hb, dvd_trans ham hmb⟩
    have hle1 : b ≤ m := hmax b hbM
    have hle2 : m ≤ b := Nat.le_of_dvd (hpos b hb) hmb
    exact le_antisymm hle1 hle2

/-- **Elementary 2-Coset Bound:** Any coset family whose maximal subgroup orders form an
antichain of size `≤ 2` satisfies Sun's bound with constant `1`! -/
lemma sunLHS_le_unionCard_of_card_max_le_two (S : Finset (G × Subgroup G))
    (hS : S.Nonempty) (hcard : (maxUnderDvd (S.image (fun p => Nat.card p.2))).card ≤ 2) :
    sunLHS G S ≤ unionCard G S := by
  classical
  let A := S.image (fun p => Nat.card p.2)
  have hpos : ∀ a ∈ A, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨p, _, rfl⟩
    exact Nat.card_pos
  have hLHS : sunLHS G S = sunOrderSum (maxUnderDvd A) := by
    rw [sunOrderSum_maxUnderDvd hpos]
    unfold sunLHS sunDivisors sunOrderSum A
    congr 1
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_image]
    exact ⟨fun ⟨p, hp, hd⟩ => ⟨Nat.card p.2, ⟨p, hp, rfl⟩, hd⟩,
      fun ⟨_, ⟨p, hp, rfl⟩, hd⟩ => ⟨p, hp, hd⟩⟩
  rw [hLHS]
  let M := maxUnderDvd A
  have hAne : A.Nonempty := hS.image _
  have hMne : M.Nonempty := by
    obtain ⟨m, hm, hmax⟩ := A.exists_max_image id hAne
    refine ⟨m, Finset.mem_filter.mpr ⟨hm, fun b hb hmb => ?_⟩⟩
    exact le_antisymm (hmax b hb) (Nat.le_of_dvd (hpos b hb) hmb)
  have hMle2 : M.card = 1 ∨ M.card = 2 := by
    have hposM := Finset.card_pos.mpr hMne
    have hleM : M.card ≤ 2 := hcard
    omega
  rcases hMle2 with h1 | h2
  · obtain ⟨a, haeq⟩ := Finset.card_eq_one.mp h1
    have haA : a ∈ A := (Finset.mem_filter.mp (haeq ▸ Finset.mem_singleton_self a)).1
    rcases Finset.mem_image.mp haA with ⟨p, hpS, rfl⟩
    rw [show maxUnderDvd A = {Nat.card p.2} from haeq]
    unfold sunOrderSum
    rw [Finset.singleton_biUnion, Nat.sum_totient]
    exact one_coset_union_card_ge hpS
  · obtain ⟨a, b, hab, haeq⟩ := Finset.card_eq_two.mp h2
    have haA : a ∈ A := (Finset.mem_filter.mp (haeq ▸ Finset.mem_insert_self a {b})).1
    have hbA : b ∈ A := (Finset.mem_filter.mp (haeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    rcases Finset.mem_image.mp haA with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hbA with ⟨p₂, hp₂, rfl⟩
    rw [show maxUnderDvd A = {Nat.card p₁.2, Nat.card p₂.2} from haeq]
    rw [sunOrderSum_two _ _ Nat.card_pos Nat.card_pos]
    exact two_coset_union_card_ge hp₁ hp₂

/-- Lower bound on union size for an antichain `A` of subgroup orders using 1-, 2-, and 3-coset bounds. -/
def antichainLB3 (A : Finset ℕ) : ℕ :=
  let lb2 := A.sup (fun b => A.sup (fun c => b + c - Nat.gcd b c))
  let lb3 := A.sup (fun a => A.sup (fun b => A.sup (fun c =>
    (b + c - Nat.gcd b c) + (a - Nat.gcd a b - Nat.gcd a c))))
  max lb2 lb3

lemma antichainLB3_le_unionCard {S : Finset (G × Subgroup G)}
    {A : Finset ℕ} (hA : A ⊆ S.image (fun p => Nat.card p.2)) :
    antichainLB3 A ≤ unionCard G S := by
  unfold antichainLB3
  refine max_le ?_ ?_
  · apply Finset.sup_le; intro b hb
    apply Finset.sup_le; intro c hc
    rcases Finset.mem_image.mp (hA hb) with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp (hA hc) with ⟨p₂, hp₂, rfl⟩
    exact two_coset_union_card_ge hp₁ hp₂
  · apply Finset.sup_le; intro a ha
    apply Finset.sup_le; intro b hb
    apply Finset.sup_le; intro c hc
    rcases Finset.mem_image.mp (hA ha) with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp (hA hb) with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_image.mp (hA hc) with ⟨p₃, hp₃, rfl⟩
    exact three_coset_union_card_ge hp₁ hp₂ hp₃

/-- **Master Elementary Antichain Criterion for `sunDefect G ≤ δ`:**
If `ords` contains all proper subgroup orders of `G`, `1 ≤ δ`, and every divisibility antichain
`A ⊆ ords` with `|A| ≥ 3` satisfies `sunOrderSum A ≤ δ * antichainLB3 A`, then `sunDefect G ≤ δ`. -/
theorem sunDefect_le_of_antichains (ords : Finset ℕ)
    (hords : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ∈ ords)
    {δ : ℚ} (hδ1 : 1 ≤ δ)
    (hantichain : ∀ A ∈ ords.powerset, 3 ≤ A.card →
      (∀ a ∈ A, ∀ b ∈ A, a ∣ b → b = a) →
      (sunOrderSum A : ℚ) ≤ δ * (antichainLB3 A : ℚ)) :
    sunDefect G ≤ δ := by
  classical
  rw [sunDefect_le_iff]
  intro S hS
  by_cases htop : ∃ p ∈ S, p.2 = ⊤
  · rcases htop with ⟨p, hpS, hptop⟩
    have hu : unionCard G S = Fintype.card G := by
      have h1 : unionSet G S = Finset.univ := by
        ext x
        simp only [unionSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨p, hpS, p.1⁻¹ * x, ?_, mul_inv_cancel_left p.1 x⟩
        rw [hptop]; trivial
      simp [unionCard, h1]
    rw [hu]
    have hle : sunLHS G S ≤ Fintype.card G := by
      calc sunLHS G S ≤ ∑ d ∈ (Fintype.card G).divisors, Nat.totient d :=
            Finset.sum_le_sum_of_subset (sunDivisors_subset_card_divisors G S)
        _ = Fintype.card G := Nat.sum_totient _
    calc (sunLHS G S : ℚ) ≤ (Fintype.card G : ℚ) := Nat.cast_le.mpr hle
      _ = 1 * (Fintype.card G : ℚ) := (one_mul _).symm
      _ ≤ δ * (Fintype.card G : ℚ) := mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg _)
  · push_neg at htop
    let A := S.image (fun p => Nat.card p.2)
    let M := maxUnderDvd A
    by_cases hM2 : M.card ≤ 2
    · have hle := sunLHS_le_unionCard_of_card_max_le_two S hS hM2
      calc (sunLHS G S : ℚ) ≤ (unionCard G S : ℚ) := Nat.cast_le.mpr hle
        _ = 1 * (unionCard G S : ℚ) := (one_mul _).symm
        _ ≤ δ * (unionCard G S : ℚ) := mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg _)
    · have hM3 : 3 ≤ M.card := by omega
      have hMsub : M ⊆ ords := by
        intro a ha
        have haA : a ∈ A := (Finset.mem_filter.mp ha).1
        rcases Finset.mem_image.mp haA with ⟨p, hpS, rfl⟩
        exact hords p.2 (htop p hpS)
      have hanti : ∀ a ∈ M, ∀ b ∈ M, a ∣ b → b = a := by
        intro a ha b hb hab
        exact (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).1 hab
      have hpos : ∀ a ∈ A, 0 < a := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨p, _, rfl⟩
        exact Nat.card_pos
      have hLHS : sunLHS G S = sunOrderSum M := by
        rw [sunOrderSum_maxUnderDvd hpos]
        unfold sunLHS sunDivisors sunOrderSum A
        congr 1
        ext d
        simp only [Finset.mem_biUnion, Finset.mem_image]
        exact ⟨fun ⟨p, hp, hd⟩ => ⟨Nat.card p.2, ⟨p, hp, rfl⟩, hd⟩,
          fun ⟨_, ⟨p, hp, rfl⟩, hd⟩ => ⟨p, hp, hd⟩⟩
      rw [hLHS]
      have hbound := hantichain M (Finset.mem_powerset.mpr hMsub) hM3 hanti
      have hlb : antichainLB3 M ≤ unionCard G S :=
        antichainLB3_le_unionCard (Finset.filter_subset _ _)
      exact le_trans hbound (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlb) (le_trans zero_le_one hδ1))

/-- **Elementary 1-Coset Bound:** If `ords` contains all proper subgroup orders of `G` and
`∀ X ∈ ords, sunOrderSum (ords.filter (· ≤ X)) ≤ δ * X`, then `sunDefect G ≤ δ`. -/
theorem sunDefect_le_oneCoset (ords : Finset ℕ)
    (hords : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ∈ ords)
    {δ : ℚ} (hδ1 : 1 ≤ δ)
    (h1 : ∀ X ∈ ords, (sunOrderSum (ords.filter (· ≤ X)) : ℚ) ≤ δ * (X : ℚ)) :
    sunDefect G ≤ δ := by
  classical
  rw [sunDefect_le_iff]
  intro S hS
  by_cases htop : ∃ p ∈ S, p.2 = ⊤
  · rcases htop with ⟨p, hpS, hptop⟩
    have hu : unionCard G S = Fintype.card G := by
      have h1' : unionSet G S = Finset.univ := by
        ext x
        simp only [unionSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨p, hpS, p.1⁻¹ * x, by rw [hptop]; trivial, mul_inv_cancel_left p.1 x⟩
      simp [unionCard, h1']
    rw [hu]
    have hle : sunLHS G S ≤ Fintype.card G := by
      calc sunLHS G S ≤ ∑ d ∈ (Fintype.card G).divisors, Nat.totient d :=
            Finset.sum_le_sum_of_subset (sunDivisors_subset_card_divisors G S)
        _ = Fintype.card G := Nat.sum_totient _
    calc (sunLHS G S : ℚ) ≤ (Fintype.card G : ℚ) := Nat.cast_le.mpr hle
      _ = 1 * (Fintype.card G : ℚ) := (one_mul _).symm
      _ ≤ δ * (Fintype.card G : ℚ) := mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg _)
  · push_neg at htop
    obtain ⟨p₀, hp₀, hmax⟩ := S.exists_max_image (fun p => Nat.card p.2) hS
    set X := Nat.card p₀.2
    have hX : X ∈ ords := hords p₀.2 (htop p₀ hp₀)
    have hsub : sunDivisors G S ⊆ (ords.filter (· ≤ X)).biUnion Nat.divisors := by
      intro d hd
      rw [mem_sunDivisors] at hd
      rcases hd with ⟨p, hpS, hdp⟩
      rw [Finset.mem_biUnion]
      refine ⟨Nat.card p.2, Finset.mem_filter.mpr ⟨hords p.2 (htop p hpS), hmax p hpS⟩,
        Nat.mem_divisors.mpr ⟨hdp, Nat.ne_of_gt Nat.card_pos⟩⟩
    have hLHS : sunLHS G S ≤ sunOrderSum (ords.filter (· ≤ X)) :=
      Finset.sum_le_sum_of_subset hsub
    have hU : X ≤ unionCard G S := one_coset_union_card_ge hp₀
    calc (sunLHS G S : ℚ) ≤ (sunOrderSum (ords.filter (· ≤ X)) : ℚ) := Nat.cast_le.mpr hLHS
      _ ≤ δ * (X : ℚ) := h1 X hX
      _ ≤ δ * (unionCard G S : ℚ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hU) (le_trans zero_le_one hδ1)

end ElementaryCosetBounds

/-! ### Exact Sun Defect of `A₅`: `δ(A₅) = 8 / 7` -/

section ExactDeltaA5

/-- Every proper subgroup of `A₅` has order in `{1, 2, 3, 4, 5, 6, 10, 12}` (5-line proof
from simplicity of `A₅`!). -/
lemma alternatingGroup_five_proper_orders (H : Subgroup (alternatingGroup (Fin 5))) (hH : H ≠ ⊤) :
    Nat.card H ∈ ({1, 2, 3, 4, 5, 6, 10, 12} : Finset ℕ) := by
  have hcardA5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
    have h := card_alternatingGroup_fin 5 (by norm_num)
    have h5f : (5 : ℕ).factorial = 120 := by decide
    rw [h5f] at h
    omega
  have hdvd : Nat.card H ∣ 60 := by
    rw [← hcardA5, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card H
  have hlt : Nat.card H < 60 := by
    rw [← hcardA5, ← Nat.card_eq_fintype_card]
    exact subgroup_card_lt_card_of_ne_top hH
  -- Action on `A₅ / H` gives a nontrivial homomorphism `A₅ →* Perm (A₅ / H)` whose kernel is `≤ H < ⊤`,
  -- hence trivial by simplicity of `A₅`, so `60 ∣ ([A₅ : H])!`.
  have hfact : 60 ∣ (H.index).factorial := by
    let φ := MulAction.toPermHom (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5) ⧸ H)
    have hker_ne : φ.ker ≠ ⊤ := by
      intro htop
      apply hH
      rw [eq_top_iff]
      intro g _
      have hg : g ∈ φ.ker := htop.symm ▸ Subgroup.mem_top g
      have hfix : φ g (QuotientGroup.mk 1 : alternatingGroup (Fin 5) ⧸ H) = QuotientGroup.mk 1 := by
        rw [MonoidHom.mem_ker] at hg
        simp [hg]
      have hmem : g • (QuotientGroup.mk 1 : alternatingGroup (Fin 5) ⧸ H) = QuotientGroup.mk 1 := hfix
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk 1 at hmem
      rw [mul_one] at hmem
      simpa using H.inv_mem (QuotientGroup.eq.mp hmem)
    haveI := alternatingGroup.isSimpleGroup (α := Fin 5) (by rw [Nat.card_fin])
    have hker_bot : φ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right hker_ne
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    have hdvd_perm : Nat.card (alternatingGroup (Fin 5)) ∣
        Nat.card (Equiv.Perm (alternatingGroup (Fin 5) ⧸ H)) := by
      have h1 : Nat.card φ.range = Nat.card (alternatingGroup (Fin 5)) :=
        Nat.card_congr (Equiv.ofInjective φ hinj).symm
      rw [← h1]
      exact Subgroup.card_subgroup_dvd_card φ.range
    rw [Nat.card_eq_fintype_card, hcardA5, Nat.card_perm, ← Subgroup.index_eq_card] at hdvd_perm
    exact hdvd_perm
  have hmul : H.index * Nat.card H = 60 := by
    rw [← hcardA5, ← Nat.card_eq_fintype_card]
    exact Subgroup.index_mul_card H
  have hpos : 0 < Nat.card H := Nat.card_pos
  -- Enumerate divisors of 60 strictly less than 60: only 15, 20, 30 fail `60 ∣ (60/d)!`.
  have hcases : Nat.card H ∈ (60 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
  have hdiv60 : (60 : ℕ).divisors = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} := by decide
  rw [hdiv60] at hcases
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcases ⊢
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · rw [h] at hmul; have hi : H.index = 4 := by omega
    rw [hi] at hfact; norm_num at hfact
  · rw [h] at hmul; have hi : H.index = 3 := by omega
    rw [hi] at hfact; norm_num at hfact
  · rw [h] at hmul; have hi : H.index = 2 := by omega
    rw [hi] at hfact; norm_num at hfact
  · omega

/-- Purely elementary upper bound `δ(A₅) ≤ 8 / 7` via the 2- and 3-coset antichain criterion!
There are only 5 antichains of size `≥ 3` inside `{1, 2, 3, 4, 5, 6, 10, 12}`:
`{2, 3, 5}`, `{3, 4, 5}`, `{3, 4, 10}`, `{4, 5, 6}`, `{4, 6, 10}`. -/
theorem sunDefect_alternatingGroup_five_le :
    sunDefect (alternatingGroup (Fin 5)) ≤ 8 / 7 := by
  have hc1 : 7 * sunOrderSum {2, 3, 5} ≤ 8 * antichainLB3 {2, 3, 5} := by decide
  have hc2 : 7 * sunOrderSum {3, 4, 5} ≤ 8 * antichainLB3 {3, 4, 5} := by decide
  have hc3 : 7 * sunOrderSum {3, 4, 10} ≤ 8 * antichainLB3 {3, 4, 10} := by decide
  have hc4 : 7 * sunOrderSum {4, 5, 6} ≤ 8 * antichainLB3 {4, 5, 6} := by decide
  have hc5 : 7 * sunOrderSum {4, 6, 10} ≤ 8 * antichainLB3 {4, 6, 10} := by decide
  refine sunDefect_le_of_antichains {1, 2, 3, 4, 5, 6, 10, 12}
    alternatingGroup_five_proper_orders (by norm_num) ?_
  intro A hAp h3 hanti
  have hA : A ⊆ {1, 2, 3, 4, 5, 6, 10, 12} := Finset.mem_powerset.mp hAp
  have h1not : 1 ∉ A := by
    intro h1
    have hsub : A ⊆ {1} := fun b hb => Finset.mem_singleton.mpr (hanti 1 h1 b hb (one_dvd b))
    have := Finset.card_le_card hsub
    simp at this; omega
  have h12not : 12 ∉ A := by
    intro h12
    have hsub : A ⊆ {5, 10, 12} := by
      intro b hb
      have hb' := hA hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb' ⊢
      rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hb h1not
      · exact absurd (hanti 2 hb 12 h12 (by norm_num)) (by norm_num)
      · exact absurd (hanti 3 hb 12 h12 (by norm_num)) (by norm_num)
      · exact absurd (hanti 4 hb 12 h12 (by norm_num)) (by norm_num)
      · exact Or.inl rfl
      · exact absurd (hanti 6 hb 12 h12 (by norm_num)) (by norm_num)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hnot510 : ¬ (5 ∈ A ∧ 10 ∈ A) := fun ⟨h5, h10⟩ => by
      have := hanti 5 h5 10 h10 (by norm_num); omega
    by_cases h5 : 5 ∈ A
    · have hsub2 : A ⊆ {5, 12} := fun b hb => by
        rcases Finset.mem_insert.mp (hsub hb) with rfl | hb'
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hb' with rfl | hb''
          · exact absurd ⟨h5, hb⟩ hnot510
          · exact Finset.mem_insert_of_mem hb''
      have := Finset.card_le_card hsub2
      have : ({5, 12} : Finset ℕ).card ≤ 2 := by decide
      omega
    · have hsub2 : A ⊆ {10, 12} := fun b hb => by
        rcases Finset.mem_insert.mp (hsub hb) with rfl | hb'
        · exact absurd hb h5
        · exact hb'
      have := Finset.card_le_card hsub2
      have : ({10, 12} : Finset ℕ).card ≤ 2 := by decide
      omega
  have hfive : A = {2, 3, 5} ∨ A = {3, 4, 5} ∨ A = {3, 4, 10} ∨ A = {4, 5, 6} ∨ A = {4, 6, 10} := by
    by_cases h2 : 2 ∈ A
    · left
      have hsub : A ⊆ {2, 3, 5} := by
        intro b hb
        have hb' := hA hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb' ⊢
        rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hb h1not
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd (hanti 2 h2 4 hb (by norm_num)) (by norm_num)
        · exact Or.inr (Or.inr rfl)
        · exact absurd (hanti 2 h2 6 hb (by norm_num)) (by norm_num)
        · exact absurd (hanti 2 h2 10 hb (by norm_num)) (by norm_num)
        · exact absurd hb h12not
      have h235 : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · right
      have hsub : A ⊆ {3, 4, 5, 6, 10} := by
        intro b hb
        have hb' := hA hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb' ⊢
        rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hb h1not
        · exact absurd hb h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact absurd hb h12not
      have hn36 : ¬ (3 ∈ A ∧ 6 ∈ A) := fun ⟨h3m, h6m⟩ => by
        have := hanti 3 h3m 6 h6m (by norm_num); omega
      have hn510 : ¬ (5 ∈ A ∧ 10 ∈ A) := fun ⟨h5m, h10m⟩ => by
        have := hanti 5 h5m 10 h10m (by norm_num); omega
      have hcard_eq : ∀ S : Finset ℕ, S.card = 3 → A ⊆ S → A = S :=
        fun S hSc hAS => Finset.eq_of_subset_of_card_le hAS (by omega)
      by_cases h3m : 3 ∈ A
      · have h6n : 6 ∉ A := fun h6 => hn36 ⟨h3m, h6⟩
        by_cases h5m : 5 ∈ A
        · have h10n : 10 ∉ A := fun h10 => hn510 ⟨h5m, h10⟩
          left; apply hcard_eq {3, 4, 5} (by decide)
          intro b hb
          have hb' := hsub hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb' ⊢
          rcases hb' with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd hb h6n
          · exact absurd hb h10n
        · right; left; apply hcard_eq {3, 4, 10} (by decide)
          intro b hb
          have hb' := hsub hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb' ⊢
          rcases hb' with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hb h5m
          · exact absurd hb h6n
          · exact Or.inr (Or.inr rfl)
      · by_cases h5m : 5 ∈ A
        · have h10n : 10 ∉ A := fun h10 => hn510 ⟨h5m, h10⟩
          right; right; left; apply hcard_eq {4, 5, 6} (by decide)
          intro b hb
          have hb' := hsub hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb' ⊢
          rcases hb' with rfl | rfl | rfl | rfl | rfl
          · exact absurd hb h3m
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd hb h10n
        · right; right; right; apply hcard_eq {4, 6, 10} (by decide)
          intro b hb
          have hb' := hsub hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb' ⊢
          rcases hb' with rfl | rfl | rfl | rfl | rfl
          · exact absurd hb h3m
          · exact Or.inl rfl
          · exact absurd hb h5m
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
  have hnat : 7 * sunOrderSum A ≤ 8 * antichainLB3 A := by
    rcases hfive with rfl | rfl | rfl | rfl | rfl
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
    · exact hc5
  have hq : (7 : ℚ) * (sunOrderSum A : ℚ) ≤ 8 * (antichainLB3 A : ℚ) := by exact_mod_cast hnat
  linarith

private abbrev a5SigmaP : Equiv.Perm (Fin 5) := c[0, 1, 2, 3, 4]
private abbrev a5TauP : Equiv.Perm (Fin 5) := c[0, 1, 2]
private abbrev a5RhoP : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 2 4

private lemma a5SigmaP_sign : Equiv.Perm.sign a5SigmaP = 1 := by decide
private lemma a5TauP_sign : Equiv.Perm.sign a5TauP = 1 := by decide
private lemma a5RhoP_sign : Equiv.Perm.sign a5RhoP = 1 := by decide

private lemma a5SigmaP_order : orderOf a5SigmaP = 5 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm0 hm5 => ?_⟩
  interval_cases m <;> decide

private lemma a5TauP_order : orderOf a5TauP = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm0 hm3 => ?_⟩
  interval_cases m <;> decide

private lemma a5RhoP_order : orderOf a5RhoP = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm0 hm2 => ?_⟩
  interval_cases m; decide

private lemma a5_stitch_perm : a5SigmaP ^ 2 * a5RhoP = a5TauP ^ 2 := by decide
private lemma a5RhoP_sq : a5RhoP ^ 2 = 1 := by decide

/-- Explicit 3-coset witness achieving `8 / 7` in `A₅`:
`H₅ = ⟨(0 1 2 3 4)⟩`, `H₃ = ⟨(0 1 2)⟩`, `a • H₂` where `a = (0 2 4 1 3)` and `H₂ = ⟨(1 3)(2 4)⟩`. -/
theorem sunDefect_alternatingGroup_five_ge :
    (8 / 7 : ℚ) ≤ sunDefect (alternatingGroup (Fin 5)) := by
  classical
  have hσ_mem : a5SigmaP ∈ alternatingGroup (Fin 5) := Equiv.Perm.mem_alternatingGroup.mpr a5SigmaP_sign
  have hτ_mem : a5TauP ∈ alternatingGroup (Fin 5) := Equiv.Perm.mem_alternatingGroup.mpr a5TauP_sign
  have hρ_mem : a5RhoP ∈ alternatingGroup (Fin 5) := Equiv.Perm.mem_alternatingGroup.mpr a5RhoP_sign
  let σ : alternatingGroup (Fin 5) := ⟨a5SigmaP, hσ_mem⟩
  let τ : alternatingGroup (Fin 5) := ⟨a5TauP, hτ_mem⟩
  let ρ : alternatingGroup (Fin 5) := ⟨a5RhoP, hρ_mem⟩
  let H₅ : Subgroup (alternatingGroup (Fin 5)) := Subgroup.zpowers σ
  let H₃ : Subgroup (alternatingGroup (Fin 5)) := Subgroup.zpowers τ
  let H₂ : Subgroup (alternatingGroup (Fin 5)) := Subgroup.zpowers ρ
  let S : Finset (alternatingGroup (Fin 5) × Subgroup (alternatingGroup (Fin 5))) :=
    {(1, H₅), (1, H₃), (σ ^ 2, H₂)}
  have hord5 : orderOf σ = 5 := by rw [Subgroup.orderOf_mk, a5SigmaP_order]
  have hord3 : orderOf τ = 3 := by rw [Subgroup.orderOf_mk, a5TauP_order]
  have hord2 : orderOf ρ = 2 := by rw [Subgroup.orderOf_mk, a5RhoP_order]
  have hc5 : Nat.card H₅ = 5 := by rw [Nat.card_zpowers, hord5]
  have hc3 : Nat.card H₃ = 3 := by rw [Nat.card_zpowers, hord3]
  have hc2 : Nat.card H₂ = 2 := by rw [Nat.card_zpowers, hord2]
  -- Key stitching identity: `σ ^ 2 * ρ = τ ^ 2`!
  have hstitch : σ ^ 2 * ρ = τ ^ 2 := Subtype.ext a5_stitch_perm
  -- Therefore `σ ^ 2 • H₂ ⊆ H₅ ∪ H₃`!
  have hU_le : unionCard (alternatingGroup (Fin 5)) S ≤ 7 := by
    let C₅ := Finset.univ.filter (fun x : alternatingGroup (Fin 5) => x ∈ (1 : alternatingGroup (Fin 5)) • (H₅ : Set _))
    let C₃ := Finset.univ.filter (fun x : alternatingGroup (Fin 5) => x ∈ (1 : alternatingGroup (Fin 5)) • (H₃ : Set _))
    have hsub : unionSet (alternatingGroup (Fin 5)) S ⊆ C₅ ∪ C₃ := by
      intro x hx
      simp only [unionSet, S, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨p, rfl | rfl | rfl, hxp⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp⟩)
      · rcases hxp with ⟨h, hh, hmul⟩
        simp only [smul_eq_mul] at hmul
        rcases Subgroup.mem_zpowers_iff.mp hh with ⟨k, rfl⟩
        have hρ2 : ρ ^ 2 = 1 := Subtype.ext a5RhoP_sq
        have hk : ρ ^ k = 1 ∨ ρ ^ k = ρ := by
          have := Int.emod_two_eq_zero_or_one k
          rcases this with h0 | h1
          · left
            have : k = 2 * (k / 2) := by omega
            rw [this, zpow_mul, show ρ ^ (2 : ℤ) = 1 from by exact_mod_cast hρ2, one_zpow]
          · right
            have : k = 2 * (k / 2) + 1 := by omega
            rw [this, zpow_add, zpow_mul, show ρ ^ (2 : ℤ) = 1 from by exact_mod_cast hρ2,
              one_zpow, one_mul, zpow_one]
        rcases hk with h1 | hρ
        · rw [h1, mul_one] at hmul
          rw [← hmul]
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          exact ⟨σ ^ 2, Subgroup.pow_mem H₅ (Subgroup.mem_zpowers σ) 2, one_mul _⟩
        · rw [hρ, hstitch] at hmul
          rw [← hmul]
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          exact ⟨τ ^ 2, Subgroup.pow_mem H₃ (Subgroup.mem_zpowers τ) 2, one_mul _⟩
    have h1_in : (1 : alternatingGroup (Fin 5)) ∈ C₅ ∩ C₃ := by
      simp only [Finset.mem_inter, C₅, C₃, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨1, H₅.one_mem, mul_one 1⟩, ⟨1, H₃.one_mem, mul_one 1⟩⟩
    have hiu := Finset.card_union_add_card_inter C₅ C₃
    have hcard5 : C₅.card = 5 := by rw [card_coset_eq, hc5]
    have hcard3 : C₃.card = 3 := by rw [card_coset_eq, hc3]
    have hinter1 : 1 ≤ (C₅ ∩ C₃).card := Finset.card_pos.mpr ⟨1, h1_in⟩
    have hle := Finset.card_le_card hsub
    change (unionSet _ S).card ≤ 7
    omega
  have hLHS : sunLHS (alternatingGroup (Fin 5)) S = 8 := by
    have hdivs : sunDivisors (alternatingGroup (Fin 5)) S = {1, 2, 3, 5} := by
      unfold sunDivisors
      simp only [S, Finset.biUnion_insert, Finset.singleton_biUnion, hc5, hc3, hc2]
      decide
    rw [sunLHS, hdivs]
    decide
  have hratio := sunDefect_ge_ratio (alternatingGroup (Fin 5)) (S := S) (Finset.insert_nonempty _ _)
  rw [hLHS] at hratio
  have hpos : (0 : ℚ) < (unionCard (alternatingGroup (Fin 5)) S : ℚ) :=
    Nat.cast_pos.mpr (unionCard_pos_of_nonempty _ (Finset.insert_nonempty _ _))
  have hle7 : (unionCard (alternatingGroup (Fin 5)) S : ℚ) ≤ 7 := Nat.cast_le.mpr hU_le
  have h87 : (8 / 7 : ℚ) ≤ 8 / (unionCard (alternatingGroup (Fin 5)) S : ℚ) := by
    rw [div_le_div_iff₀ (by norm_num) hpos]
    linarith
  exact le_trans h87 hratio

/-- **First Exact Non-Solvable Sun Defect:** `δ(A₅) = 8 / 7`. -/
theorem sunDefect_alternatingGroup_five :
    sunDefect (alternatingGroup (Fin 5)) = 8 / 7 :=
  le_antisymm sunDefect_alternatingGroup_five_le sunDefect_alternatingGroup_five_ge

end ExactDeltaA5

/-! ### Unboundedness of the Sun Defect: `sup_G δ(G) = ∞` -/

section Unboundedness

/-- Coprime-order product lemma: given coset families `S₁` in `G₁` and `S₂` in `G₂` whose
subgroup orders are pairwise coprime across factors, their Cartesian product preserves
coprimality of all appearing subgroup orders and multiplies the Sun ratio exactly! -/
lemma sunRatio_prod_of_coprime_orders
    {G₁ G₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    (S₁ : Finset (G₁ × Subgroup G₁)) (S₂ : Finset (G₂ × Subgroup G₂))
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hcop : ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂, Nat.Coprime (Nat.card p₁.2) (Nat.card p₂.2)) :
    ∃ S : Finset ((G₁ × G₂) × Subgroup (G₁ × G₂)),
      S.Nonempty ∧
      (∀ q ∈ S, ∃ p₁ ∈ S₁, ∃ p₂ ∈ S₂, Nat.card q.2 = Nat.card p₁.2 * Nat.card p₂.2) ∧
      sunLHS (G₁ × G₂) S = sunLHS G₁ S₁ * sunLHS G₂ S₂ ∧
      unionCard (G₁ × G₂) S = unionCard G₁ S₁ * unionCard G₂ S₂ := by
  classical
  let S : Finset ((G₁ × G₂) × Subgroup (G₁ × G₂)) :=
    (S₁ ×ˢ S₂).image (fun pq => ((pq.1.1, pq.2.1), pq.1.2.prod pq.2.2))
  have hSne : S.Nonempty := (hS₁.product hS₂).image _
  have hcard_prod : ∀ (H₁ : Subgroup G₁) (H₂ : Subgroup G₂),
      Nat.card (H₁.prod H₂) = Nat.card H₁ * Nat.card H₂ := by
    intro H₁ H₂
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun ⟨⟨x, y⟩, hx, hy⟩ => (⟨x, hx⟩, ⟨y, hy⟩)
        invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨(x, y), hx, hy⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hord : ∀ q ∈ S, ∃ p₁ ∈ S₁, ∃ p₂ ∈ S₂, Nat.card q.2 = Nat.card p₁.2 * Nat.card p₂.2 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨p₁, p₂⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨hp₁, hp₂⟩
    exact ⟨p₁, hp₁, p₂, hp₂, hcard_prod p₁.2 p₂.2⟩
  have hU : unionCard (G₁ × G₂) S = unionCard G₁ S₁ * unionCard G₂ S₂ := by
    unfold unionCard
    rw [← Finset.card_product]
    congr 1
    ext ⟨x₁, x₂⟩
    simp only [unionSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      S, Finset.mem_image]
    constructor
    · rintro ⟨q, ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, rfl⟩, ⟨⟨h₁, h₂⟩, ⟨hh₁, hh₂⟩, heq⟩⟩
      simp only [smul_eq_mul] at heq
      rcases Prod.mk.inj heq with ⟨hx₁, hx₂⟩
      exact ⟨⟨p₁, hp₁, h₁, hh₁, hx₁⟩, ⟨p₂, hp₂, h₂, hh₂, hx₂⟩⟩
    · rintro ⟨⟨p₁, hp₁, h₁, hh₁, hx₁⟩, ⟨p₂, hp₂, h₂, hh₂, hx₂⟩⟩
      simp only [smul_eq_mul] at hx₁ hx₂
      exact ⟨((p₁.1, p₂.1), p₁.2.prod p₂.2), ⟨(p₁, p₂), ⟨hp₁, hp₂⟩, rfl⟩,
        (h₁, h₂), ⟨hh₁, hh₂⟩, Prod.ext hx₁ hx₂⟩
  have hLHS : sunLHS (G₁ × G₂) S = sunLHS G₁ S₁ * sunLHS G₂ S₂ := by
    unfold sunLHS
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hcop_div : ∀ d₁ ∈ sunDivisors G₁ S₁, ∀ d₂ ∈ sunDivisors G₂ S₂, Nat.Coprime d₁ d₂ := by
      intro d₁ hd₁ d₂ hd₂
      rw [mem_sunDivisors] at hd₁ hd₂
      rcases hd₁ with ⟨p₁, hp₁, h1⟩
      rcases hd₂ with ⟨p₂, hp₂, h2⟩
      exact ((hcop p₁ hp₁ p₂ hp₂).coprime_dvd_left h1).coprime_dvd_right h2
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro ⟨d₁, d₂⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨hd₁, hd₂⟩
      rw [mem_sunDivisors] at hd₁ hd₂ ⊢
      rcases hd₁ with ⟨p₁, hp₁, h1⟩
      rcases hd₂ with ⟨p₂, hp₂, h2⟩
      refine ⟨((p₁.1, p₂.1), p₁.2.prod p₂.2),
        Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, rfl⟩, ?_⟩
      rw [hcard_prod]
      exact Nat.mul_dvd_mul h1 h2
    · intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
      rcases Finset.mem_product.mp ha with ⟨ha₁, ha₂⟩
      rcases Finset.mem_product.mp hb with ⟨hb₁, hb₂⟩
      have hc1 : Nat.Coprime a₁ b₂ := hcop_div a₁ ha₁ b₂ hb₂
      have hc2 : Nat.Coprime b₁ a₂ := hcop_div b₁ hb₁ a₂ ha₂
      have hd1 : a₁ ∣ b₁ := hc1.dvd_of_dvd_mul_right ⟨a₂, heq.symm⟩
      have hd2 : b₁ ∣ a₁ := hc2.dvd_of_dvd_mul_right ⟨b₂, heq⟩
      have hab1 : a₁ = b₁ := Nat.dvd_antisymm hd1 hd2
      have ha1pos : 0 < a₁ := by
        rw [mem_sunDivisors] at ha₁
        rcases ha₁ with ⟨p₁, _, h1⟩
        exact Nat.pos_of_dvd_of_pos h1 Nat.card_pos
      have hab2 : a₂ = b₂ := Nat.eq_of_mul_eq_mul_left ha1pos (by simpa [hab1] using heq)
      exact Prod.ext hab1 hab2
    · intro d hd
      rw [mem_sunDivisors] at hd
      rcases hd with ⟨q, hqS, hdq⟩
      rcases hord q hqS with ⟨p₁, hp₁, p₂, hp₂, hqcard⟩
      rw [hqcard] at hdq
      rcases Nat.dvd_mul.mp hdq with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
      exact ⟨(d₁, d₂), Finset.mem_product.mpr
        ⟨(mem_sunDivisors G₁).mpr ⟨p₁, hp₁, hd₁⟩, (mem_sunDivisors G₂).mpr ⟨p₂, hp₂, hd₂⟩⟩, rfl⟩
    · intro ⟨d₁, d₂⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨hd₁, hd₂⟩
      exact (Nat.totient_mul (hcop_div d₁ hd₁ d₂ hd₂)).symm
  exact ⟨S, hSne, hord, hLHS, hU⟩

/-- Odd-order permutations are automatically even (belong to `alternatingGroup`). -/
lemma mem_alternatingGroup_of_odd_order {n : ℕ} {g : Equiv.Perm (Fin n)}
    (hodd : Odd (orderOf g)) : g ∈ alternatingGroup (Fin n) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  have h1 : (Equiv.Perm.sign g) ^ (orderOf g) = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
  · exact h
  · exfalso
    rw [h, hodd.neg_one_pow] at h1
    exact absurd h1 (by decide)

/-- Explicit cyclic shift on a subset given by an injection `f : Fin k ↪ Fin n`:
sends `f i ↦ f (i + 1)` and fixes everything outside the range of `f`. -/
noncomputable def embedCycle {n k : ℕ} (hk : 0 < k) (f : Fin k ↪ Fin n) : Equiv.Perm (Fin n) :=
  letI := Classical.decEq (Fin n)
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  { toFun := fun x =>
      if h : ∃ i : Fin k, f i = x then f (Classical.choose h + 1) else x
    invFun := fun x =>
      if h : ∃ i : Fin k, f i = x then f (Classical.choose h - 1) else x
    left_inv := fun x => by
      by_cases h : ∃ i : Fin k, f i = x
      · rcases h with ⟨i, rfl⟩
        have hch : Classical.choose (⟨i, rfl⟩ : ∃ j, f j = f i) = i :=
          f.injective (Classical.choose_spec (⟨i, rfl⟩ : ∃ j, f j = f i))
        simp only [show ∃ j, f j = f i from ⟨i, rfl⟩, ↓reduceDIte, hch]
        have hch2 : Classical.choose (⟨i + 1, rfl⟩ : ∃ j, f j = f (i + 1)) = i + 1 :=
          f.injective (Classical.choose_spec (⟨i + 1, rfl⟩ : ∃ j, f j = f (i + 1)))
        simp only [show ∃ j, f j = f (i + 1) from ⟨i + 1, rfl⟩, ↓reduceDIte, hch2, add_sub_cancel_right]
      · simp [h]
    right_inv := fun x => by
      by_cases h : ∃ i : Fin k, f i = x
      · rcases h with ⟨i, rfl⟩
        have hch : Classical.choose (⟨i, rfl⟩ : ∃ j, f j = f i) = i :=
          f.injective (Classical.choose_spec (⟨i, rfl⟩ : ∃ j, f j = f i))
        simp only [show ∃ j, f j = f i from ⟨i, rfl⟩, ↓reduceDIte, hch]
        have hch2 : Classical.choose (⟨i - 1, rfl⟩ : ∃ j, f j = f (i - 1)) = i - 1 :=
          f.injective (Classical.choose_spec (⟨i - 1, rfl⟩ : ∃ j, f j = f (i - 1)))
        simp only [show ∃ j, f j = f (i - 1) from ⟨i - 1, rfl⟩, ↓reduceDIte, hch2, sub_add_cancel]
      · simp [h] }

lemma embedCycle_apply_mem {n k : ℕ} (hk : 0 < k) (f : Fin k ↪ Fin n) (i : Fin k) :
    letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
    embedCycle hk f (f i) = f (i + 1) := by
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  simp only [embedCycle, Equiv.coe_fn_mk]
  have h : ∃ j : Fin k, f j = f i := ⟨i, rfl⟩
  rw [dif_pos h]
  congr 1
  exact congrArg (· + 1) (f.injective (Classical.choose_spec h))

lemma embedCycle_apply_not_mem {n k : ℕ} (hk : 0 < k) (f : Fin k ↪ Fin n) {x : Fin n}
    (hx : ∀ i : Fin k, f i ≠ x) : embedCycle hk f x = x := by
  simp only [embedCycle, Equiv.coe_fn_mk]
  rw [dif_neg (by rintro ⟨i, hi⟩; exact hx i hi)]

lemma orderOf_embedCycle {n k : ℕ} (hk : 0 < k) (f : Fin k ↪ Fin n) :
    orderOf (embedCycle hk f) = k := by
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hpow : ∀ (m : ℕ) (i : Fin k),
      (embedCycle hk f ^ m) (f i) = f ⟨(i.1 + m) % k, Nat.mod_lt _ hk⟩ := by
    intro m
    induction m with
    | zero =>
      intro i
      simp only [pow_zero, Equiv.Perm.one_apply, add_zero]
      exact congrArg f (Fin.ext (Nat.mod_eq_of_lt i.2).symm)
    | succ m ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, ih i, embedCycle_apply_mem]
      apply congrArg f
      apply Fin.ext
      rw [Fin.val_add, show ((1 : Fin k) : ℕ) = 1 % k from rfl]
      dsimp only
      rw [← Nat.add_mod, add_assoc]
  have hpow_not : ∀ (m : ℕ) (x : Fin n), (∀ i, f i ≠ x) → (embedCycle hk f ^ m) x = x := by
    intro m x hx
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, embedCycle_apply_not_mem hk f hx]
  rw [orderOf_eq_iff hk]
  refine ⟨?_, ?_⟩
  · ext x
    by_cases h : ∃ i, f i = x
    · rcases h with ⟨i, rfl⟩
      rw [hpow k i, Equiv.Perm.one_apply]
      apply congrArg (fun t : Fin n => t.1)
      apply congrArg f
      apply Fin.ext
      simp only [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · push Not at h
      rw [hpow_not k x h]
      rfl
  · intro m hm0 hmk heq
    have h0 := congrArg (fun g : Equiv.Perm (Fin n) => g (f ⟨0, hk⟩)) heq
    rw [hpow m ⟨0, hk⟩, Equiv.Perm.one_apply] at h0
    have hfin := f.injective h0
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    rw [zero_add, Nat.mod_eq_of_lt hm0] at hval
    omega

/-- **Bertram Cycle-Stitching Lemma:** For any three odd primes `3 ≤ p < q < r < p + q`,
`A_r` contains a 3-coset family of subgroup orders `{p, q, r}` with
`sunLHS = p + q + r - 2` and `unionCard ≤ p + q + r - 3`! -/
lemma alternatingGroup_prime_triple_family {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrpq : r < p + q) :
    ∃ S : Finset (alternatingGroup (Fin r) × Subgroup (alternatingGroup (Fin r))),
      S.Nonempty ∧
      (∀ x ∈ S, Nat.card x.2 = p ∨ Nat.card x.2 = q ∨ Nat.card x.2 = r) ∧
      sunLHS (alternatingGroup (Fin r)) S = p + q + r - 2 ∧
      unionCard (alternatingGroup (Fin r)) S ≤ p + q + r - 3 := by
  classical
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  have hpr : p < r := lt_trans hpq hqr
  have heven : Even (p + q - r - 1) := by
    rcases hp_odd with ⟨a, ha⟩
    rcases hq_odd with ⟨b, hb⟩
    rcases hr_odd with ⟨c, hc⟩
    refine ⟨a + b - c, ?_⟩
    omega
  set d := (p + q - r - 1) / 2
  have hd_eq : 2 * d + 1 = p + q - r := by
    rcases heven with ⟨k, hk⟩
    omega
  have h2d_lt_p : 2 * d + 1 < p := by omega
  have hr_pos : 0 < r := by omega
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  -- 1. `α` = `p`-cycle `(0, 1, ..., p - 1)` on `Fin r`
  let fα : Fin p ↪ Fin r :=
    ⟨fun i => ⟨i.1, lt_trans i.2 hpr⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let αp : Equiv.Perm (Fin r) := embedCycle hp_pos fα
  -- 2. `β` = `q`-cycle `(0, 1, ..., 2d, p, p+1, ..., r-1)` on `Fin r`
  let fβ_fun : Fin q → Fin r := fun i =>
    if h : i.1 < 2 * d + 1 then ⟨i.1, by omega⟩
    else ⟨p + (i.1 - (2 * d + 1)), by omega⟩
  have fβ_inj : Function.Injective fβ_fun := by
    intro i j heq
    have hv := congrArg Fin.val heq
    dsimp only [fβ_fun] at hv
    split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by omega))
  let fβ : Fin q ↪ Fin r := ⟨fβ_fun, fβ_inj⟩
  let βp : Equiv.Perm (Fin r) := embedCycle hq_pos fβ
  -- 3. `γ = α * β` is a SINGLE `r`-cycle given explicitly by `fγ : Fin r ↪ Fin r`:
  --    - `i ≤ d`: `2 * i` (evens `0, 2, ..., 2d`)
  --    - `d + 1 ≤ i < d + 1 + (r - p)`: `p + (i - (d + 1))` (tail `p, ..., r - 1`)
  --    - `d + 1 + (r - p) ≤ i < 2d + 1 + (r - p)`: `2 * (i - (d + 1 + (r - p))) + 1` (odds `1, 3, ..., 2d - 1`)
  --    - `2d + 1 + (r - p) ≤ i < r`: `2d + 1 + (i - (2d + 1 + (r - p)))` (middle `2d + 1, ..., p - 1`)
  let m1 := d + 1
  let m2 := d + 1 + (r - p)
  let m3 := 2 * d + 1 + (r - p)
  let fγ_fun : Fin r → Fin r := fun i =>
    if h1 : i.1 < m1 then ⟨2 * i.1, by omega⟩
    else if h2 : i.1 < m2 then ⟨p + (i.1 - m1), by omega⟩
    else if h3 : i.1 < m3 then ⟨2 * (i.1 - m2) + 1, by omega⟩
    else ⟨2 * d + 1 + (i.1 - m3), by omega⟩
  have fγ_inj : Function.Injective fγ_fun := by
    intro i j heq
    have hv := congrArg Fin.val heq
    have hi := i.2
    have hj := j.2
    dsimp only [fγ_fun] at hv
    split_ifs at hv <;> (dsimp only [m1, m2, m3] at *; exact Fin.ext (by omega))
  let fγ : Fin r ↪ Fin r := ⟨fγ_fun, fγ_inj⟩
  let γp : Equiv.Perm (Fin r) := embedCycle hr_pos fγ
  -- Verify `αp * βp = γp` pointwise on `Fin r`!
  have hα_eval : ∀ x : Fin r, αp x =
      if h : x.1 < p then ⟨(x.1 + 1) % p, lt_trans (Nat.mod_lt _ hp_pos) hpr⟩ else x := by
    intro x
    by_cases h : x.1 < p
    · rw [dif_pos h]
      let i : Fin p := ⟨x.1, h⟩
      have hx : fα i = x := Fin.ext rfl
      conv_lhs => rw [← hx]
      rw [embedCycle_apply_mem]
      apply Fin.ext
      haveI : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
      have h1p : ((1 : Fin p) : ℕ) = 1 := by
        change 1 % p = 1; exact Nat.mod_eq_of_lt (by omega)
      change (i + 1).1 = (x.1 + 1) % p
      rw [Fin.val_add, h1p]
    · rw [dif_neg h]
      apply embedCycle_apply_not_mem
      intro i hi
      exact h (congrArg Fin.val hi ▸ i.2)
  have hβ_eval : ∀ x : Fin r, βp x =
      if h1 : x.1 < 2 * d then ⟨x.1 + 1, by omega⟩
      else if h2 : x.1 = 2 * d then ⟨p, hpr⟩
      else if h3 : p ≤ x.1 ∧ x.1 + 1 < r then ⟨x.1 + 1, by omega⟩
      else if h4 : x.1 + 1 = r then ⟨0, hr_pos⟩
      else x := by
    intro x
    haveI : NeZero q := ⟨Nat.ne_of_gt hq_pos⟩
    have h1q : ((1 : Fin q) : ℕ) = 1 := by
      change 1 % q = 1; exact Nat.mod_eq_of_lt (by omega)
    by_cases h1 : x.1 < 2 * d
    · rw [dif_pos h1]
      let i : Fin q := ⟨x.1, by omega⟩
      have hi_val : i.1 = x.1 := rfl
      have hx : fβ i = x := Fin.ext (by
        change (fβ_fun i).1 = x.1
        dsimp only [fβ_fun]
        rw [dif_pos (by omega)])
      conv_lhs => rw [← hx]
      rw [embedCycle_apply_mem]
      apply Fin.ext
      have hsucc : (i + 1).1 = x.1 + 1 := by
        rw [Fin.val_add, h1q, hi_val]; exact Nat.mod_eq_of_lt (by omega)
      change (fβ_fun (i + 1)).1 = x.1 + 1
      dsimp only [fβ_fun]
      rw [dif_pos (by omega)]
      exact hsucc
    · rw [dif_neg h1]
      by_cases h2 : x.1 = 2 * d
      · rw [dif_pos h2]
        let i : Fin q := ⟨2 * d, by omega⟩
        have hi_val : i.1 = 2 * d := rfl
        have hx : fβ i = x := Fin.ext (by
          change (fβ_fun i).1 = x.1
          dsimp only [fβ_fun]
          rw [dif_pos (by omega)]; change i.1 = x.1; omega)
        conv_lhs => rw [← hx]
        rw [embedCycle_apply_mem]
        apply Fin.ext
        have hsucc : (i + 1).1 = 2 * d + 1 := by
          rw [Fin.val_add, h1q, hi_val]; exact Nat.mod_eq_of_lt (by omega)
        change (fβ_fun (i + 1)).1 = p
        dsimp only [fβ_fun]
        rw [dif_neg (by omega)]
        change p + ((i + 1).1 - (2 * d + 1)) = p
        omega
      · rw [dif_neg h2]
        by_cases h3 : p ≤ x.1 ∧ x.1 + 1 < r
        · rw [dif_pos h3]
          let i : Fin q := ⟨2 * d + 1 + (x.1 - p), by omega⟩
          have hi_val : i.1 = 2 * d + 1 + (x.1 - p) := rfl
          have hx : fβ i = x := Fin.ext (by
            change (fβ_fun i).1 = x.1
            dsimp only [fβ_fun]
            rw [dif_neg (by omega)]
            change p + (i.1 - (2 * d + 1)) = x.1; omega)
          conv_lhs => rw [← hx]
          rw [embedCycle_apply_mem]
          apply Fin.ext
          have hsucc : (i + 1).1 = 2 * d + 1 + (x.1 - p) + 1 := by
            rw [Fin.val_add, h1q, hi_val]; exact Nat.mod_eq_of_lt (by omega)
          change (fβ_fun (i + 1)).1 = x.1 + 1
          dsimp only [fβ_fun]
          rw [dif_neg (by omega)]
          change p + ((i + 1).1 - (2 * d + 1)) = x.1 + 1
          omega
        · rw [dif_neg h3]
          by_cases h4 : x.1 + 1 = r
          · rw [dif_pos h4]
            let i : Fin q := ⟨q - 1, by omega⟩
            have hi_val : i.1 = q - 1 := rfl
            have hx : fβ i = x := Fin.ext (by
              change (fβ_fun i).1 = x.1
              dsimp only [fβ_fun]
              rw [dif_neg (by omega)]
              change p + (i.1 - (2 * d + 1)) = x.1; omega)
            conv_lhs => rw [← hx]
            rw [embedCycle_apply_mem]
            apply Fin.ext
            have hsucc : (i + 1).1 = 0 := by
              rw [Fin.val_add, h1q, hi_val, show q - 1 + 1 = q by omega, Nat.mod_self]
            change (fβ_fun (i + 1)).1 = 0
            dsimp only [fβ_fun]
            rw [dif_pos (by omega)]
            exact hsucc
          · rw [dif_neg h4]
            apply embedCycle_apply_not_mem
            intro i hi
            have hv := congrArg Fin.val hi
            dsimp only [fβ, Function.Embedding.coeFn_mk, fβ_fun] at hv
            split_ifs at hv <;> (dsimp only at hv; omega)
  have hα_val : ∀ x : Fin r, (αp x).1 = if x.1 < p then (x.1 + 1) % p else x.1 := by
    intro x; rw [hα_eval]; split_ifs <;> rfl
  have hβ_val : ∀ x : Fin r, (βp x).1 =
      if x.1 < 2 * d then x.1 + 1
      else if x.1 = 2 * d then p
      else if p ≤ x.1 ∧ x.1 + 1 < r then x.1 + 1
      else if x.1 + 1 = r then 0
      else x.1 := by
    intro x; rw [hβ_eval]; split_ifs <;> rfl
  have hfγ_val : ∀ i : Fin r, (fγ i).1 =
      if i.1 < m1 then 2 * i.1
      else if i.1 < m2 then p + (i.1 - m1)
      else if i.1 < m3 then 2 * (i.1 - m2) + 1
      else 2 * d + 1 + (i.1 - m3) := by
    intro i; change (fγ_fun i).1 = _; dsimp only [fγ_fun]; split_ifs <;> rfl
  have hprod : αp * βp = γp := by
    haveI : NeZero r := ⟨Nat.ne_of_gt hr_pos⟩
    have hfγ_surj : Function.Surjective fγ := Finite.injective_iff_surjective.mp fγ.injective
    ext x
    obtain ⟨i, rfl⟩ := hfγ_surj x
    rw [embedCycle_apply_mem, Equiv.Perm.mul_apply, hα_val, hβ_val, hfγ_val, hfγ_val]
    have hi_succ : (i + 1).1 = if i.1 + 1 < r then i.1 + 1 else 0 := by
      have h1r : ((1 : Fin r) : ℕ) = 1 := by
        change 1 % r = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, h1r]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have heq : i.1 + 1 = r := by omega
        rw [heq, Nat.mod_self]
    rw [hi_succ]
    have hi := i.2
    -- Case split on the 4 segments of `i.1`
    by_cases c1 : i.1 < d
    · rw [if_pos (by omega : i.1 < m1), if_pos (by omega : 2 * i.1 < 2 * d),
        if_pos (by omega : 2 * i.1 + 1 < p), if_pos (by omega : i.1 + 1 < r),
        if_pos (by omega : i.1 + 1 < m1), Nat.mod_eq_of_lt (by omega)]
      omega
    · by_cases c2 : i.1 = d
      · rw [if_pos (by omega : i.1 < m1), if_neg (by omega : ¬ 2 * i.1 < 2 * d),
          if_pos (by omega : 2 * i.1 = 2 * d), if_neg (by omega : ¬ p < p),
          if_pos (by omega : i.1 + 1 < r), if_neg (by omega : ¬ i.1 + 1 < m1),
          if_pos (by omega : i.1 + 1 < m2)]
        omega
      · by_cases c3 : i.1 + 1 < m2
        · rw [if_neg (by omega : ¬ i.1 < m1), if_pos (by omega : i.1 < m2),
            if_neg (by omega : ¬ p + (i.1 - m1) < 2 * d),
            if_neg (by omega : ¬ p + (i.1 - m1) = 2 * d),
            if_pos (by omega : p ≤ p + (i.1 - m1) ∧ p + (i.1 - m1) + 1 < r),
            if_neg (by omega : ¬ p + (i.1 - m1) + 1 < p),
            if_pos (by omega : i.1 + 1 < r), if_neg (by omega : ¬ i.1 + 1 < m1),
            if_pos (by omega : i.1 + 1 < m2)]
          omega
        · by_cases c4 : i.1 + 1 = m2
          · rw [if_neg (by omega : ¬ i.1 < m1), if_pos (by omega : i.1 < m2),
              if_neg (by omega : ¬ p + (i.1 - m1) < 2 * d),
              if_neg (by omega : ¬ p + (i.1 - m1) = 2 * d),
              if_neg (by omega : ¬ (p ≤ p + (i.1 - m1) ∧ p + (i.1 - m1) + 1 < r)),
              if_pos (by omega : p + (i.1 - m1) + 1 = r),
              if_pos (by omega : (0 : ℕ) < p), Nat.mod_eq_of_lt (by omega),
              if_pos (by omega : i.1 + 1 < r), if_neg (by omega : ¬ i.1 + 1 < m1),
              if_neg (by omega : ¬ i.1 + 1 < m2)]
            by_cases hd0 : d = 0
            · rw [if_neg (by omega : ¬ i.1 + 1 < m3)]; omega
            · rw [if_pos (by omega : i.1 + 1 < m3)]; omega
          · by_cases c5 : i.1 < m3
            · rw [if_neg (by omega : ¬ i.1 < m1), if_neg (by omega : ¬ i.1 < m2),
                if_pos c5, if_pos (by omega : 2 * (i.1 - m2) + 1 < 2 * d),
                if_pos (by omega : 2 * (i.1 - m2) + 1 + 1 < p),
                Nat.mod_eq_of_lt (by omega),
                if_pos (by omega : i.1 + 1 < r), if_neg (by omega : ¬ i.1 + 1 < m1),
                if_neg (by omega : ¬ i.1 + 1 < m2)]
              by_cases c5' : i.1 + 1 < m3
              · rw [if_pos c5']; omega
              · rw [if_neg c5']; omega
            · by_cases c6 : i.1 + 1 < r
              · rw [if_neg (by omega : ¬ i.1 < m1), if_neg (by omega : ¬ i.1 < m2),
                  if_neg c5,
                  if_neg (by omega : ¬ 2 * d + 1 + (i.1 - m3) < 2 * d),
                  if_neg (by omega : ¬ 2 * d + 1 + (i.1 - m3) = 2 * d),
                  if_neg (by omega : ¬ (p ≤ 2 * d + 1 + (i.1 - m3) ∧ 2 * d + 1 + (i.1 - m3) + 1 < r)),
                  if_neg (by omega : ¬ 2 * d + 1 + (i.1 - m3) + 1 = r),
                  if_pos (by omega : 2 * d + 1 + (i.1 - m3) < p),
                  Nat.mod_eq_of_lt (by omega),
                  if_pos c6, if_neg (by omega : ¬ i.1 + 1 < m1),
                  if_neg (by omega : ¬ i.1 + 1 < m2), if_neg (by omega : ¬ i.1 + 1 < m3)]
                omega
              · rw [if_neg (by omega : ¬ i.1 < m1), if_neg (by omega : ¬ i.1 < m2),
                  if_neg c5,
                  if_neg (by omega : ¬ 2 * d + 1 + (i.1 - m3) < 2 * d),
                  if_neg (by omega : ¬ 2 * d + 1 + (i.1 - m3) = 2 * d),
                  if_neg (by omega : ¬ (p ≤ 2 * d + 1 + (i.1 - m3) ∧ 2 * d + 1 + (i.1 - m3) + 1 < r)),
                  if_neg (by omega : ¬ 2 * d + 1 + (i.1 - m3) + 1 = r),
                  if_pos (by omega : 2 * d + 1 + (i.1 - m3) < p),
                  show 2 * d + 1 + (i.1 - m3) + 1 = p by omega, Nat.mod_self,
                  if_neg c6, if_pos (by omega : (0 : ℕ) < m1), mul_zero]
  -- Lift `αp, βp, γp` into `alternatingGroup (Fin r)`!
  have hord_αp : orderOf αp = p := orderOf_embedCycle hp_pos fα
  have hord_βp : orderOf βp = q := orderOf_embedCycle hq_pos fβ
  have hord_γp : orderOf γp = r := orderOf_embedCycle hr_pos fγ
  have hα_mem : αp ∈ alternatingGroup (Fin r) := mem_alternatingGroup_of_odd_order (by rw [hord_αp]; exact hp_odd)
  have hβ_mem : βp ∈ alternatingGroup (Fin r) := mem_alternatingGroup_of_odd_order (by rw [hord_βp]; exact hq_odd)
  have hγ_mem : γp ∈ alternatingGroup (Fin r) := mem_alternatingGroup_of_odd_order (by rw [hord_γp]; exact hr_odd)
  let α : alternatingGroup (Fin r) := ⟨αp, hα_mem⟩
  let β : alternatingGroup (Fin r) := ⟨βp, hβ_mem⟩
  let γ : alternatingGroup (Fin r) := ⟨γp, hγ_mem⟩
  have hord_α : orderOf α = p := by rw [Subgroup.orderOf_mk, hord_αp]
  have hord_β : orderOf β = q := by rw [Subgroup.orderOf_mk, hord_βp]
  have hord_γ : orderOf γ = r := by rw [Subgroup.orderOf_mk, hord_γp]
  have hγ_eq : α * β = γ := Subtype.ext hprod
  -- Now form the 3 cosets: `C₁ = 1 • ⟨γ⟩`, `C₂ = 1 • ⟨β⟩`, `C₃ = γ⁻¹ • ⟨α⟩`!
  -- Notice `γ⁻¹ * 1 = γ⁻¹ ∈ C₁`, AND `γ⁻¹ * α = β⁻¹ ∈ C₂`, AND `γ⁻¹ ≠ β⁻¹` (since `α ≠ 1`)!
  let Hγ := Subgroup.zpowers γ
  let Hβ := Subgroup.zpowers β
  let Hα := Subgroup.zpowers α
  let S : Finset (alternatingGroup (Fin r) × Subgroup (alternatingGroup (Fin r))) :=
    {(1, Hγ), (1, Hβ), (γ⁻¹, Hα)}
  have hcγ : Nat.card Hγ = r := by rw [Nat.card_zpowers, hord_γ]
  have hcβ : Nat.card Hβ = q := by rw [Nat.card_zpowers, hord_β]
  have hcα : Nat.card Hα = p := by rw [Nat.card_zpowers, hord_α]
  have hstitch : γ⁻¹ * α = β⁻¹ := by
    rw [← hγ_eq, mul_inv_rev, inv_mul_cancel_right]
  have hne : γ⁻¹ ≠ β⁻¹ := by
    intro heq
    have hα1 : α = 1 := by
      calc α = γ * (γ⁻¹ * α) := by group
        _ = γ * β⁻¹ := by rw [hstitch]
        _ = γ * γ⁻¹ := by rw [heq]
        _ = 1 := mul_inv_cancel γ
    have : orderOf α = 1 := by rw [hα1, orderOf_one]
    omega
  -- Compute `unionCard ≤ p + q + r - 3`
  have hU : unionCard (alternatingGroup (Fin r)) S ≤ p + q + r - 3 := by
    let C₁ := Finset.univ.filter (fun x : alternatingGroup (Fin r) => x ∈ (1 : alternatingGroup (Fin r)) • (Hγ : Set _))
    let C₂ := Finset.univ.filter (fun x : alternatingGroup (Fin r) => x ∈ (1 : alternatingGroup (Fin r)) • (Hβ : Set _))
    let C₃ := Finset.univ.filter (fun x : alternatingGroup (Fin r) => x ∈ γ⁻¹ • (Hα : Set _))
    have hunion : unionSet (alternatingGroup (Fin r)) S = C₁ ∪ C₂ ∪ C₃ := by
      ext x
      simp only [unionSet, S, C₁, C₂, C₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl | rfl | rfl, hxa⟩
        · exact Or.inl (Or.inl hxa)
        · exact Or.inl (Or.inr hxa)
        · exact Or.inr hxa
      · rintro ((h | h) | h)
        · exact ⟨(1, Hγ), Or.inl rfl, h⟩
        · exact ⟨(1, Hβ), Or.inr (Or.inl rfl), h⟩
        · exact ⟨(γ⁻¹, Hα), Or.inr (Or.inr rfl), h⟩
    have h1_in : (1 : alternatingGroup (Fin r)) ∈ C₁ ∩ C₂ := by
      simp only [Finset.mem_inter, C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨1, Hγ.one_mem, mul_one 1⟩, ⟨1, Hβ.one_mem, mul_one 1⟩⟩
    have hγi_in : γ⁻¹ ∈ (C₁ ∪ C₂) ∩ C₃ := by
      simp only [Finset.mem_inter, Finset.mem_union, C₁, C₂, C₃, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Or.inl ⟨γ⁻¹, Hγ.inv_mem (Subgroup.mem_zpowers γ), one_mul _⟩,
             ⟨1, Hα.one_mem, mul_one _⟩⟩
    have hβi_in : β⁻¹ ∈ (C₁ ∪ C₂) ∩ C₃ := by
      simp only [Finset.mem_inter, Finset.mem_union, C₁, C₂, C₃, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Or.inr ⟨β⁻¹, Hβ.inv_mem (Subgroup.mem_zpowers β), one_mul _⟩,
             ⟨α, Subgroup.mem_zpowers α, hstitch⟩⟩
    have hinter12 : 1 ≤ (C₁ ∩ C₂).card := Finset.card_pos.mpr ⟨1, h1_in⟩
    have hinter3 : 2 ≤ ((C₁ ∪ C₂) ∩ C₃).card := by
      have hpair : ({γ⁻¹, β⁻¹} : Finset (alternatingGroup (Fin r))) ⊆ (C₁ ∪ C₂) ∩ C₃ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hγi_in
        · rw [Finset.mem_singleton.mp hx2]; exact hβi_in
      calc 2 = ({γ⁻¹, β⁻¹} : Finset _).card := (Finset.card_pair hne).symm
        _ ≤ ((C₁ ∪ C₂) ∩ C₃).card := Finset.card_le_card hpair
    have hiu12 := Finset.card_union_add_card_inter C₁ C₂
    have hiu123 := Finset.card_union_add_card_inter (C₁ ∪ C₂) C₃
    have hcc1 : C₁.card = r := by rw [card_coset_eq, hcγ]
    have hcc2 : C₂.card = q := by rw [card_coset_eq, hcβ]
    have hcc3 : C₃.card = p := by rw [card_coset_eq, hcα]
    unfold unionCard
    rw [hunion]
    omega
  -- Compute `sunLHS = p + q + r - 2`
  have hLHS : sunLHS (alternatingGroup (Fin r)) S = p + q + r - 2 := by
    have hdivs : sunDivisors (alternatingGroup (Fin r)) S = {1, p, q, r} := by
      unfold sunDivisors
      simp only [S, Finset.biUnion_insert, Finset.singleton_biUnion, hcγ, hcβ, hcα,
        hp.divisors, hq.divisors, hr.divisors]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    rw [sunLHS, hdivs]
    have h1p : (1 : ℕ) ∉ ({p, q, r} : Finset ℕ) := by simp; omega
    have hpqr : p ∉ ({q, r} : Finset ℕ) := by simp; omega
    have hqr_ne : q ≠ r := by omega
    rw [Finset.sum_insert h1p, Finset.sum_insert hpqr, Finset.sum_pair hqr_ne,
      Nat.totient_one, Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr]
    omega
  refine ⟨S, Finset.insert_nonempty _ _, ?_, hLHS, hU⟩
  intro x hx
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact Or.inr (Or.inr hcγ)
  · exact Or.inr (Or.inl hcβ)
  · exact Or.inl hcα

/-- Elementary harmonic divergence: `1 + m / 2 ≤ ∑_{k=1}^{2^m} 1 / k`. -/
lemma harmonic_two_pow_ge (m : ℕ) :
    (1 : ℝ) + (m : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
      have hterm : ∀ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)),
          (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hk.2)
      calc (1 : ℝ) / 2
          = ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
            push_cast [pow_succ]; field_simp
        _ = ∑ _ ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            have : (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
              rw [Nat.card_Icc, pow_succ]; omega
            rw [this]
        _ ≤ ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := Finset.sum_le_sum hterm
    push_cast
    linarith

/-- Self-contained 20-line proof of Euler's divergence: `∑_{p ≤ N} 1/p` is unbounded! -/
lemma euler_prime_reciprocals_unbounded (B : ℝ) :
    ∃ N : ℕ, B < ∑ p ∈ (Finset.range N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  -- Choose `m` so that `Real.exp (2 * max B 0) < 1 + m / 2`
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * Real.exp (2 * max B 0))
  refine ⟨2 ^ m + 1, ?_⟩
  set P := (Finset.range (2 ^ m + 1)).filter Nat.Prime
  -- Step 1: `∑_{k=1}^{2^m} 1/k ≤ ∏_{p ∈ P} (1 - 1/p)⁻¹`
  have hprod_ge : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) ≤
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    -- Truncated geometric series: `(1 - 1/p)⁻¹ ≥ ∑_{e=0}^{m} p^(-e)` for every `p ∈ P`
    have hgeom : ∀ p ∈ P, ∑ e ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
      have hlt : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hpos : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by linarith
      rw [geom_sum_eq (ne_of_lt hlt)]
      have hnum : (1 : ℝ) - ((1 : ℝ) / (p : ℝ)) ^ (m + 1) ≤ 1 := by
        have : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (m + 1) := pow_nonneg (by positivity) _
        linarith
      calc (((1 : ℝ) / (p : ℝ)) ^ (m + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1)
          = (1 - ((1 : ℝ) / (p : ℝ)) ^ (m + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
            rw [← neg_div_neg_eq]; ring
        _ ≤ 1 / (1 - (1 : ℝ) / (p : ℝ)) := div_le_div_of_nonneg_right hnum (le_of_lt hpos)
        _ = (1 - (1 : ℝ) / (p : ℝ))⁻¹ := one_div _
    have hprod_ge_box :
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) ≤
          ∑ f ∈ P.pi (fun _ => Finset.range (m + 1)),
            ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) := by
      let emb : ℕ → (∀ p ∈ P, ℕ) := fun k p _ => k.factorization p
      have hemb_mem : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), emb k ∈ P.pi (fun _ => Finset.range (m + 1)) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [Finset.mem_pi]
        intro p hp
        rw [Finset.mem_range]
        have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
        have hpow_le : p ^ (k.factorization p) ≤ k :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)
        have h2pow : 2 ^ (k.factorization p) ≤ 2 ^ m :=
          le_trans (Nat.pow_le_pow_left hp2 _) (le_trans hpow_le hk.2)
        have hle_m : k.factorization p ≤ m := (Nat.pow_le_pow_iff_right (by norm_num)).mp h2pow
        dsimp only [emb]
        omega
      have hemb_inj : Set.InjOn emb (Finset.Icc (1 : ℕ) (2 ^ m) : Set ℕ) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        apply Nat.eq_of_factorization_eq (by omega) (by omega)
        intro p
        by_cases hp : p ∈ P
        · exact congrFun (congrFun heq p) hp
        · have hnot : ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ m), x.factorization p = 0 := by
            intro x hx
            simp only [Finset.mem_Icc] at hx
            by_contra hne
            have hmem_pf : p ∈ x.primeFactors := by
              rw [← Nat.support_factorization, Finsupp.mem_support_iff]
              exact hne
            rcases Nat.mem_primeFactors.mp hmem_pf with ⟨hprime, hpdvd, _⟩
            have hple : p ≤ 2 ^ m := le_trans (Nat.le_of_dvd (by omega) hpdvd) hx.2
            exact hp (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩)
          rw [hnot a (Finset.mem_Icc.mpr ha), hnot b (Finset.mem_Icc.mpr hb)]
      have hemb_val : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (emb k p.1 p.2) = (1 : ℝ) / (k : ℝ) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have hkprod : (k : ℝ) = ∏ p ∈ P.attach, ((p.1 : ℝ) ^ (k.factorization p.1)) := by
          norm_cast
          rw [Finset.prod_attach (s := P) (f := fun p => p ^ k.factorization p)]
          have hsub : k.primeFactors ⊆ P := by
            intro p hp
            rcases Nat.mem_primeFactors.mp hp with ⟨hprime, hpdvd, _⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
              have := Nat.le_of_dvd (by omega) hpdvd; omega), hprime⟩
          have h1 := Nat.prod_factorization_pow_eq_self (by omega : k ≠ 0)
          rw [Finsupp.prod, Nat.support_factorization] at h1
          calc k = ∏ p ∈ k.primeFactors, p ^ k.factorization p := h1.symm
            _ = ∏ p ∈ P, p ^ k.factorization p :=
                Finset.prod_subset hsub (fun p _ hpnot => by
                  have h0 : k.factorization p = 0 :=
                    Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
                  rw [h0, pow_zero])
        rw [hkprod, one_div, ← Finset.prod_inv_distrib]
        apply Finset.prod_congr rfl
        intro p _
        simp [emb, one_div, inv_pow]
      calc ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ)
          = ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (emb k p.1 p.2) :=
            Finset.sum_congr rfl (fun k hk => (hemb_val k hk).symm)
        _ = ∑ f ∈ (Finset.Icc (1 : ℕ) (2 ^ m)).image emb,
              ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) := by
            rw [Finset.sum_image (fun a ha b hb h => hemb_inj ha hb h)]
        _ ≤ ∑ f ∈ P.pi (fun _ => Finset.range (m + 1)),
              ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro f hf
              rcases Finset.mem_image.mp hf with ⟨k, hk, rfl⟩
              exact hemb_mem k hk
            · intro f _ _
              exact Finset.prod_nonneg (fun p _ => pow_nonneg (by positivity) _)
    have hprod_eq_box :
        ∏ p ∈ P, ∑ e ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ e =
          ∑ f ∈ P.pi (fun _ => Finset.range (m + 1)),
            ∏ p ∈ P.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p.1 p.2) := by
      rw [Finset.prod_sum]
    calc ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ)
        ≤ ∏ p ∈ P, ∑ e ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ e := hprod_eq_box ▸ hprod_ge_box
      _ ≤ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
          finset_prod_le_prod_nonneg (fun p _ => Finset.sum_nonneg (fun _ _ => pow_nonneg (by positivity) _)) hgeom
  -- Step 2: `∏_{p ∈ P} (1 - 1/p)⁻¹ ≤ Real.exp (2 * ∑_{p ∈ P} 1/p)`
  have hprod_le_exp : ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤ Real.exp (2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply finset_prod_le_prod_nonneg
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
      have : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      exact inv_nonneg.mpr (le_of_lt this)
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
      have hpos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h1 : (1 - (1 : ℝ) / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
        have hsub : 1 - (1 : ℝ) / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp0]
        rw [hsub, inv_div]
        field_simp [hp1]
        ring
      have h2 : 1 / ((p : ℝ) - 1) ≤ 2 * (1 / (p : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) hpos]; linarith
      rw [h1]
      exact le_trans (by linarith) (Real.add_one_le_exp (2 * (1 / (p : ℝ))))
  -- Combine with `harmonic_two_pow_ge`
  have hchain : Real.exp (2 * max B 0) < Real.exp (2 * ∑ p ∈ P, (1 : ℝ) / p) := by
    have h1 := harmonic_two_pow_ge m
    linarith
  have hlt := Real.exp_lt_exp.mp hchain
  have hB : B ≤ max B 0 := le_max_left B 0
  linarith

/-- Group a sorted list of elements into disjoint consecutive triples, leaving at most 2 leftovers. -/
def groupTriples : List ℕ → List (ℕ × ℕ × ℕ) × List ℕ
  | a :: b :: c :: rest =>
    let (ts, rem) := groupTriples rest
    ((a, b, c) :: ts, rem)
  | rem => ([], rem)

lemma groupTriples_rem_len (L : List ℕ) : (groupTriples L).2.length ≤ 2 := by
  match L with
  | [] => simp [groupTriples]
  | [_] => simp [groupTriples]
  | [_, _] => simp [groupTriples]
  | _ :: _ :: _ :: rest =>
    simp only [groupTriples]
    exact groupTriples_rem_len rest

lemma groupTriples_sum_inv (L : List ℕ) :
    (L.map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).sum =
      ((groupTriples L).1.map (fun t => (1 : ℚ) / (t.1 : ℚ) + 1 / (t.2.1 : ℚ) + 1 / (t.2.2 : ℚ))).sum +
      ((groupTriples L).2.map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).sum := by
  match L with
  | [] => simp [groupTriples]
  | [a] => simp [groupTriples]
  | [a, b] => simp [groupTriples]
  | a :: b :: c :: rest =>
    simp only [groupTriples, List.map_cons, List.sum_cons]
    have ih := groupTriples_sum_inv rest
    linarith

lemma groupTriples_mem_and_sorted (L : List ℕ) (hsorted : L.Pairwise (· < ·)) :
    (∀ t ∈ (groupTriples L).1,
      t.1 ∈ L ∧ t.2.1 ∈ L ∧ t.2.2 ∈ L ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2) ∧
    (∀ x ∈ (groupTriples L).2, x ∈ L) ∧
    (groupTriples L).1.Pairwise (fun t₁ t₂ => t₁.2.2 < t₂.1) := by
  match L with
  | [] => simp [groupTriples]
  | [a] => simp [groupTriples]
  | [a, b] => simp [groupTriples]
  | a :: b :: c :: rest =>
    simp only [groupTriples]
    rw [List.pairwise_cons] at hsorted
    rcases hsorted with ⟨ha, hsorted1⟩
    rw [List.pairwise_cons] at hsorted1
    rcases hsorted1 with ⟨hb, hsorted2⟩
    rw [List.pairwise_cons] at hsorted2
    rcases hsorted2 with ⟨hc, hsorted_rest⟩
    obtain ⟨h1, h2, h3⟩ := groupTriples_mem_and_sorted rest hsorted_rest
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          ha b List.mem_cons_self, hb c List.mem_cons_self⟩
      · obtain ⟨m1, m2, m3, l1, l2⟩ := h1 t ht'
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1)),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m3)), l1, l2⟩
    · intro x hx
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h2 x hx)))
    · rw [List.pairwise_cons]
      refine ⟨fun t ht => hc t.1 (h1 t ht).1, h3⟩

/-- Build a finite group from a list of strictly increasing odd-prime triples `(p_j, q_j, r_j)`
satisfying `3 ≤ p_j < q_j < r_j < p_j + q_j`, achieving
`sunDefect G ≥ ∏_j (1 + 1 / (p_j + q_j + r_j - 3))`. -/
lemma exists_group_of_prime_triples (T : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ t ∈ T, t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      3 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < t.1 + t.2.1)
    (hdisj : T.Pairwise (fun t₁ t₂ => t₁.2.2 < t₂.1)) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (S : Finset (G × Subgroup G)),
      S.Nonempty ∧
      (∀ x ∈ S, ∀ p : ℕ, p.Prime → p ∣ Nat.card x.2 → ∃ t ∈ T, p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) ∧
      (T.map (fun t => (1 : ℚ) + 1 / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ))).prod ≤
        (sunLHS G S : ℚ) / (unionCard G S : ℚ) := by
  induction T with
  | nil =>
    refine ⟨PUnit, inferInstance, inferInstance, {(1, ⊤)}, Finset.singleton_nonempty _, ?_, ?_⟩
    · intro x _ p hp hpdvd
      have hc : Nat.card x.2 = 1 := by
        have h1 : Nat.card x.2 ∣ Nat.card PUnit := Subgroup.card_subgroup_dvd_card x.2
        rw [Nat.card_eq_fintype_card (α := PUnit), Fintype.card_punit] at h1
        exact Nat.eq_one_of_dvd_one h1
      rw [hc] at hpdvd
      exact absurd (Nat.eq_one_of_dvd_one hpdvd) hp.ne_one
    · change (1 : ℚ) ≤ (sunLHS PUnit {(1, ⊤)} : ℚ) / (unionCard PUnit {(1, ⊤)} : ℚ)
      rw [sunLHS_singleton_top, unionCard_singleton_top]
      simp
  | cons t ts ih =>
    rw [List.pairwise_cons] at hdisj
    rcases hdisj with ⟨ht_lt, hdisj_ts⟩
    have ht := hvalid t List.mem_cons_self
    have hts : ∀ s ∈ ts, s.1.Prime ∧ s.2.1.Prime ∧ s.2.2.Prime ∧
        3 ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 < s.2.2 ∧ s.2.2 < s.1 + s.2.1 :=
      fun s hs => hvalid s (List.mem_cons_of_mem _ hs)
    obtain ⟨G₂, instG₂, instF₂, S₂, hS₂ne, hS₂primes, hratio₂⟩ := ih hts hdisj_ts
    rcases ht with ⟨hp, hq, hr, hp3, hpq, hqr, hrpq⟩
    obtain ⟨S₁, hS₁ne, hS₁ords, hLHS₁, hU₁⟩ :=
      alternatingGroup_prime_triple_family hp hq hr hp3 hpq hqr hrpq
    have hcop : ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂, Nat.Coprime (Nat.card p₁.2) (Nat.card p₂.2) := by
      intro p₁ hp₁ p₂ hp₂
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨r₀, hr₀p, hr₀dvd⟩ := Nat.exists_prime_and_dvd hne
      have hd1 : r₀ ∣ Nat.card p₁.2 := dvd_trans hr₀dvd (Nat.gcd_dvd_left _ _)
      have hd2 : r₀ ∣ Nat.card p₂.2 := dvd_trans hr₀dvd (Nat.gcd_dvd_right _ _)
      obtain ⟨s, hs, hr₀s⟩ := hS₂primes p₂ hp₂ r₀ hr₀p hd2
      have hs_lt : t.2.2 < s.1 := ht_lt s hs
      have hss := hts s hs
      have hr₀_ge : s.1 ≤ r₀ := by rcases hr₀s with rfl | rfl | rfl <;> omega
      have hr₀_le : r₀ ≤ t.2.2 := by
        rcases hS₁ords p₁ hp₁ with h | h | h <;> rw [h] at hd1
        · have := (Nat.prime_dvd_prime_iff_eq hr₀p hp).mp hd1; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr₀p hq).mp hd1; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr₀p hr).mp hd1; omega
      omega
    obtain ⟨S, hSne, hSord, hLHS, hU⟩ :=
      sunRatio_prod_of_coprime_orders S₁ S₂ hS₁ne hS₂ne hcop
    refine ⟨alternatingGroup (Fin t.2.2) × G₂, inferInstance, inferInstance, S, hSne, ?_, ?_⟩
    · intro x hx r₀ hr₀p hr₀dvd
      rcases hSord x hx with ⟨p₁, hp₁, p₂, hp₂, hcard⟩
      rw [hcard] at hr₀dvd
      rcases hr₀p.dvd_mul.mp hr₀dvd with hd1 | hd2
      · refine ⟨t, List.mem_cons_self, ?_⟩
        rcases hS₁ords p₁ hp₁ with h | h | h <;> rw [h] at hd1
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr₀p hp).mp hd1)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr₀p hq).mp hd1))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr₀p hr).mp hd1))
      · obtain ⟨s, hs, hr₀s⟩ := hS₂primes p₂ hp₂ r₀ hr₀p hd2
        exact ⟨s, List.mem_cons_of_mem _ hs, hr₀s⟩
    · simp only [List.map_cons, List.prod_cons]
      have hU₁pos : (0 : ℚ) < (unionCard _ S₁ : ℚ) :=
        Nat.cast_pos.mpr (unionCard_pos_of_nonempty _ hS₁ne)
      have hU₂pos : (0 : ℚ) < (unionCard G₂ S₂ : ℚ) :=
        Nat.cast_pos.mpr (unionCard_pos_of_nonempty G₂ hS₂ne)
      have hdenom_pos : (0 : ℚ) < ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ) := by
        exact_mod_cast (show 0 < t.1 + t.2.1 + t.2.2 - 3 by omega)
      have hr1 : (1 : ℚ) + 1 / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ) ≤
          (sunLHS (alternatingGroup (Fin t.2.2)) S₁ : ℚ) / (unionCard _ S₁ : ℚ) := by
        rw [hLHS₁]
        have hnum_eq : ((t.1 + t.2.1 + t.2.2 - 2 : ℕ) : ℚ) =
            ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ) + 1 := by
          have : t.1 + t.2.1 + t.2.2 - 2 = (t.1 + t.2.1 + t.2.2 - 3) + 1 := by omega
          exact_mod_cast this
        rw [hnum_eq, show (1 : ℚ) + 1 / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ) =
            (((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ) + 1) / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ) from by
          field_simp]
        exact div_le_div_of_nonneg_left (by positivity) hU₁pos (Nat.cast_le.mpr hU₁)
      have hprod_eq : (sunLHS (alternatingGroup (Fin t.2.2) × G₂) S : ℚ) / (unionCard _ S : ℚ) =
          ((sunLHS _ S₁ : ℚ) / (unionCard _ S₁ : ℚ)) * ((sunLHS G₂ S₂ : ℚ) / (unionCard G₂ S₂ : ℚ)) := by
        rw [hLHS, hU]; push_cast; ring
      rw [hprod_eq]
      have hnonneg2 : (0 : ℚ) ≤ (ts.map (fun s => (1 : ℚ) + 1 / ((s.1 + s.2.1 + s.2.2 - 3 : ℕ) : ℚ))).prod := by
        apply List.prod_nonneg
        intro x hx
        rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
        positivity
      exact mul_le_mul hr1 hratio₂ hnonneg2 (by positivity)

lemma prod_one_add_ge_one_add_sum (L : List ℚ) (hpos : ∀ x ∈ L, 0 ≤ x) :
    1 + L.sum ≤ (L.map (fun x => 1 + x)).prod := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    have ha : 0 ≤ a := hpos a List.mem_cons_self
    have has : ∀ x ∈ as, 0 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have hsum : 0 ≤ as.sum := List.sum_nonneg has
    have hih := ih has
    nlinarith

/-- **Unboundedness Theorem (`sup_G δ(G) = ∞`):**
For every rational bound `B : ℚ`, there exists a finite group `G` (a direct product of
alternating groups `∏_j A_{r_j}`) with `B < sunDefect G`. -/
theorem sunDefect_unbounded (B : ℚ) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), B < sunDefect G := by
  -- Use Euler's divergence to pick `K` such that the sum of `1/p` over primes `< 2^K` exceeds `18 * max B 0 + 3`
  obtain ⟨N, hN⟩ := euler_prime_reciprocals_unbounded (18 * max (B : ℝ) 0 + 4)
  -- Pick `K` with `N ≤ 2 ^ K` and `K ≥ 2`
  let K := max N 2
  have hNK : N ≤ 2 ^ K := le_trans (le_max_left N 2) (Nat.le_of_lt Nat.lt_two_pow_self)
  -- For each dyadic block `m ∈ [1, K - 1]`, collect odd primes in `[2^m, 2^(m+1))` in increasing order
  let blockPrimes (m : ℕ) : List ℕ :=
    ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun p => p.Prime ∧ 3 ≤ p)).sort (· ≤ ·)
  let blockTriples (m : ℕ) : List (ℕ × ℕ × ℕ) := (groupTriples (blockPrimes m)).1
  let blockRem (m : ℕ) : List ℕ := (groupTriples (blockPrimes m)).2
  let allTriples : List (ℕ × ℕ × ℕ) := (List.range K).flatMap (fun m => if 1 ≤ m then blockTriples m else [])
  -- Every block list is strictly increasing and lies in `[2^m, 2^(m+1))`
  have hbp_sorted : ∀ m, (blockPrimes m).Pairwise (· < ·) := by
    intro m
    have hle := Finset.pairwise_sort
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun p => p.Prime ∧ 3 ≤ p)) (· ≤ ·)
    have hnd := Finset.sort_nodup
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun p => p.Prime ∧ 3 ≤ p)) (· ≤ ·)
    exact (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hbp_mem : ∀ m x, x ∈ blockPrimes m ↔ 2 ^ m ≤ x ∧ x < 2 ^ (m + 1) ∧ x.Prime ∧ 3 ≤ x := by
    intro m x
    simp only [blockPrimes, Finset.mem_sort, Finset.mem_filter, Finset.mem_Ico]
    tauto
  have hvalid : ∀ t ∈ allTriples, t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      3 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < t.1 + t.2.1 := by
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨m, _, htm⟩
    by_cases hm : 1 ≤ m
    · simp only [hm, ↓reduceIte] at htm
      have hms := (groupTriples_mem_and_sorted (blockPrimes m) (hbp_sorted m)).1 t htm
      obtain ⟨h1lo, h1hi, h1p, h13⟩ := (hbp_mem m t.1).mp hms.1
      obtain ⟨h2lo, h2hi, h2p, _⟩ := (hbp_mem m t.2.1).mp hms.2.1
      obtain ⟨h3lo, h3hi, h3p, _⟩ := (hbp_mem m t.2.2).mp hms.2.2.1
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
      exact ⟨h1p, h2p, h3p, h13, hms.2.2.2.1, hms.2.2.2.2, by omega⟩
    · simp [hm] at htm
  have hdisj : allTriples.Pairwise (fun t₁ t₂ => t₁.2.2 < t₂.1) := by
    have hgen : ∀ n : ℕ,
        ((List.range n).flatMap (fun m => if 1 ≤ m then blockTriples m else [])).Pairwise
          (fun t₁ t₂ => t₁.2.2 < t₂.1) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
        refine ⟨ih, ?_, ?_⟩
        · by_cases hk : 1 ≤ k
          · simp only [hk, ↓reduceIte]
            exact (groupTriples_mem_and_sorted (blockPrimes k) (hbp_sorted k)).2.2
          · simp [hk]
        · intro t₁ ht₁ t₂ ht₂
          rcases List.mem_flatMap.mp ht₁ with ⟨m, hm_rng, htm⟩
          have hmk : m < k := List.mem_range.mp hm_rng
          by_cases hm : 1 ≤ m <;> by_cases hk : 1 ≤ k
          · simp only [hm, ↓reduceIte] at htm
            simp only [hk, ↓reduceIte] at ht₂
            have h1 := (hbp_mem m t₁.2.2).mp
              ((groupTriples_mem_and_sorted (blockPrimes m) (hbp_sorted m)).1 t₁ htm).2.2.1
            have h2 := (hbp_mem k t₂.1).mp
              ((groupTriples_mem_and_sorted (blockPrimes k) (hbp_sorted k)).1 t₂ ht₂).1
            have hpow : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          · simp [hk] at ht₂
          · simp [hm] at htm
          · simp [hm] at htm
    exact hgen K
  -- Bound the sum over all triples from below using Euler's prime sum!
  have hsum_triples :
      max B 0 < (allTriples.map (fun t => (1 : ℚ) / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ))).sum := by
    -- Compare in `ℝ` with `∑ p < 2^K prime, 1/p`
    have hprime_lt : 18 * max (B : ℝ) 0 + 4 <
        ∑ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 : ℝ) / p := by
      refine lt_of_lt_of_le hN ?_
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨lt_of_lt_of_le hp.1 hNK, hp.2⟩
      · intro p _ _; positivity
    -- Split primes `< 2^K` into `{2}` + dyadic blocks `m ∈ [1, K - 1]`
    have hsplit_all :
        ∑ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ≤
          1 / 2 + ∑ m ∈ Finset.Ico (1 : ℕ) K,
            ((blockPrimes m).map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).sum := by
      have hsub : (Finset.range (2 ^ K)).filter Nat.Prime ⊆
          insert (2 : ℕ) ((Finset.Ico (1 : ℕ) K).biUnion (fun m =>
            (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p))) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp
        by_cases hp2 : p = 2
        · subst hp2; exact Finset.mem_insert_self 2 _
        · apply Finset.mem_insert_of_mem
          rw [Finset.mem_biUnion]
          have hp3 : 3 ≤ p := by have := hp.2.two_le; omega
          refine ⟨Nat.log 2 p, Finset.mem_Ico.mpr ⟨?_, ?_⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
              Nat.lt_pow_succ_log_self (by norm_num) p⟩, hp.2, hp3⟩⟩
          · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
          · exact Nat.log_lt_of_lt_pow (by omega) hp.1
      have hdisj_blocks : Set.PairwiseDisjoint (Finset.Ico (1 : ℕ) K : Set ℕ)
          (fun m => (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p)) := by
        intro m₁ _ m₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hlt
          omega
        · have : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hgt
          omega
      calc ∑ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 : ℚ) / (p : ℚ)
          ≤ ∑ p ∈ insert (2 : ℕ) ((Finset.Ico (1 : ℕ) K).biUnion (fun m =>
              (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p))), (1 : ℚ) / (p : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ (1 : ℚ) / 2 + ∑ p ∈ (Finset.Ico (1 : ℕ) K).biUnion (fun m =>
              (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p)), (1 : ℚ) / (p : ℚ) := by
            by_cases h2 : (2 : ℕ) ∈ (Finset.Ico (1 : ℕ) K).biUnion (fun m =>
                (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p))
            · rw [Finset.insert_eq_of_mem h2]; linarith
            · rw [Finset.sum_insert h2]; norm_num
        _ = 1 / 2 + ∑ m ∈ Finset.Ico (1 : ℕ) K,
              ∑ p ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p), (1 : ℚ) / (p : ℚ) := by
            rw [Finset.sum_biUnion hdisj_blocks]
        _ = 1 / 2 + ∑ m ∈ Finset.Ico (1 : ℕ) K,
              ((blockPrimes m).map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).sum := by
            congr 1
            apply Finset.sum_congr rfl
            intro m _
            simp only [blockPrimes]
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
            rfl
    -- Leftovers across all blocks sum to at most `∑_{m=1}^{K-1} 2 / 2^m ≤ 2`
    have hlist_sum_le : ∀ (L : List ℚ) (c : ℚ), (∀ y ∈ L, y ≤ c) → L.sum ≤ (L.length : ℚ) * c := by
      intro L c hL
      induction L with
      | nil => simp
      | cons a as iha =>
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have ha := hL a List.mem_cons_self
        have has := iha (fun y hy => hL y (List.mem_cons_of_mem _ hy))
        linarith
    have hrem_le : ∀ m ∈ Finset.Ico (1 : ℕ) K,
        ((blockRem m).map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).sum ≤ 2 / (2 ^ m : ℚ) := by
      intro m _
      have hlen : (blockRem m).length ≤ 2 := groupTriples_rem_len (blockPrimes m)
      have hterm : ∀ y ∈ (blockRem m).map (fun x : ℕ => (1 : ℚ) / (x : ℚ)), y ≤ 1 / (2 ^ m : ℚ) := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hxm := (hbp_mem m x).mp
          ((groupTriples_mem_and_sorted (blockPrimes m) (hbp_sorted m)).2.1 x hx)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hxm.1)
      calc ((blockRem m).map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).sum
          ≤ (((blockRem m).map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).length : ℚ) * (1 / (2 ^ m : ℚ)) :=
            hlist_sum_le _ _ hterm
        _ = ((blockRem m).length : ℚ) * (1 / (2 ^ m : ℚ)) := by simp
        _ ≤ 2 * (1 / (2 ^ m : ℚ)) := by
            apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) (by positivity)
        _ = 2 / (2 ^ m : ℚ) := by ring
    have hrem_sum : ∑ m ∈ Finset.Ico (1 : ℕ) K, ((blockRem m).map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).sum ≤ 2 := by
      calc ∑ m ∈ Finset.Ico (1 : ℕ) K, ((blockRem m).map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).sum
          ≤ ∑ m ∈ Finset.Ico (1 : ℕ) K, (2 : ℚ) / (2 ^ m : ℚ) := Finset.sum_le_sum hrem_le
        _ ≤ 2 := by
            have hgeo : ∀ n : ℕ, ∑ m ∈ Finset.Ico (1 : ℕ) (n + 1), (2 : ℚ) / (2 ^ m : ℚ) = 2 - 2 / (2 ^ n : ℚ) := by
              intro n
              induction n with
              | zero => simp
              | succ n ihn =>
                have h1 : Finset.Ico (1 : ℕ) (n + 2) = insert (n + 1) (Finset.Ico (1 : ℕ) (n + 1)) := by
                  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                rw [h1, Finset.sum_insert (by simp), ihn, pow_succ]
                field_simp; ring
            have hK1 : 1 ≤ K := by omega
            have hEq := hgeo (K - 1)
            rw [show K - 1 + 1 = K by omega] at hEq
            rw [hEq]
            have : (0 : ℚ) ≤ 2 / (2 ^ (K - 1) : ℚ) := by positivity
            linarith
    -- For each triple `(p, q, r)` in block `m`: `1/p + 1/q + 1/r ≤ 18 / (p + q + r - 3)`!
    have htriple_cmp : ∀ t ∈ allTriples,
        (1 : ℚ) / (t.1 : ℚ) + 1 / (t.2.1 : ℚ) + 1 / (t.2.2 : ℚ) ≤
          18 * ((1 : ℚ) / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ)) := by
      intro t ht
      rcases hvalid t ht with ⟨_, _, _, hp3, hpq, hqr, hrpq⟩
      have h1 : (t.1 : ℚ) > 0 := by exact_mod_cast (show 0 < t.1 by omega)
      have h2 : (t.2.1 : ℚ) > 0 := by exact_mod_cast (show 0 < t.2.1 by omega)
      have h3 : (t.2.2 : ℚ) > 0 := by exact_mod_cast (show 0 < t.2.2 by omega)
      have hden : ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ) > 0 := by
        exact_mod_cast (show 0 < t.1 + t.2.1 + t.2.2 - 3 by omega)
      have hle_6p : ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ) ≤ 6 * (t.1 : ℚ) := by
        -- Wait: `r < p + q`, and `q < 2 * p` since `p, q, r ∈ [2^m, 2^(m+1))`!
        rcases List.mem_flatMap.mp ht with ⟨m, _, htm⟩
        by_cases hm : 1 ≤ m
        · simp only [hm, ↓reduceIte] at htm
          have hms := (groupTriples_mem_and_sorted (blockPrimes m) (hbp_sorted m)).1 t htm
          have h1m := (hbp_mem m t.1).mp hms.1
          have h2m := (hbp_mem m t.2.1).mp hms.2.1
          have h3m := (hbp_mem m t.2.2).mp hms.2.2.1
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
          have hnat : t.1 + t.2.1 + t.2.2 - 3 ≤ 6 * t.1 := by omega
          exact_mod_cast hnat
        · simp [hm] at htm
      have hq_ge : (t.1 : ℚ) ≤ (t.2.1 : ℚ) := by exact_mod_cast le_of_lt hpq
      have hr_ge : (t.1 : ℚ) ≤ (t.2.2 : ℚ) := by exact_mod_cast le_of_lt (lt_trans hpq hqr)
      have hinv2 : (1 : ℚ) / (t.2.1 : ℚ) ≤ 1 / (t.1 : ℚ) := one_div_le_one_div_of_le h1 hq_ge
      have hinv3 : (1 : ℚ) / (t.2.2 : ℚ) ≤ 1 / (t.1 : ℚ) := one_div_le_one_div_of_le h1 hr_ge
      have hinv_den : (1 : ℚ) / (6 * (t.1 : ℚ)) ≤ 1 / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ) :=
        one_div_le_one_div_of_le hden hle_6p
      calc (1 : ℚ) / (t.1 : ℚ) + 1 / (t.2.1 : ℚ) + 1 / (t.2.2 : ℚ)
          ≤ 3 * ((1 : ℚ) / (t.1 : ℚ)) := by linarith
        _ = 18 * ((1 : ℚ) / (6 * (t.1 : ℚ))) := by field_simp; ring
        _ ≤ 18 * ((1 : ℚ) / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ)) := by linarith
    have hall_sum_eq :
        ∑ m ∈ Finset.Ico (1 : ℕ) K, ((blockTriples m).map (fun t => (1 : ℚ) / (t.1 : ℚ) + 1 / (t.2.1 : ℚ) + 1 / (t.2.2 : ℚ))).sum =
          (allTriples.map (fun t => (1 : ℚ) / (t.1 : ℚ) + 1 / (t.2.1 : ℚ) + 1 / (t.2.2 : ℚ))).sum := by
      let f : (ℕ × ℕ × ℕ) → ℚ := fun t => (1 : ℚ) / (t.1 : ℚ) + 1 / (t.2.1 : ℚ) + 1 / (t.2.2 : ℚ)
      have hgen : ∀ n : ℕ,
          ∑ m ∈ Finset.Ico (1 : ℕ) n, ((blockTriples m).map f).sum =
            (((List.range n).flatMap (fun m => if 1 ≤ m then blockTriples m else [])).map f).sum := by
        intro n
        induction n with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append, List.sum_append]
          by_cases hk : 1 ≤ k
          · have hico : Finset.Ico (1 : ℕ) (k + 1) = insert k (Finset.Ico (1 : ℕ) k) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hico, Finset.sum_insert (by simp), ihk, if_pos hk, add_comm]
          · have hk0 : k = 0 := by omega
            subst hk0; simp
      exact hgen K
    have hle18 :
        (allTriples.map (fun t => (1 : ℚ) / (t.1 : ℚ) + 1 / (t.2.1 : ℚ) + 1 / (t.2.2 : ℚ))).sum ≤
          18 * (allTriples.map (fun t => (1 : ℚ) / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ))).sum := by
      have hmul_list : ∀ (L : List (ℕ × ℕ × ℕ)) (g : (ℕ × ℕ × ℕ) → ℚ),
          18 * (L.map g).sum = (L.map (fun t => 18 * g t)).sum := by
        intro L g
        induction L with
        | nil => simp
        | cons t ts ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
      rw [hmul_list]
      have hlist_le : ∀ (L : List (ℕ × ℕ × ℕ)) (f g : (ℕ × ℕ × ℕ) → ℚ),
          (∀ t ∈ L, f t ≤ g t) → (L.map f).sum ≤ (L.map g).sum := by
        intro L f g hfg
        induction L with
        | nil => simp
        | cons t ts iht =>
          simp only [List.map_cons, List.sum_cons]
          have hhead := hfg t List.mem_cons_self
          have htail := iht (fun s hs => hfg s (List.mem_cons_of_mem _ hs))
          linarith
      exact hlist_le allTriples _ _ htriple_cmp
    have hcomb_q :
        ∑ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ≤
          5 / 2 + 18 * (allTriples.map (fun t => (1 : ℚ) / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ))).sum := by
      have hsum_blocks :
          ∑ m ∈ Finset.Ico (1 : ℕ) K, ((blockPrimes m).map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).sum =
            ∑ m ∈ Finset.Ico (1 : ℕ) K, ((blockTriples m).map (fun t => (1 : ℚ) / (t.1 : ℚ) + 1 / (t.2.1 : ℚ) + 1 / (t.2.2 : ℚ))).sum +
            ∑ m ∈ Finset.Ico (1 : ℕ) K, ((blockRem m).map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).sum := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun m _ => groupTriples_sum_inv (blockPrimes m))
      linarith
    have hcomb_r : (∑ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        5 / 2 + 18 * ((allTriples.map (fun t => (1 : ℚ) / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ))).sum : ℝ) := by
      have hcast := (Rat.cast_le (K := ℝ)).mpr hcomb_q
      rw [Rat.cast_sum, Rat.cast_add, Rat.cast_mul] at hcast
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using hcast
    have hgt_r : (max B 0 : ℝ) <
        ((allTriples.map (fun t => (1 : ℚ) / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ))).sum : ℝ) := by
      have hmax_cast : (max B 0 : ℚ) = max B 0 := rfl
      have : (max (B : ℝ) 0) = ((max B 0 : ℚ) : ℝ) := by simp
      linarith
    exact_mod_cast hgt_r
  -- Now instantiate our finite group `G = ∏ A_{r_j}`!
  obtain ⟨G, instG, instF, S, hSne, _, hratio⟩ := exists_group_of_prime_triples allTriples hvalid hdisj
  refine ⟨G, instG, instF, ?_⟩
  let xs : List ℚ := allTriples.map (fun t => (1 : ℚ) / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ))
  have hxs_nonneg : ∀ x ∈ xs, 0 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    positivity
  have hprod_ge := prod_one_add_ge_one_add_sum xs hxs_nonneg
  have hmap_eq : xs.map (fun x => 1 + x) =
      allTriples.map (fun t => (1 : ℚ) + 1 / ((t.1 + t.2.1 + t.2.2 - 3 : ℕ) : ℚ)) := by
    simp [xs, List.map_map, Function.comp_def]
  rw [hmap_eq] at hprod_ge
  have hB_le : B ≤ max B 0 := le_max_left B 0
  have hdelta_ge := sunDefect_ge_ratio G hSne
  linarith

end Unboundedness

end HerzogSchonheim


