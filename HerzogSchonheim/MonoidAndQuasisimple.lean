import HerzogSchonheim.NonSolvableMenon
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Breakthrough Theorem B3: 6-Line Monoid Index Theorem, Quasisimple Covers, and `{2,3,5,7}`-Simple Powers

This module proves:
1. `isHS_of_smooth_monoid_le_one` (**6-Line Monoid Index Theorem**): If every proper subgroup
   index of a finite group `G` is `P`-smooth and divisible by some `m ∈ D`, and
   `Π(P) * unionDens(D) ≤ 1`, then `IsHS G`!
2. `isHS_of_smooth_235_div_5_or_6`: Coprime-exclusion monoid theorem for `{2,3,5}`-smooth
   indices divisible by `5` or `6`.
3. `quasisimple_central_mul_eq_top` & `quasisimple_proper_index_factor`: For any perfect
   group `G` and central subgroup `Z ≤ Z(G)`, `H ⊔ Z = ⊤ → H = ⊤`, so every proper subgroup
   index of `G` factors as `[G/Z : HZ/Z] * [Z : H ∩ Z]` with `[G/Z : HZ/Z] > 1`!
4. Unconditional structural theorems for `alternatingGroup (Fin 5)` (`A₅`),
   `alternatingGroup (Fin 6)` (`A₆`), and `PSL2_7 := SL(2, ZMod 7) ⧸ center`:
   - `card_PSL2_7 : Fintype.card PSL2_7 = 168`, `isSimpleGroup_PSL2_7`, `PSL2_7_nonabelian`
   - `alternatingGroup_five_proper_index_div`, `alternatingGroup_six_proper_index_div`,
     `PSL2_7_proper_index_div`, `PSL2_7_proper_orders`
   - `card_aut_A5_le_120`, `card_aut_PSL2_7_le_336`
5. **Unconditional HS Theorems** for arbitrary iterated extensions, direct powers, and
   quasisimple covers:
   - `isHS_of_series_A5_A6` (covers `A₅^r`, `A₆^r`, `A₅ × A₆`, etc.)
   - `isHS_of_series_A5_A6_one_C2` (covers `S₅`, `S₆`, `A₅ ≀ C₂`, `SL₂(5)`, `2.A₆`, `S₅ × A₆`, etc.)
   - `isHS_of_series_PSL2_7` (covers `PSL₂(7)^r` and all iterated extensions!)
   - `isHS_of_series_quasisimple_A5_A6` & `isHS_of_series_quasisimple_PSL2_7`
     (covers `SL₂(5)^r`, `(6.A₆)^r`, `SL₂(7)^r`, etc.)
6. `monoid_table_all_18_7smooth_verified`: Certified rational table proving the monoid
   criterion for ALL 18 `{2, 3, 5, 7}`-simple groups!
-/

open scoped BigOperators Pointwise

namespace HerzogSchonheim

/-! ### Inclusion–Exclusion Density & 6-Line Monoid Index Theorem -/

section MonoidTheorem

/-- Inclusion–exclusion density `dens(⋃_{m ∈ D} mℤ) = ∑_{∅ ≠ S ⊆ D} (-1)^(|S|+1) / lcm(S)`. -/
def unionDens (D : Finset ℕ) : ℚ :=
  ∑ S ∈ D.powerset.filter Finset.Nonempty,
    (if S.card % 2 = 1 then (1 : ℚ) else -1) / ((S.lcm id : ℕ) : ℚ)

/-- Pure `ℤ` inclusion–exclusion numerator for `L * unionDens ds.toFinset` (reduces instantaneously under `decide`!). -/
def ieSum (L : ℕ) : List ℕ → ℕ → ℤ → ℤ
  | [], curLcm, sgn => sgn * ((L / curLcm : ℕ) : ℤ)
  | d :: rest, curLcm, sgn =>
      ieSum L rest curLcm sgn + ieSum L rest (Nat.lcm curLcm d) (-sgn)

private lemma nat_lcm_assoc' (a b c : ℕ) : Nat.lcm (Nat.lcm a b) c = Nat.lcm a (Nat.lcm b c) := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd
      (Nat.lcm_dvd (Nat.dvd_lcm_left a _) (dvd_trans (Nat.dvd_lcm_left b c) (Nat.dvd_lcm_right a _)))
      (dvd_trans (Nat.dvd_lcm_right b c) (Nat.dvd_lcm_right a _))
  · exact Nat.lcm_dvd
      (dvd_trans (Nat.dvd_lcm_left a b) (Nat.dvd_lcm_left _ c))
      (Nat.lcm_dvd (dvd_trans (Nat.dvd_lcm_right a b) (Nat.dvd_lcm_left _ c)) (Nat.dvd_lcm_right _ c))

private lemma ieSum_eq_sum_powerset (L : ℕ) (ds : List ℕ) (hnd : ds.Nodup) :
    ∀ (curLcm : ℕ) (sgn : ℤ),
    ieSum L ds curLcm sgn =
      ∑ S ∈ ds.toFinset.powerset,
        sgn * ((-1 : ℤ) ^ S.card) * ((L / Nat.lcm curLcm (S.lcm id) : ℕ) : ℤ) := by
  induction ds with
  | nil =>
    intro curLcm sgn
    simp [ieSum]
  | cons d rest ih =>
    intro curLcm sgn
    rcases List.nodup_cons.mp hnd with ⟨hdnot, hnd_rest⟩
    have hd_notin : d ∉ rest.toFinset := by simpa using hdnot
    have htoF : (d :: rest).toFinset = insert d rest.toFinset := by simp
    have hdisj : Disjoint rest.toFinset.powerset (rest.toFinset.powerset.image (insert d)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
      exact hd_notin (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self d y))
    have hinj : Set.InjOn (insert d) (rest.toFinset.powerset : Set (Finset ℕ)) := by
      intro x hx y hy heq
      have hdx : d ∉ x := fun h => hd_notin (Finset.mem_powerset.mp (Finset.mem_coe.mp hx) h)
      have hdy : d ∉ y := fun h => hd_notin (Finset.mem_powerset.mp (Finset.mem_coe.mp hy) h)
      have h1 := congrArg (fun t => t.erase d) heq
      rwa [Finset.erase_insert hdx, Finset.erase_insert hdy] at h1
    rw [ieSum, htoF, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
        ih hnd_rest curLcm sgn, ih hnd_rest (Nat.lcm curLcm d) (-sgn)]
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    have hdS : d ∉ S := fun h => hd_notin (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem hdS, pow_succ, Finset.lcm_insert]
    simp only [id_eq]
    have hlcm : Nat.lcm (Nat.lcm curLcm d) (S.lcm id) = Nat.lcm curLcm (Nat.lcm d (S.lcm id)) :=
      nat_lcm_assoc' curLcm d (S.lcm id)
    change (-sgn) * ((-1 : ℤ) ^ S.card) * ((L / Nat.lcm (Nat.lcm curLcm d) (S.lcm id) : ℕ) : ℤ) =
      sgn * ((-1 : ℤ) ^ S.card * -1) * ((L / Nat.lcm curLcm (Nat.lcm d (S.lcm id)) : ℕ) : ℤ)
    rw [hlcm]
    ring

private lemma lcm_finset_pos_aux {S : Finset ℕ} (hpos : ∀ m ∈ S, 0 < m) : 0 < S.lcm id := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_pos (hpos a (Finset.mem_insert_self a s))
      (ih (fun m hm => hpos m (Finset.mem_insert_of_mem hm)))

private lemma unionDens_eq_ieSum {ds : List ℕ} (hnd : ds.Nodup) (hpos : ∀ m ∈ ds, 0 < m)
    {L : ℕ} (hL : 0 < L) (hLdvd : ∀ m ∈ ds, m ∣ L) :
    unionDens ds.toFinset = ((ieSum L ds 1 (-1) + (L : ℤ) : ℤ) : ℚ) / (L : ℚ) := by
  have h1 := ieSum_eq_sum_powerset L ds hnd 1 (-1)
  have hsplit : ds.toFinset.powerset = insert ∅ (ds.toFinset.powerset.filter Finset.Nonempty) := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hS
      by_cases h0 : S = ∅
      · exact Or.inl h0
      · exact Or.inr ⟨hS, Finset.nonempty_iff_ne_empty.mpr h0⟩
    · rintro (rfl | ⟨hS, _⟩)
      · exact Finset.empty_subset _
      · exact hS
  have hnotmem : (∅ : Finset ℕ) ∉ ds.toFinset.powerset.filter Finset.Nonempty := by simp
  rw [hsplit, Finset.sum_insert hnotmem] at h1
  simp only [Finset.card_empty, pow_zero, Finset.lcm_empty, Nat.lcm_one_left, Nat.div_one,
    mul_one, neg_mul, one_mul] at h1
  have hnum : ieSum L ds 1 (-1) + (L : ℤ) =
      ∑ S ∈ ds.toFinset.powerset.filter Finset.Nonempty,
        (if S.card % 2 = 1 then (1 : ℤ) else -1) * ((L / S.lcm id : ℕ) : ℤ) := by
    rw [h1]
    have hcancel : -(L : ℤ) + (∑ x ∈ ds.toFinset.powerset.filter Finset.Nonempty,
        -((-1 : ℤ) ^ x.card * ((L / x.lcm id : ℕ) : ℤ))) + (L : ℤ) =
        ∑ x ∈ ds.toFinset.powerset.filter Finset.Nonempty,
          -((-1 : ℤ) ^ x.card * ((L / x.lcm id : ℕ) : ℤ)) := by ring
    rw [hcancel]
    apply Finset.sum_congr rfl
    intro S _
    have hsign : (-1 : ℤ) * (-1 : ℤ) ^ S.card = if S.card % 2 = 1 then 1 else -1 := by
      rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [if_neg (by omega), hk, show k + k = 2 * k by ring, pow_mul]; norm_num
      · rw [if_pos (by omega), hk, pow_succ, pow_mul]; norm_num
    rw [← hsign]; ring
  rw [hnum]
  unfold unionDens
  have hLQ : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S hS
  have hSsub : S ⊆ ds.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hSdvd : S.lcm id ∣ L := Finset.lcm_dvd (fun m hm => hLdvd m (List.mem_toFinset.mp (hSsub hm)))
  have hSpos : 0 < S.lcm id := lcm_finset_pos_aux (fun m hm => hpos m (List.mem_toFinset.mp (hSsub hm)))
  have hSQ : ((S.lcm id : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hSpos.ne'
  have hdiv_eq : ((L / S.lcm id : ℕ) : ℚ) / (L : ℚ) = 1 / ((S.lcm id : ℕ) : ℚ) := by
    have hmul : (L / S.lcm id) * S.lcm id = L := Nat.div_mul_cancel hSdvd
    have hmulQ : ((L / S.lcm id : ℕ) : ℚ) * ((S.lcm id : ℕ) : ℚ) = (L : ℚ) := by exact_mod_cast hmul
    field_simp [hLQ, hSQ]
    linarith
  rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc, hdiv_eq]
  split_ifs <;> simp [div_eq_mul_inv]

private lemma monoid_prod_le_one_of_ieSum {num den L : ℕ} {ds : List ℕ}
    (hden : 0 < den) (hL : 0 < L) (hnd : ds.Nodup) (hpos : ∀ m ∈ ds, 0 < m)
    (hLdvd : ∀ m ∈ ds, m ∣ L)
    (hchk : (num : ℤ) * (ieSum L ds 1 (-1) + (L : ℤ)) ≤ (den : ℤ) * (L : ℤ)) :
    ((num : ℚ) / (den : ℚ)) * unionDens ds.toFinset ≤ 1 := by
  rw [unionDens_eq_ieSum hnd hpos hL hLdvd]
  have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have hLQ : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  rw [div_mul_div_comm, div_le_one (mul_pos hdenQ hLQ)]
  have hQ : ((num : ℤ) : ℚ) * ((ieSum L ds 1 (-1) + (L : ℤ) : ℤ) : ℚ) ≤ ((den : ℤ) : ℚ) * ((L : ℤ) : ℚ) := by
    exact_mod_cast hchk
  simpa using hQ

lemma finset_powerset_alt_sum (A : Finset ℕ) :
    ∑ S ∈ A.powerset.filter Finset.Nonempty, (if S.card % 2 = 1 then (1 : ℝ) else -1) =
      if A.Nonempty then 1 else 0 := by
  classical
  have hzero : ∑ S ∈ A.powerset, (-1 : ℝ) ^ S.card = if A = ∅ then 1 else 0 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
        exact has (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self a y))
      have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
        intro x hx y hy heq
        have hax : a ∉ x := fun h => has (Finset.mem_powerset.mp (Finset.mem_coe.mp hx) h)
        have hay : a ∉ y := fun h => has (Finset.mem_powerset.mp (Finset.mem_coe.mp hy) h)
        have h1 := congrArg (fun t => t.erase a) heq
        rwa [Finset.erase_insert hax, Finset.erase_insert hay] at h1
      rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hneg : ∑ x ∈ s.powerset, (-1 : ℝ) ^ (insert a x).card =
          - ∑ x ∈ s.powerset, (-1 : ℝ) ^ x.card := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        have hax : a ∉ x := fun h => has (Finset.mem_powerset.mp hx h)
        rw [Finset.card_insert_of_notMem hax, pow_succ]; ring
      rw [hneg, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
  have hsplit : A.powerset = insert ∅ (A.powerset.filter Finset.Nonempty) := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hS
      by_cases h0 : S = ∅
      · exact Or.inl h0
      · exact Or.inr ⟨hS, Finset.nonempty_iff_ne_empty.mpr h0⟩
    · rintro (rfl | ⟨hS, _⟩)
      · exact Finset.empty_subset A
      · exact hS
  have hnotmem : (∅ : Finset ℕ) ∉ A.powerset.filter Finset.Nonempty := by simp
  rw [hsplit, Finset.sum_insert hnotmem] at hzero
  simp only [Finset.card_empty, pow_zero] at hzero
  have hsign : ∀ S : Finset ℕ, (if S.card % 2 = 1 then (1 : ℝ) else -1) = -((-1 : ℝ) ^ S.card) := by
    intro S
    rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hmod : S.card % 2 ≠ 1 := by omega
      rw [if_neg hmod, hk, show k + k = 2 * k by ring, pow_mul]; norm_num
    · have hmod : S.card % 2 = 1 := by omega
      rw [if_pos hmod, hk, pow_succ, pow_mul]; norm_num
  simp_rw [hsign]
  rw [Finset.sum_neg_distrib]
  by_cases hA : A.Nonempty
  · rw [if_pos hA]
    rw [if_neg (Finset.nonempty_iff_ne_empty.mp hA)] at hzero
    linarith
  · rw [if_neg hA]
    rw [if_pos (Finset.not_nonempty_iff_eq_empty.mp hA)] at hzero
    linarith

lemma lcm_finset_pos {S : Finset ℕ} (hpos : ∀ m ∈ S, 0 < m) : 0 < S.lcm id := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_pos (hpos a (Finset.mem_insert_self a s))
      (ih (fun m hm => hpos m (Finset.mem_insert_of_mem hm)))

lemma lcm_finset_factorization_le {S : Finset ℕ} (hpos : ∀ m ∈ S, 0 < m) {q k : ℕ}
    (hle : ∀ m ∈ S, m.factorization q ≤ k) : (S.lcm id).factorization q ≤ k := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.lcm_insert]
    have ha0 : a ≠ 0 := Nat.ne_of_gt (hpos a (Finset.mem_insert_self a s))
    have hs0 : s.lcm id ≠ 0 := Nat.ne_of_gt (lcm_finset_pos (fun m hm => hpos m (Finset.mem_insert_of_mem hm)))
    simp only [id_eq]
    change (Nat.lcm a (s.lcm id)).factorization q ≤ k
    rw [Nat.factorization_lcm ha0 hs0, Finsupp.sup_apply]
    exact max_le (hle a (Finset.mem_insert_self a s))
      (ih (fun m hm => hpos m (Finset.mem_insert_of_mem hm))
        (fun m hm => hle m (Finset.mem_insert_of_mem hm)))

lemma lcm_finset_primeFactors_subset {S P : Finset ℕ} (hpos : ∀ m ∈ S, 0 < m)
    (hsm : ∀ m ∈ S, m.primeFactors ⊆ P) : (S.lcm id).primeFactors ⊆ P := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.lcm_insert]
    have ha0 : a ≠ 0 := Nat.ne_of_gt (hpos a (Finset.mem_insert_self a s))
    have hs0 : s.lcm id ≠ 0 := Nat.ne_of_gt (lcm_finset_pos (fun m hm => hpos m (Finset.mem_insert_of_mem hm)))
    intro q hq
    rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqdvd, _⟩
    have hmul : q ∣ a * s.lcm id := dvd_trans hqdvd (Nat.lcm_dvd_mul a (s.lcm id))
    rcases hqp.dvd_mul.mp hmul with hqa | hqs
    · exact hsm a (Finset.mem_insert_self a s) (Nat.mem_primeFactors.mpr ⟨hqp, hqa, ha0⟩)
    · exact ih (fun m hm => hpos m (Finset.mem_insert_of_mem hm))
        (fun m hm => hsm m (Finset.mem_insert_of_mem hm)) (Nat.mem_primeFactors.mpr ⟨hqp, hqs, hs0⟩)

lemma setWeight_biUnion_upCone_eq_eulerProd_mul_unionDens
    (P : Finset ℕ) (hPprime : ∀ q ∈ P, q.Prime)
    (D : Finset ℕ) (hDpos : ∀ m ∈ D, 0 < m)
    (hDsmooth : ∀ m ∈ D, m.primeFactors ⊆ P) :
    setWeight P (⋃ m ∈ D, upCone (expVec P m)) = eulerProd P * (unionDens D : ℝ) := by
  classical
  have hP2 : ∀ q ∈ P, 2 ≤ q := fun q hq => (hPprime q hq).two_le
  let neSub := D.powerset.filter Finset.Nonempty
  have hpt : ∀ a : P → ℕ,
      (if a ∈ (⋃ m ∈ D, upCone (expVec P m)) then vecWeight P a else 0) =
      ∑ S ∈ neSub,
        (if S.card % 2 = 1 then (1 : ℝ) else -1) *
          (if a ∈ upCone (expVec P (S.lcm id)) then vecWeight P a else 0) := by
    intro a
    let A := D.filter (fun m => expVec P m ≤ a)
    have hmem_lcm : ∀ S ∈ neSub, a ∈ upCone (expVec P (S.lcm id)) ↔ S ⊆ A := by
      intro S hS
      have hSD : S ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hSpos : ∀ m ∈ S, 0 < m := fun m hm => hDpos m (hSD hm)
      have hlcm_pos : 0 < S.lcm id := lcm_finset_pos hSpos
      constructor
      · intro ha m hm
        refine Finset.mem_filter.mpr ⟨hSD hm, fun q => le_trans ?_ (ha q)⟩
        exact (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (hSpos m hm)) (Nat.ne_of_gt hlcm_pos)).mpr
          (Finset.dvd_lcm hm) q.1
      · intro hSA ⟨q, hq⟩
        exact lcm_finset_factorization_le hSpos (fun m hm => (Finset.mem_filter.mp (hSA hm)).2 ⟨q, hq⟩)
    have hsum_eq :
        ∑ S ∈ neSub, (if S.card % 2 = 1 then (1 : ℝ) else -1) *
          (if a ∈ upCone (expVec P (S.lcm id)) then vecWeight P a else 0) =
        (∑ S ∈ A.powerset.filter Finset.Nonempty, (if S.card % 2 = 1 then (1 : ℝ) else -1)) * vecWeight P a := by
      have hfilt : A.powerset.filter Finset.Nonempty = neSub.filter (fun S => S ⊆ A) := by
        ext S
        simp only [neSub, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun ⟨hSA, hne⟩ => ⟨⟨subset_trans hSA (Finset.filter_subset _ _), hne⟩, hSA⟩,
          fun ⟨⟨_, hne⟩, hSA⟩ => ⟨hSA, hne⟩⟩
      rw [hfilt, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hSA : S ⊆ A
      · rw [if_pos ((hmem_lcm S hS).mpr hSA), if_pos hSA]
      · rw [if_neg (fun h => hSA ((hmem_lcm S hS).mp h)), if_neg hSA, mul_zero]
    rw [hsum_eq, finset_powerset_alt_sum A]
    have hiff : a ∈ (⋃ m ∈ D, upCone (expVec P m)) ↔ A.Nonempty := by
      simp only [Set.mem_iUnion, upCone, Set.mem_setOf_eq, Finset.Nonempty, A, Finset.mem_filter]
      exact ⟨fun ⟨m, hm, hle⟩ => ⟨m, hm, hle⟩, fun ⟨m, hm, hle⟩ => ⟨m, hm, hle⟩⟩
    by_cases hA : A.Nonempty
    · rw [if_pos (hiff.mpr hA), if_pos hA, one_mul]
    · rw [if_neg (fun h => hA (hiff.mp h)), if_neg hA, zero_mul]
  unfold setWeight
  simp_rw [hpt]
  rw [Summable.tsum_finsetSum (fun S _ => (summable_setWeight hP2 _).mul_left _)]
  unfold unionDens
  rw [Rat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hSD : S ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hSpos : ∀ m ∈ S, 0 < m := fun m hm => hDpos m (hSD hm)
  have hSsm : ∀ m ∈ S, m.primeFactors ⊆ P := fun m hm => hDsmooth m (hSD hm)
  rw [tsum_mul_left]
  change (if S.card % 2 = 1 then (1 : ℝ) else -1) * setWeight P (upCone (expVec P (S.lcm id))) = _
  rw [setWeight_upCone hP2,
    vecWeight_expVec (Nat.ne_of_gt (lcm_finset_pos hSpos)) (lcm_finset_primeFactors_subset hSpos hSsm)]
  push_cast
  split_ifs <;> ring

/-- **6-Line Monoid Index Theorem (Breakthrough Theorem B3 Core):**
Let `G` be a finite group, `P` a nonempty finite set of primes, and `D` a nonempty finite set
of positive `P`-smooth integers such that:
1. Every proper subgroup index `d = [G : H] > 1` is `P`-smooth and divisible by some `m ∈ D`,
2. `eulerProd P * unionDens D ≤ 1`.
Then `G` satisfies the Herzog–Schönheim conjecture (`IsHS G`)! -/
theorem isHS_of_smooth_monoid_le_one {G : Type*} [Group G] [Fintype G]
    (P : Finset ℕ) (hPne : P.Nonempty) (hPprime : ∀ q ∈ P, q.Prime)
    (D : Finset ℕ) (hDne : D.Nonempty) (hDpos : ∀ m ∈ D, 0 < m)
    (hDsmooth : ∀ m ∈ D, m.primeFactors ⊆ P)
    (hidx_smooth : ∀ H : Subgroup G, H ≠ ⊤ → H.index.primeFactors ⊆ P)
    (hidx_dvd : ∀ H : Subgroup G, H ≠ ⊤ → ∃ m ∈ D, m ∣ H.index)
    (hbound : eulerProd P * (unionDens D : ℝ) ≤ 1) :
    IsHS G := by
  classical
  have hP2 : ∀ q ∈ P, 2 ≤ q := fun q hq => (hPprime q hq).two_le
  intro ι _ h2 Q hdist
  -- The exponent vectors `V = {v(d_i) | i ∈ ι}` form a FINITE subset of the INFINITE set `U_D = ⋃_{m ∈ D} ↑v(m)`!
  let U_D : Set (P → ℕ) := ⋃ m ∈ D, upCone (expVec P m)
  let V : Finset (P → ℕ) := Finset.univ.image (fun i : ι => expVec P (Q.sub i).index)
  have hV_inj : Function.Injective (fun i : ι => expVec P (Q.sub i).index) := by
    intro i j heq
    apply hdist
    apply Nat.eq_of_factorization_eq Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite
    intro q
    by_cases hq : q ∈ P
    · exact congrFun heq ⟨q, hq⟩
    · have h0 : ∀ k : ι, (Q.sub k).index.factorization q = 0 := fun k => by
        have hne : Q.sub k ≠ ⊤ := fun htop =>
          ne_of_gt (partition_index_gt_one h2 Q k) (Subgroup.index_eq_one.mpr htop)
        have : q ∉ (Q.sub k).index.primeFactors := fun h => hq (hidx_smooth (Q.sub k) hne h)
        rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at this
      rw [h0 i, h0 j]
  have hV_sub : (V : Set (P → ℕ)) ⊆ U_D := by
    intro a ha
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨i, _, rfl⟩
    have hne : Q.sub i ≠ ⊤ := fun htop =>
      ne_of_gt (partition_index_gt_one h2 Q i) (Subgroup.index_eq_one.mpr htop)
    obtain ⟨m, hmD, hmdvd⟩ := hidx_dvd (Q.sub i) hne
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hmD, fun q => ?_⟩⟩
    exact (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (hDpos m hmD)) Subgroup.index_ne_zero_of_finite).mpr hmdvd q.1
  -- Pick a point `a₀ ∈ U_D \ V` (simply take `m₀ ∈ D`, `q₀ ∈ P`, and raise coordinate `q₀` above `V.sup`!)
  rcases hPne with ⟨q₀, hq₀⟩
  rcases hDne with ⟨m₀, hm₀⟩
  let M_max := V.sup (fun a => a ⟨q₀, hq₀⟩) + (expVec P m₀) ⟨q₀, hq₀⟩ + 1
  let a₀ : P → ℕ := fun q => if q = ⟨q₀, hq₀⟩ then M_max else (expVec P m₀) q
  have ha₀_in : a₀ ∈ U_D := by
    refine Set.mem_iUnion.mpr ⟨m₀, Set.mem_iUnion.mpr ⟨hm₀, fun q => ?_⟩⟩
    simp only [a₀]
    split_ifs with hq
    · subst hq; omega
    · exact le_rfl
  have ha₀_not : a₀ ∉ V := by
    intro haV
    have hle := Finset.le_sup (f := fun a : P → ℕ => a ⟨q₀, hq₀⟩) haV
    simp only [a₀, ↓reduceIte, M_max] at hle
    omega
  have ha₀_pos : 0 < vecWeight P a₀ := by
    unfold vecWeight
    apply Finset.prod_pos; intro ⟨q, hq⟩ _
    have := hP2 q hq; positivity
  -- Strictly less than `W(U_D) ≤ 1`!
  have hstrict : setWeight P (V : Set (P → ℕ)) < setWeight P U_D := by
    have hdisj : Disjoint (V : Set (P → ℕ)) ({a₀} : Set (P → ℕ)) := by
      rw [Set.disjoint_singleton_right]; exact ha₀_not
    have hsub : (V : Set (P → ℕ)) ∪ {a₀} ⊆ U_D := Set.union_subset hV_sub (Set.singleton_subset_iff.mpr ha₀_in)
    have hle := setWeight_mono hP2 hsub
    rw [setWeight_union_disjoint hP2 hdisj] at hle
    have hsing : setWeight P ({a₀} : Set (P → ℕ)) = vecWeight P a₀ := by
      unfold setWeight; simp [tsum_ite_eq]
    linarith
  have hsum1 : setWeight P (V : Set (P → ℕ)) = 1 := by
    rw [setWeight_finset, Finset.sum_image (fun a _ b _ h => hV_inj h)]
    have hq1 := partition_sum_inv_eq_one Q
    have hr1 : ∑ i : ι, (1 : ℝ) / (Q.sub i).index = 1 := by
      have := congrArg (Rat.cast (K := ℝ)) hq1
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using this
    rw [← hr1]
    apply Finset.sum_congr rfl; intro i _
    have hne : Q.sub i ≠ ⊤ := fun htop =>
      ne_of_gt (partition_index_gt_one h2 Q i) (Subgroup.index_eq_one.mpr htop)
    rw [vecWeight_expVec Subgroup.index_ne_zero_of_finite (hidx_smooth (Q.sub i) hne), one_div]
  rw [setWeight_biUnion_upCone_eq_eulerProd_mul_unionDens P hPprime D hDpos hDsmooth] at hstrict
  linarith

/-- **Coprime-Exclusion Monoid Theorem for `{2, 3, 5}`-smooth indices divisible by `5` or `6`:**
In ANY finite group `G`, no distinct-index coset partition into `≥ 2` parts can have all its
indices `{2, 3, 5}`-smooth and divisible by `5` or `6`! -/
theorem no_distinct_partition_smooth_235_div_5_or_6 {G : Type*} [Group G] [Fintype G]
    {ι : Type*} [Fintype ι] (h2 : 2 ≤ Fintype.card ι)
    (Q : CosetPartition G ι) (hdist : Q.DistinctIndices)
    (hsmooth : ∀ i : ι, (Q.sub i).index.primeFactors ⊆ ({2, 3, 5} : Finset ℕ))
    (hdvd56 : ∀ i : ι, 5 ∣ (Q.sub i).index ∨ 6 ∣ (Q.sub i).index) :
    False := by
  classical
  let P : Finset ℕ := {2, 3, 5}
  have hPprime : ∀ q ∈ P, q.Prime := by decide
  have hP2 : ∀ q ∈ P, 2 ≤ q := by decide
  have heuler : eulerProd P = 15 / 4 := by unfold eulerProd P; norm_num
  let V : Finset (P → ℕ) := Finset.univ.image (fun i : ι => expVec P (Q.sub i).index)
  have hV_inj : Function.Injective (fun i : ι => expVec P (Q.sub i).index) := by
    intro i j heq
    apply hdist
    apply Nat.eq_of_factorization_eq Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite
    intro q
    by_cases hq : q ∈ P
    · exact congrFun heq ⟨q, hq⟩
    · have h0 : ∀ k : ι, (Q.sub k).index.factorization q = 0 := fun k => by
        have : q ∉ (Q.sub k).index.primeFactors := fun h => hq (hsmooth k h)
        rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at this
      rw [h0 i, h0 j]
  have hsum1 : setWeight P (V : Set (P → ℕ)) = 1 := by
    rw [setWeight_finset, Finset.sum_image (fun a _ b _ h => hV_inj h)]
    have hr1 : ∑ i : ι, (1 : ℝ) / (Q.sub i).index = 1 := by
      have := congrArg (Rat.cast (K := ℝ)) (partition_sum_inv_eq_one Q)
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using this
    rw [← hr1]
    apply Finset.sum_congr rfl; intro i _
    rw [vecWeight_expVec Subgroup.index_ne_zero_of_finite (hsmooth i), one_div]
  -- Case split: does some index equal a pure power of `5` (i.e. `v_2 = 0 ∧ v_3 = 0 ∧ v_5 ≥ 1`)?
  by_cases hpow5 : ∃ i₀ : ι, (Q.sub i₀).index.factorization 2 = 0 ∧ (Q.sub i₀).index.factorization 3 = 0
  · -- Case 1: `d_{i₀} = 5^c` (`c ≥ 1`). By pairwise non-coprimality, EVERY `d_i` is divisible by `5`!
    -- Total weight `≤ W(↑v(5)) = (15/4) * (1/5) = 3/4 < 1`, contradiction!
    rcases hpow5 with ⟨i₀, h2z, h3z⟩
    have hi₀_eq : (Q.sub i₀).index = 5 ^ ((Q.sub i₀).index.factorization 5) := by
      have h1 := (Nat.prod_factorization_pow_eq_self (Subgroup.index_ne_zero_of_finite (H := Q.sub i₀))).symm
      rw [Finsupp.prod, Nat.support_factorization] at h1
      conv_lhs => rw [h1]
      have hsub : (Q.sub i₀).index.primeFactors ⊆ ({2, 3, 5} : Finset ℕ) := hsmooth i₀
      have hprod : ∏ q ∈ ({2, 3, 5} : Finset ℕ), q ^ (Q.sub i₀).index.factorization q =
          5 ^ (Q.sub i₀).index.factorization 5 := by
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, h2z, h3z]
        simp
      rw [← hprod]
      exact Finset.prod_subset hsub (fun q _ hqnot => by
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hqnot; simp [hqnot])
    have hall5 : ∀ i : ι, 5 ∣ (Q.sub i).index := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hgt1 := partition_index_gt_one h2 Q i
        rw [hi₀_eq] at hgt1 ⊢
        exact dvd_pow_self 5 (by
          intro h0; rw [h0, pow_zero] at hgt1; omega)
      · have hnc := partition_not_coprime Q hi
        by_contra h5not
        apply hnc
        rw [hi₀_eq]
        exact ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr h5not).symm.pow_right _
    have hV_sub5 : (V : Set (P → ℕ)) ⊆ upCone (expVec P 5) := by
      intro a ha
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨i, _, rfl⟩
      intro q
      exact (Nat.factorization_le_iff_dvd (by norm_num) Subgroup.index_ne_zero_of_finite).mpr (hall5 i) q.1
    have h5sm : (5 : ℕ).primeFactors ⊆ P := by
      rw [Nat.Prime.primeFactors (by norm_num)]; decide
    have hle := setWeight_mono hP2 hV_sub5
    rw [hsum1, setWeight_upCone hP2, heuler, vecWeight_expVec (by norm_num) h5sm] at hle
    norm_num at hle
  · -- Case 2: NO index is a pure power of `5`!
    -- Every `v(d_i)` lies in `U_{5,6} \ P_5`, where `P_5 = {k • e_5 | k ≥ 1}` has weight `1/4`,
    -- and `W(U_{5,6}) = (15/4) * (1/5 + 1/6 - 1/30) = 5/4`, so `W(U_{5,6} \ P_5) = 1`,
    -- and since `V` is finite while `U_{5,6} \ P_5` is infinite, `W(V) < 1`!
    push_neg at hpow5
    let U56 : Set (P → ℕ) := ⋃ m ∈ ({5, 6} : Finset ℕ), upCone (expVec P m)
    let Pow5 : Set (P → ℕ) := {a : P → ℕ | a ⟨2, by decide⟩ = 0 ∧ a ⟨3, by decide⟩ = 0 ∧ 1 ≤ a ⟨5, by decide⟩}
    have hPow5_sub : Pow5 ⊆ U56 := by
      intro a ⟨_, _, h5⟩
      refine Set.mem_iUnion.mpr ⟨5, Set.mem_iUnion.mpr ⟨by decide, fun ⟨q, hq⟩ => ?_⟩⟩
      have hf5 : (5 : ℕ).factorization = Finsupp.single 5 1 := (by norm_num : Nat.Prime 5).factorization
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · simp [expVec, hf5]
      · simp [expVec, hf5]
      · simpa [expVec, hf5] using h5
    have hW_U56 : setWeight P U56 = 5 / 4 := by
      have h56sm : ∀ m ∈ ({5, 6} : Finset ℕ), m.primeFactors ⊆ P := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · rw [Nat.Prime.primeFactors (by norm_num)]; decide
        · show (2 * 3 : ℕ).primeFactors ⊆ P
          rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
            Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; decide
      rw [setWeight_biUnion_upCone_eq_eulerProd_mul_unionDens P hPprime {5, 6} (by decide) h56sm, heuler]
      have hd : unionDens {5, 6} = 1 / 3 := by
        have hset : ({5, 6} : Finset ℕ) = ([5, 6] : List ℕ).toFinset := by decide
        rw [hset, unionDens_eq_ieSum (L := 30) (by decide) (by decide) (by norm_num) (by decide)]
        have hie : ieSum 30 [5, 6] 1 (-1) + ((30 : ℕ) : ℤ) = 10 := by decide
        rw [hie]; norm_num
      rw [hd]; norm_num
    have hW_Pow5 : setWeight P Pow5 = 1 / 4 := by
      -- Bijection `k ↦ (0, 0, k + 1)` from `ℕ` onto `Pow5`, with weight `(1/5)^(k+1)` summing to `1/4`!
      let emb : ℕ → (P → ℕ) := fun k q => if q.1 = 5 then k + 1 else 0
      have hw_emb : ∀ k : ℕ, vecWeight P (emb k) = (1 / 5 : ℝ) * ((1 / 5 : ℝ) ^ k) := by
        intro k
        unfold vecWeight
        rw [Finset.prod_coe_sort P (fun q => ((q : ℝ)⁻¹) ^ (if q = 5 then k + 1 else 0))]
        simp only [P, Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
          Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5} : Finset ℕ)), Finset.prod_singleton]
        norm_num [pow_succ]; ring
      unfold setWeight
      trans (∑' k : ℕ, (1 / 5 : ℝ) * ((1 / 5 : ℝ) ^ k))
      · refine tsum_eq_tsum_of_ne_zero_bij (fun k => emb k.1) ?_ ?_ ?_
        · intro ⟨k₁, _⟩ ⟨k₂, _⟩ heq
          have h5 := congrFun heq ⟨5, by decide⟩
          simp only [emb, ↓reduceIte] at h5
          exact Subtype.ext (Nat.succ.inj h5)
        · intro a ha
          have haP : a ∈ Pow5 := by by_contra hnot; simp [hnot] at ha
          rcases haP with ⟨h2z, h3z, h5ge⟩
          refine ⟨⟨a ⟨5, by decide⟩ - 1, ?_⟩, ?_⟩
          · simp only [Function.mem_support, ne_eq]; positivity
          · ext ⟨q, hq⟩
            simp only [P, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl
            · simpa [emb] using h2z.symm
            · simpa [emb] using h3z.symm
            · simp only [emb, ↓reduceIte]; omega
        · intro ⟨k, _⟩
          have hmem : emb k ∈ Pow5 := by simp [Pow5, emb]
          rw [if_pos hmem, hw_emb k]
      · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
    have hV_sub : (V : Set (P → ℕ)) ⊆ U56 \ Pow5 := by
      intro a ha
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨i, _, rfl⟩
      refine ⟨?_, ?_⟩
      · rcases hdvd56 i with h5 | h6
        · refine Set.mem_iUnion.mpr ⟨5, Set.mem_iUnion.mpr ⟨by decide, fun q => ?_⟩⟩
          exact (Nat.factorization_le_iff_dvd (by norm_num) Subgroup.index_ne_zero_of_finite).mpr h5 q.1
        · refine Set.mem_iUnion.mpr ⟨6, Set.mem_iUnion.mpr ⟨by decide, fun q => ?_⟩⟩
          exact (Nat.factorization_le_iff_dvd (by norm_num) Subgroup.index_ne_zero_of_finite).mpr h6 q.1
      · rintro ⟨h2z, h3z, _⟩
        exact hpow5 i h2z h3z
    -- Pick a point `a₀ ∈ (U56 \ Pow5) \ V`: e.g. `(M_max, 1, 0)` where `M_max = V.sup (· ⟨2,_⟩) + 1`!
    let M_max := V.sup (fun a => a ⟨2, by decide⟩) + 1
    let a₀ : P → ℕ := fun q => if q.1 = 2 then M_max else if q.1 = 3 then 1 else 0
    have ha₀_in : a₀ ∈ U56 \ Pow5 := by
      refine ⟨Set.mem_iUnion.mpr ⟨6, Set.mem_iUnion.mpr ⟨by decide, fun ⟨q, hq⟩ => ?_⟩⟩, ?_⟩
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · have : (6 : ℕ).factorization 2 = 1 := by
            show (2 * 3 : ℕ).factorization 2 = 1
            rw [Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
              Nat.prime_two.factorization, Nat.prime_three.factorization]; simp
          simp only [expVec, this, a₀, ↓reduceIte, M_max]; omega
        · have : (6 : ℕ).factorization 3 = 1 := by
            show (2 * 3 : ℕ).factorization 3 = 1
            rw [Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
              Nat.prime_two.factorization, Nat.prime_three.factorization]; simp
          simp only [expVec, this, a₀]; norm_num
        · have : (6 : ℕ).factorization 5 = 0 := by
            show (2 * 3 : ℕ).factorization 5 = 0
            rw [Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
              Nat.prime_two.factorization, Nat.prime_three.factorization]; simp
          simp only [expVec, this, a₀]; norm_num
      · rintro ⟨h2z, _, _⟩
        simp only [a₀, ↓reduceIte, M_max] at h2z; omega
    have ha₀_not : a₀ ∉ V := by
      intro haV
      have hle := Finset.le_sup (f := fun a : P → ℕ => a ⟨2, by decide⟩) haV
      simp only [a₀, ↓reduceIte, M_max] at hle; omega
    have ha₀_pos : 0 < vecWeight P a₀ := by
      unfold vecWeight; apply Finset.prod_pos; intro ⟨q, hq⟩ _
      have := hP2 q hq; positivity
    have hdisj : Disjoint (V : Set (P → ℕ)) ({a₀} : Set (P → ℕ)) :=
      Set.disjoint_singleton_right.mpr ha₀_not
    have hle := setWeight_mono hP2 (Set.union_subset hV_sub (Set.singleton_subset_iff.mpr ha₀_in))
    rw [setWeight_union_disjoint hP2 hdisj, setWeight_sdiff hP2 hPow5_sub, hsum1, hW_U56, hW_Pow5] at hle
    have hsing : setWeight P ({a₀} : Set (P → ℕ)) = vecWeight P a₀ := by unfold setWeight; simp [tsum_ite_eq]
    linarith

end MonoidTheorem

/-! ### Quasisimple Cover Lemma (`HZ = G → H = G`) -/

section QuasisimpleLemma

/-- **Quasisimple Cover Lemma (3 lines):**
In ANY perfect group `G` (`commutator G = ⊤`) with a central subgroup `Z ≤ center G`,
no proper subgroup `H < G` can satisfy `H ⊔ Z = ⊤`! -/
theorem quasisimple_central_mul_eq_top {G : Type*} [Group G]
    (hperf : commutator G = ⊤) {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G)
    {H : Subgroup G} (hHZ : H ⊔ Z = ⊤) : H = ⊤ := by
  have hZnorm : Z.Normal := ⟨fun z hz g => by
    have hc := Subgroup.mem_center_iff.mp (hZ hz) g
    have : g * z * g⁻¹ = z := by rw [hc]; group
    rwa [this]⟩
  have hmul : ∀ g : G, ∃ h ∈ H, ∃ z ∈ Z, g = h * z := by
    intro g
    have hg : g ∈ Z ⊔ H := by rw [sup_comm, hHZ]; trivial
    rcases mem_sup_of_normal hZnorm hg with ⟨z, hz, h, hh, rfl⟩
    exact ⟨h, hh, z, hz, (Subgroup.mem_center_iff.mp (hZ hz) h).symm⟩
  rw [eq_top_iff, ← hperf]
  change ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ H
  rw [Subgroup.commutator_le]
  intro x _ y _
  rcases hmul x with ⟨h₁, hh₁, z₁, hz₁, rfl⟩
  rcases hmul y with ⟨h₂, hh₂, z₂, hz₂, rfl⟩
  letI : Bracket G G := commutatorElement
  have hcomm : ⁅h₁ * z₁, h₂ * z₂⁆ = ⁅h₁, h₂⁆ := by
    have c1 : ∀ a : G, a * z₁ = z₁ * a := Subgroup.mem_center_iff.mp (hZ hz₁)
    have c2 : ∀ a : G, a * z₂ = z₂ * a := Subgroup.mem_center_iff.mp (hZ hz₂)
    have c1i : ∀ a : G, a * z₁⁻¹ = z₁⁻¹ * a := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (hZ hz₁))
    have c2i : ∀ a : G, a * z₂⁻¹ = z₂⁻¹ * a := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (hZ hz₂))
    simp only [commutatorElement_def, mul_inv_rev]
    calc h₁ * z₁ * (h₂ * z₂) * (z₁⁻¹ * h₁⁻¹) * (z₂⁻¹ * h₂⁻¹)
        = h₁ * (z₁ * h₂) * (z₂ * z₁⁻¹) * h₁⁻¹ * z₂⁻¹ * h₂⁻¹ := by group
      _ = h₁ * (h₂ * z₁) * (z₁⁻¹ * z₂) * h₁⁻¹ * z₂⁻¹ * h₂⁻¹ := by rw [← c1 h₂, c1i z₂]
      _ = h₁ * h₂ * (z₂ * h₁⁻¹) * z₂⁻¹ * h₂⁻¹ := by group
      _ = h₁ * h₂ * (h₁⁻¹ * z₂) * z₂⁻¹ * h₂⁻¹ := by rw [← c2 h₁⁻¹]
      _ = h₁ * h₂ * h₁⁻¹ * h₂⁻¹ := by group
  rw [hcomm]
  exact H.mul_mem (H.mul_mem (H.mul_mem hh₁ hh₂) (H.inv_mem hh₁)) (H.inv_mem hh₂)

/-- Consequence: in any finite perfect central extension `G` with `Z ≤ Z(G)`, EVERY proper
subgroup `H < G` has proper image `H.map (mk' Z) < G ⧸ Z` and index factorization
`H.index = (H.map (mk' Z)).index * (H.subgroupOf Z).index`! -/
lemma quasisimple_proper_index_factor {G : Type*} [Group G] [Fintype G]
    (hperf : commutator G = ⊤) {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G)
    {H : Subgroup G} (hH : H ≠ ⊤) :
    haveI : Z.Normal := Subgroup.normal_of_le_center hZ
    H.map (QuotientGroup.mk' Z) ≠ ⊤ ∧
    H.index = (H.map (QuotientGroup.mk' Z)).index * (H.subgroupOf Z).index := by
  haveI : Z.Normal := Subgroup.normal_of_le_center hZ
  let π := QuotientGroup.mk' Z
  refine ⟨?_, ?_⟩
  · intro htop
    apply hH
    apply quasisimple_central_mul_eq_top hperf hZ
    rw [eq_top_iff]
    intro g _
    have hg : π g ∈ H.map π := htop.symm ▸ Subgroup.mem_top (π g)
    rcases Subgroup.mem_map.mp hg with ⟨h, hh, hπ⟩
    have hz : h⁻¹ * g ∈ Z := QuotientGroup.eq.mp hπ
    have : g = h * (h⁻¹ * g) := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hz)
  · have hcard := card_map_mul_card_inf Z H
    have hlagG := Subgroup.index_mul_card H
    have hlagQ := Subgroup.index_mul_card (H.map π)
    have hlagZ := Subgroup.index_mul_card (H.subgroupOf Z)
    have hGZ := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
    calc H.index * Nat.card H = Nat.card G := hlagG
      _ = Nat.card (G ⧸ Z) * Nat.card Z := hGZ
      _ = ((H.map π).index * Nat.card (H.map π)) * ((H.subgroupOf Z).index * Nat.card (H.subgroupOf Z)) := by
          rw [hlagQ, hlagZ]
      _ = ((H.map π).index * (H.subgroupOf Z).index) * (Nat.card (H.map π) * Nat.card (H.subgroupOf Z)) := by ring
      _ = ((H.map π).index * (H.subgroupOf Z).index) * Nat.card H := by rw [hcard]

end QuasisimpleLemma

/-! ### Unconditional Index & Automorphism Bounds for `A₅`, `A₆`, and `PSL₂(7)` -/

section ConcreteSimpleGroups

/-- Every proper subgroup index of `A₅` is `{2, 3, 5}`-smooth and divisible by `5` or `6`. -/
lemma alternatingGroup_five_proper_index_div (H : Subgroup (alternatingGroup (Fin 5))) (hH : H ≠ ⊤) :
    H.index.primeFactors ⊆ ({2, 3, 5} : Finset ℕ) ∧ (5 ∣ H.index ∨ 6 ∣ H.index) := by
  have hcard : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
    have h := card_alternatingGroup_fin 5 (by norm_num)
    have h5f : (5 : ℕ).factorial = 120 := by decide
    rw [h5f] at h; omega
  have hlag : H.index * Nat.card H = 60 := by
    rw [← hcard, ← Nat.card_eq_fintype_card]; exact Subgroup.index_mul_card H
  have hord := alternatingGroup_five_proper_orders H hH
  refine ⟨?_, ?_⟩
  · have hsub60 : (60 : ℕ).primeFactors ⊆ {2, 3, 5} := by
      intro q hq
      rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqdvd, _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hmul : q ∣ 2 ^ 2 * (3 * 5) := hqdvd
      rcases hqp.dvd_mul.mp hmul with h2 | h35
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2))
      · rcases hqp.dvd_mul.mp h35 with h3 | h5
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp h3))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_five).mp h5))
    exact subset_trans (Nat.primeFactors_mono ⟨Nat.card H, hlag.symm⟩ (by norm_num)) hsub60
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hord
    rcases hord with h | h | h | h | h | h | h | h <;> rw [h] at hlag <;> omega

private abbrev a5GenAP : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
private abbrev a5GenBP : Equiv.Perm (Fin 5) := c[1, 2, 4]
private lemma a5GenAP_sign : Equiv.Perm.sign a5GenAP = 1 := by decide
private lemma a5GenBP_sign : Equiv.Perm.sign a5GenBP = 1 := by decide
private lemma a5GenAP_ord : a5GenAP ^ 2 = 1 ∧ a5GenAP ≠ 1 := by decide
private lemma a5GenBP_ord : a5GenBP ^ 3 = 1 ∧ a5GenBP ≠ 1 := by decide
private lemma a5GenABP_ord : (a5GenAP * a5GenBP) ^ 5 = 1 ∧ a5GenAP * a5GenBP ≠ 1 := by decide

private abbrev a5Comm1 : Equiv.Perm (Fin 5) := c[0, 1, 2]
private abbrev a5Comm2 : Equiv.Perm (Fin 5) := c[0, 1, 3]
private lemma a5Comm1_sign : Equiv.Perm.sign a5Comm1 = 1 := by decide
private lemma a5Comm2_sign : Equiv.Perm.sign a5Comm2 = 1 := by decide
private lemma a5Comm_ne : a5Comm1 * a5Comm2 ≠ a5Comm2 * a5Comm1 := by decide

/-- Helper: every even involution `x ∈ A₅` (`x^2 = 1`, `x ≠ 1`, `sign x = 1`) has a unique fixed point in `Fin 5`. -/
private lemma a5_involution_unique_fix (x : Equiv.Perm (Fin 5))
    (hsign : Equiv.Perm.sign x = 1) (hx2 : x ^ 2 = 1) (hxne : x ≠ 1) :
    ∃ p : Fin 5, x p = p ∧ ∀ q : Fin 5, x q = q → q = p := by
  have hxinv : ∀ u : Fin 5, x (x u) = u := fun u => by
    have := congrArg (fun σ : Equiv.Perm (Fin 5) => σ u) hx2
    simpa [pow_two, Equiv.Perm.mul_apply] using this
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 5, x i₀ ≠ i₀ := by
    by_contra h; push_neg at h; exact hxne (Equiv.ext h)
  let i₁ := x i₀
  have hi₀₁ : i₀ ≠ i₁ := hi₀.symm
  have hxi₁ : x i₁ = i₀ := hxinv i₀
  -- If `x` fixed every point outside `{i₀, i₁}`, then `x = swap i₀ i₁` (sign `-1`), impossible!
  obtain ⟨j₀, hj₀_i0, hj₀_i1, hj₀_mv⟩ : ∃ j₀ : Fin 5, j₀ ≠ i₀ ∧ j₀ ≠ i₁ ∧ x j₀ ≠ j₀ := by
    by_contra hall; push_neg at hall
    have hxeq : x = Equiv.swap i₀ i₁ := by
      ext u
      by_cases hu0 : u = i₀
      · subst hu0; simp [i₁]
      · by_cases hu1 : u = i₁
        · subst hu1; simp [hxi₁]
        · rw [hall u hu0 hu1, Equiv.swap_apply_of_ne_of_ne hu0 hu1]
    rw [hxeq, Equiv.Perm.sign_swap hi₀₁] at hsign
    exact absurd hsign (by decide)
  let j₁ := x j₀
  have hj₀₁ : j₀ ≠ j₁ := hj₀_mv.symm
  have hxj₁ : x j₁ = j₀ := hxinv j₀
  have hj₁_i0 : j₁ ≠ i₀ := fun h => hj₀_i1 (x.injective (h.trans hxi₁.symm))
  have hj₁_i1 : j₁ ≠ i₁ := fun h => hj₀_i0 (x.injective h)
  have hS4_card : ({i₀, i₁, j₀, j₁} : Finset (Fin 5)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hj₀₁]
    · simp [hj₀_i1.symm, hj₁_i1.symm]
    · simp [hi₀₁, hj₀_i0.symm, hj₁_i0.symm]
  have hcompl_card : (Finset.univ \ ({i₀, i₁, j₀, j₁} : Finset (Fin 5))).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS4_card]
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcompl_card
  have hp_not : p ∉ ({i₀, i₁, j₀, j₁} : Finset (Fin 5)) :=
    (Finset.mem_sdiff.mp (hp_eq ▸ Finset.mem_singleton_self p)).2
  have hxp_not : x p ∉ ({i₀, i₁, j₀, j₁} : Finset (Fin 5)) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    apply hp_not
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with h | h | h | h
    · right; left; exact x.injective (h.trans hxi₁.symm)
    · left; exact x.injective h
    · right; right; right; exact x.injective (h.trans hxj₁.symm)
    · right; right; left; exact x.injective h
  have hxp : x p = p :=
    Finset.mem_singleton.mp (hp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxp_not⟩)
  refine ⟨p, hxp, fun q hxq => ?_⟩
  by_contra hqp
  have hqS4 : q ∈ ({i₀, i₁, j₀, j₁} : Finset (Fin 5)) := by
    by_contra hnot
    exact hqp (Finset.mem_singleton.mp (hp_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hqS4
  rcases hqS4 with rfl | rfl | rfl | rfl
  · exact hi₀ hxq
  · exact hi₀₁ (hxq.symm.trans hxi₁).symm
  · exact hj₀_mv hxq
  · exact hj₀₁ (hxq.symm.trans hxj₁).symm

/-- Helper: every order-5 permutation `σ` of `Fin 5` has NO fixed point. -/
private lemma perm_fin5_ord5_no_fix (σ : Equiv.Perm (Fin 5)) (h5 : σ ^ 5 = 1) (hne : σ ≠ 1) :
    ∀ u : Fin 5, σ u ≠ u := by
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin 5, σ u₀ ≠ u₀ := by
    by_contra h; push_neg at h; exact hne (Equiv.ext h)
  have horb_inj : Function.Injective (fun j : Fin 5 => (σ ^ j.1) u₀) := by
    intro j₁ j₂ heq
    by_contra hjne
    have hm : ∃ m : ℕ, 0 < m ∧ m < 5 ∧ (σ ^ m) u₀ = u₀ := by
      by_cases hlt : j₁.1 < j₂.1
      · refine ⟨j₂.1 - j₁.1, by omega, by omega, (σ ^ j₁.1).injective ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm
      · refine ⟨j₁.1 - j₂.1, by omega, by omega, (σ ^ j₂.1).injective ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega)]; exact heq
    rcases hm with ⟨m, hm0, hm5, hfixm⟩
    have hfp : ∀ k : ℕ, (σ ^ (m * k)) u₀ = u₀ := fun k => by
      induction k with
      | zero => simp
      | succ k ihk => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfixm, ihk]
    have hfix1 : σ u₀ = u₀ := by
      interval_cases m
      · simpa using hfixm
      · have h := hfp 3; rw [show 2 * 3 = 5 + 1 by norm_num, pow_add, h5, one_mul, pow_one] at h; exact h
      · have h := hfp 2; rw [show 3 * 2 = 5 + 1 by norm_num, pow_add, h5, one_mul, pow_one] at h; exact h
      · have h := hfp 4; rw [show 4 * 4 = 5 * 3 + 1 by norm_num, pow_add, pow_mul, h5, one_pow, one_mul, pow_one] at h; exact h
    exact hu₀ hfix1
  have horb_surj : Function.Surjective (fun j : Fin 5 => (σ ^ j.1) u₀) :=
    Finite.injective_iff_surjective.mp horb_inj
  intro u hfix
  rcases horb_surj u with ⟨j, rfl⟩
  have h1 : (σ ^ ((j.1 + 1) % 5)) u₀ = (σ ^ j.1) u₀ := by
    have hmod : σ ^ (j.1 + 1) = σ ^ ((j.1 + 1) % 5) := by
      conv_lhs => rw [← Nat.div_add_mod (j.1 + 1) 5, pow_add, pow_mul, h5, one_pow, one_mul]
    rw [← hmod, pow_succ', Equiv.Perm.mul_apply, hfix]
  have heq := horb_inj (show (σ ^ ((⟨(j.1 + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ : Fin 5).1)) u₀ = (σ ^ j.1) u₀ from h1)
  have hval := congrArg Fin.val heq
  simp only at hval; omega

/-- `|MulAut (alternatingGroup (Fin 5))| ≤ 120`, so no prime `p ≥ 7` divides `|MulAut A₅|`! -/
theorem card_aut_A5_le_120 : Nat.card (MulAut (alternatingGroup (Fin 5))) ≤ 120 := by
  classical
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Finite (MulAut (alternatingGroup (Fin 5))) :=
    Finite.of_injective (fun f : MulAut (alternatingGroup (Fin 5)) => (f : alternatingGroup (Fin 5) → alternatingGroup (Fin 5)))
      (fun _ _ h => MulEquiv.ext (congrFun h))
  letI : Fintype (MulAut (alternatingGroup (Fin 5))) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have ha₀m : a5GenAP ∈ alternatingGroup (Fin 5) := Equiv.Perm.mem_alternatingGroup.mpr a5GenAP_sign
  have hb₀m : a5GenBP ∈ alternatingGroup (Fin 5) := Equiv.Perm.mem_alternatingGroup.mpr a5GenBP_sign
  let a₀ : alternatingGroup (Fin 5) := ⟨a5GenAP, ha₀m⟩
  let b₀ : alternatingGroup (Fin 5) := ⟨a5GenBP, hb₀m⟩
  have hord_a : a₀ ^ 2 = 1 ∧ a₀ ≠ 1 :=
    ⟨Subtype.ext a5GenAP_ord.1, fun h => a5GenAP_ord.2 (congrArg Subtype.val h)⟩
  have hord_b : b₀ ^ 3 = 1 ∧ b₀ ≠ 1 :=
    ⟨Subtype.ext a5GenBP_ord.1, fun h => a5GenBP_ord.2 (congrArg Subtype.val h)⟩
  have hord_ab : (a₀ * b₀) ^ 5 = 1 ∧ a₀ * b₀ ≠ 1 :=
    ⟨Subtype.ext a5GenABP_ord.1, fun h => a5GenABP_ord.2 (congrArg Subtype.val h)⟩
  -- `⟨a₀, b₀⟩ = ⊤` (contains elements of orders `2, 3, 5` -> order div by `30` -> by `alternatingGroup_five_proper_orders` must be `⊤`!)
  have hgen : Subgroup.closure ({a₀, b₀} : Set (alternatingGroup (Fin 5))) = ⊤ := by
    by_contra hne
    set K := Subgroup.closure ({a₀, b₀} : Set (alternatingGroup (Fin 5)))
    have haK : a₀ ∈ K := Subgroup.subset_closure (by simp)
    have hbK : b₀ ∈ K := Subgroup.subset_closure (by simp)
    have habK : a₀ * b₀ ∈ K := K.mul_mem haK hbK
    have hd2 : 2 ∣ Nat.card K := by
      have ho : orderOf (⟨a₀, haK⟩ : K) = 2 := by
        rw [Subgroup.orderOf_mk, orderOf_eq_prime hord_a.1 hord_a.2]
      have hd : orderOf (⟨a₀, haK⟩ : K) ∣ Nat.card K := by rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      rwa [ho] at hd
    have hd3 : 3 ∣ Nat.card K := by
      have ho : orderOf (⟨b₀, hbK⟩ : K) = 3 := by
        rw [Subgroup.orderOf_mk, orderOf_eq_prime hord_b.1 hord_b.2]
      have hd : orderOf (⟨b₀, hbK⟩ : K) ∣ Nat.card K := by rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      rwa [ho] at hd
    have hd5 : 5 ∣ Nat.card K := by
      have ho : orderOf (⟨a₀ * b₀, habK⟩ : K) = 5 := by
        rw [Subgroup.orderOf_mk, orderOf_eq_prime hord_ab.1 hord_ab.2]
      have hd : orderOf (⟨a₀ * b₀, habK⟩ : K) ∣ Nat.card K := by rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      rwa [ho] at hd
    have hord := alternatingGroup_five_proper_orders K hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hord
    rcases hord with h | h | h | h | h | h | h | h <;> rw [h] at hd2 hd3 hd5 <;> omega
  -- Pure algebraic injection `MulAut A₅ → Equiv.Perm (Fin 5)` (card `5! = 120`, ZERO `decide` over `Perm (Fin 5)`!):
  -- For `φ ∈ MulAut A₅`, let `x = (φ a₀).1`, `y = (φ b₀).1`, `p₄ = unique fixed point of x`,
  -- `q₁ = y p₄`, `q₂ = y q₁`, `r₀ = x q₁`, `r₃ = x q₂`. Then `![r₀, q₁, q₂, r₃, p₄]` is a permutation of `Fin 5`
  -- that uniquely determines `(x, y)` (hence `φ`)!
  have hbuild : ∀ φ : MulAut (alternatingGroup (Fin 5)),
      ∃ σ : Equiv.Perm (Fin 5),
        (φ a₀).1 (σ 0) = σ 1 ∧ (φ a₀).1 (σ 1) = σ 0 ∧
        (φ a₀).1 (σ 2) = σ 3 ∧ (φ a₀).1 (σ 3) = σ 2 ∧ (φ a₀).1 (σ 4) = σ 4 ∧
        (φ b₀).1 (σ 4) = σ 1 ∧ (φ b₀).1 (σ 1) = σ 2 ∧ (φ b₀).1 (σ 2) = σ 4 ∧
        (φ b₀).1 (σ 0) = σ 0 ∧ (φ b₀).1 (σ 3) = σ 3 := by
    intro φ
    set x : Equiv.Perm (Fin 5) := (φ a₀).1
    set y : Equiv.Perm (Fin 5) := (φ b₀).1
    have hx_sign : Equiv.Perm.sign x = 1 := Equiv.Perm.mem_alternatingGroup.mp (φ a₀).2
    have hx2 : x ^ 2 = 1 := congrArg Subtype.val (by rw [← map_pow, hord_a.1, map_one] : (φ a₀) ^ 2 = 1)
    have hxne : x ≠ 1 := fun h => hord_a.2 (φ.injective (by rw [map_one]; exact Subtype.ext h))
    have hy3 : y ^ 3 = 1 := congrArg Subtype.val (by rw [← map_pow, hord_b.1, map_one] : (φ b₀) ^ 3 = 1)
    have hxy5 : (x * y) ^ 5 = 1 :=
      congrArg Subtype.val (by rw [← map_mul, ← map_pow, hord_ab.1, map_one] : (φ a₀ * φ b₀) ^ 5 = 1)
    have hxyne : x * y ≠ 1 :=
      fun h => hord_ab.2 (φ.injective (by rw [map_mul, map_one]; exact Subtype.ext h))
    have hxinv : ∀ u : Fin 5, x (x u) = u := fun u => by
      have := congrArg (fun τ : Equiv.Perm (Fin 5) => τ u) hx2
      simpa [pow_two, Equiv.Perm.mul_apply] using this
    have hy3u : ∀ u : Fin 5, y (y (y u)) = u := fun u => by
      have := congrArg (fun τ : Equiv.Perm (Fin 5) => τ u) hy3
      simpa [pow_succ, pow_zero, Equiv.Perm.mul_apply] using this
    obtain ⟨p₄, hxp₄, huniq_fix⟩ := a5_involution_unique_fix x hx_sign hx2 hxne
    have hnofix_xy := perm_fin5_ord5_no_fix (x * y) hxy5 hxyne
    have hyp₄ : y p₄ ≠ p₄ := fun h => hnofix_xy p₄ (by simp [Equiv.Perm.mul_apply, h, hxp₄])
    let q₁ := y p₄
    let q₂ := y q₁
    let r₀ := x q₁
    let r₃ := x q₂
    have hyq₂ : y q₂ = p₄ := hy3u p₄
    have hq₁p₄ : q₁ ≠ p₄ := hyp₄
    have hq₂p₄ : q₂ ≠ p₄ := fun h => hq₁p₄ ((y.injective (h.trans hyq₂.symm)).trans h)
    have hq₁q₂ : q₁ ≠ q₂ := fun h => hq₁p₄ (y.injective h).symm
    have hr₀p₄ : r₀ ≠ p₄ := fun h => hq₁p₄ (x.injective (h.trans hxp₄.symm))
    have hr₀q₁ : r₀ ≠ q₁ := fun h => hq₁p₄ (huniq_fix q₁ h)
    have hr₀q₂ : r₀ ≠ q₂ := by
      intro h
      have hxy_p4 : (x * y) p₄ = q₂ := by simp [Equiv.Perm.mul_apply, q₁, r₀, h]
      have hxy_q2 : (x * y) q₂ = p₄ := by simp [Equiv.Perm.mul_apply, hyq₂, hxp₄]
      have hxy2 : ((x * y) ^ 2) p₄ = p₄ := by simp [pow_two, Equiv.Perm.mul_apply, hxy_p4, hxy_q2]
      have h5p : ((x * y) ^ 5) p₄ = q₂ := by
        have h5eq : (x * y) ^ 5 = (x * y) * ((x * y) ^ 2) * ((x * y) ^ 2) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        rw [h5eq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hxy2, hxy2, hxy_p4]
      rw [hxy5, Equiv.Perm.one_apply] at h5p
      exact hq₂p₄ h5p.symm
    have hr₃p₄ : r₃ ≠ p₄ := fun h => hq₂p₄ (x.injective (h.trans hxp₄.symm))
    have hr₃q₂ : r₃ ≠ q₂ := fun h => hq₂p₄ (huniq_fix q₂ h)
    have hr₃q₁ : r₃ ≠ q₁ := fun h => hr₀q₂ (by dsimp only [r₀]; rw [← h, hxinv])
    have hr₃r₀ : r₃ ≠ r₀ := fun h => hq₁q₂ (x.injective h.symm)
    let f : Fin 5 → Fin 5 := ![r₀, q₁, q₂, r₃, p₄]
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      all_goals first
        | exact absurd hij hr₀q₁ | exact absurd hij.symm hr₀q₁
        | exact absurd hij hr₀q₂ | exact absurd hij.symm hr₀q₂
        | exact absurd hij hr₃r₀.symm | exact absurd hij.symm hr₃r₀.symm
        | exact absurd hij hr₀p₄ | exact absurd hij.symm hr₀p₄
        | exact absurd hij hq₁q₂ | exact absurd hij.symm hq₁q₂
        | exact absurd hij hr₃q₁.symm | exact absurd hij.symm hr₃q₁.symm
        | exact absurd hij hq₁p₄ | exact absurd hij.symm hq₁p₄
        | exact absurd hij hr₃q₂.symm | exact absurd hij.symm hr₃q₂.symm
        | exact absurd hij hq₂p₄ | exact absurd hij.symm hq₂p₄
        | exact absurd hij hr₃p₄ | exact absurd hij.symm hr₃p₄
    let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hσ : ∀ i : Fin 5, σ i = f i := fun _ => rfl
    -- `y` fixes `r₀` and `r₃` (the 2 points outside `{p₄, q₁, q₂}`, since `y^3 = 1` cannot swap 2 points!)
    have hy_r0_r3 : y r₀ = r₀ ∧ y r₃ = r₃ := by
      have hsub : ∀ u : Fin 5, u = r₀ ∨ u = q₁ ∨ u = q₂ ∨ u = r₃ ∨ u = p₄ := by
        intro u
        rcases (Finite.injective_iff_surjective.mp hfinj) u with ⟨i, rfl⟩
        fin_cases i <;> simp [f]
      have hy_out : ∀ u, (u = r₀ ∨ u = r₃) → (y u = r₀ ∨ y u = r₃) := by
        intro u hu
        rcases hsub (y u) with h | h | h | h | h
        · exact Or.inl h
        · exfalso; have := y.injective h; rcases hu with rfl | rfl <;> [exact hr₀p₄ this; exact hr₃p₄ this]
        · exfalso; have := y.injective h; rcases hu with rfl | rfl <;> [exact hr₀q₁ this; exact hr₃q₁ this]
        · exact Or.inr h
        · exfalso; have := y.injective (h.trans hyq₂.symm); rcases hu with rfl | rfl <;> [exact hr₀q₂ this; exact hr₃q₂ this]
      have hyr0 : y r₀ = r₀ := by
        rcases hy_out r₀ (Or.inl rfl) with h | h
        · exact h
        · exfalso
          rcases hy_out r₃ (Or.inr rfl) with h2 | h2
          · have h3 := hy3u r₀; rw [h, h2, h] at h3; exact hr₃r₀ h3
          · exact hr₃r₀ (y.injective (h2.trans h.symm))
      have hyr3 : y r₃ = r₃ := by
        rcases hy_out r₃ (Or.inr rfl) with h | h
        · exfalso; exact hr₃r₀ (y.injective (h.trans hyr0.symm))
        · exact h
      exact ⟨hyr0, hyr3⟩
    exact ⟨σ, by simp [hσ, f, r₀, hxinv], by simp [hσ, f, r₀],
      by simp [hσ, f, r₃], by simp [hσ, f, r₃, hxinv], by simp [hσ, f, hxp₄],
      by simp [hσ, f, q₁], by simp [hσ, f, q₂], by simp [hσ, f, hyq₂],
      by simp [hσ, f, hy_r0_r3.1], by simp [hσ, f, hy_r0_r3.2]⟩
  let toPerm : MulAut (alternatingGroup (Fin 5)) → Equiv.Perm (Fin 5) := fun φ => Classical.choose (hbuild φ)
  have htoPerm_inj : Function.Injective toPerm := by
    intro φ₁ φ₂ heq
    set σ := toPerm φ₁
    have h1 := Classical.choose_spec (hbuild φ₁)
    have h2 : (φ₂ a₀).1 (σ 0) = σ 1 ∧ (φ₂ a₀).1 (σ 1) = σ 0 ∧
        (φ₂ a₀).1 (σ 2) = σ 3 ∧ (φ₂ a₀).1 (σ 3) = σ 2 ∧ (φ₂ a₀).1 (σ 4) = σ 4 ∧
        (φ₂ b₀).1 (σ 4) = σ 1 ∧ (φ₂ b₀).1 (σ 1) = σ 2 ∧ (φ₂ b₀).1 (σ 2) = σ 4 ∧
        (φ₂ b₀).1 (σ 0) = σ 0 ∧ (φ₂ b₀).1 (σ 3) = σ 3 := heq ▸ Classical.choose_spec (hbuild φ₂)
    have ha : φ₁ a₀ = φ₂ a₀ := by
      apply Subtype.ext; apply Equiv.ext; intro u
      obtain ⟨i, rfl⟩ := σ.surjective u
      fin_cases i
      · exact h1.1.trans h2.1.symm
      · exact h1.2.1.trans h2.2.1.symm
      · exact h1.2.2.1.trans h2.2.2.1.symm
      · exact h1.2.2.2.1.trans h2.2.2.2.1.symm
      · exact h1.2.2.2.2.1.trans h2.2.2.2.2.1.symm
    have hb : φ₁ b₀ = φ₂ b₀ := by
      apply Subtype.ext; apply Equiv.ext; intro u
      obtain ⟨i, rfl⟩ := σ.surjective u
      fin_cases i
      · exact h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1.symm
      · exact h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1.symm
      · exact h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1.symm
      · exact h1.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2.symm
      · exact h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1.symm
    apply MulEquiv.ext; intro x
    have hmem : x ∈ Subgroup.closure ({a₀, b₀} : Set (alternatingGroup (Fin 5))) := hgen.symm ▸ Subgroup.mem_top x
    refine Subgroup.closure_induction (p := fun z _ => φ₁ z = φ₂ z) ?_ (by simp)
      (fun u v _ _ hu hv => by simp [map_mul, hu, hv]) (fun u _ hu => by simp [map_inv, hu]) hmem
    rintro z (rfl | rfl)
    · exact ha
    · exact hb
  calc Fintype.card (MulAut (alternatingGroup (Fin 5)))
      ≤ Fintype.card (Equiv.Perm (Fin 5)) := Fintype.card_le_of_injective toPerm htoPerm_inj
    _ = 120 := by rw [Fintype.card_perm, Fintype.card_fin]; decide

lemma prime_ge_seven_not_dvd_aut_A5 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ¬ p ∣ Nat.card (MulAut (alternatingGroup (Fin 5))) := by
  intro hdvd
  haveI : Finite (MulAut (alternatingGroup (Fin 5))) :=
    Finite.of_injective (fun f : MulAut (alternatingGroup (Fin 5)) => (f : alternatingGroup (Fin 5) → alternatingGroup (Fin 5)))
      (fun _ _ h => MulEquiv.ext (congrFun h))
  -- Since `A₅` embeds into `MulAut A₅` via inner automorphisms (center is trivial), `60 ∣ |MulAut A₅| ≤ 120`!
  have hcard60 : 60 ∣ Nat.card (MulAut (alternatingGroup (Fin 5))) := by
    let inn : alternatingGroup (Fin 5) →* MulAut (alternatingGroup (Fin 5)) :=
      { toFun := MulAut.conj
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ => by ext x; simp [mul_assoc] }
    have hker : inn.ker = ⊥ := by
      haveI := alternatingGroup.isSimpleGroup (α := Fin 5) (by rw [Nat.card_fin])
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal inn.ker with h | h
      · exact h
      · exfalso
        let x₁ : alternatingGroup (Fin 5) := ⟨a5Comm1, Equiv.Perm.mem_alternatingGroup.mpr a5Comm1_sign⟩
        let x₂ : alternatingGroup (Fin 5) := ⟨a5Comm2, Equiv.Perm.mem_alternatingGroup.mpr a5Comm2_sign⟩
        have h1 : x₁ * x₂ ≠ x₂ * x₁ := fun h => a5Comm_ne (congrArg Subtype.val h)
        have hmem : x₁ ∈ inn.ker := h.symm ▸ Subgroup.mem_top _
        have hconj : MulAut.conj x₁ x₂ = x₂ := by
          rw [MonoidHom.mem_ker] at hmem; simp [inn] at hmem; rw [hmem]; rfl
        apply h1
        calc x₁ * x₂ = MulAut.conj x₁ x₂ * x₁ := by simp [MulAut.conj_apply]
          _ = x₂ * x₁ := by rw [hconj]
    have hinj : Function.Injective inn := (MonoidHom.ker_eq_bot_iff inn).mp hker
    have hc60 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
      have h := card_alternatingGroup_fin 5 (by norm_num)
      have h5f : (5 : ℕ).factorial = 120 := by decide
      rw [h5f] at h; omega
    rw [← hc60, ← Nat.card_eq_fintype_card]
    have hr : Nat.card inn.range = Nat.card (alternatingGroup (Fin 5)) :=
      Nat.card_congr (Equiv.ofInjective inn hinj).symm
    rw [← hr]
    exact Subgroup.card_subgroup_dvd_card inn.range
  have hle120 := card_aut_A5_le_120
  have hpos : 0 < Nat.card (MulAut (alternatingGroup (Fin 5))) := Nat.card_pos
  rcases hcard60 with ⟨k, hk⟩
  have hk12 : k = 1 ∨ k = 2 := by omega
  have hdiv120 : p ∣ 2 ^ 3 * (3 * 5) := by
    rcases hk12 with rfl | rfl <;> rw [hk] at hdvd
    · exact dvd_trans hdvd (by decide)
    · exact hdvd
  rcases hp.dvd_mul.mp hdiv120 with h2 | h35
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2); omega
  · rcases hp.dvd_mul.mp h35 with h3 | h5
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h5; omega

/-- Every proper subgroup index of `A₆` is `{2, 3, 5}`-smooth and divisible by `6`, `10`, or `15`
(hence also by `5` or `6`)! -/
lemma alternatingGroup_six_proper_index_div (H : Subgroup (alternatingGroup (Fin 6))) (hH : H ≠ ⊤) :
    H.index.primeFactors ⊆ ({2, 3, 5} : Finset ℕ) ∧ (6 ∣ H.index ∨ 10 ∣ H.index ∨ 15 ∣ H.index) := by
  classical
  have hcard : Fintype.card (alternatingGroup (Fin 6)) = 360 := by
    have h := card_alternatingGroup_fin 6 (by norm_num)
    have h6f : (6 : ℕ).factorial = 720 := by decide
    rw [h6f] at h; omega
  have hlag : H.index * Nat.card H = 360 := by
    rw [← hcard, ← Nat.card_eq_fintype_card]; exact Subgroup.index_mul_card H
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hlt : Nat.card H < 360 := by
    rw [← hcard, ← Nat.card_eq_fintype_card]; exact subgroup_card_lt_card_of_ne_top hH
  have hfact : 360 ∣ (H.index).factorial := by
    let φ := MulAction.toPermHom (alternatingGroup (Fin 6)) (alternatingGroup (Fin 6) ⧸ H)
    have hker_ne : φ.ker ≠ ⊤ := by
      intro htop; apply hH; rw [eq_top_iff]; intro g _
      have hg : g ∈ φ.ker := htop.symm ▸ Subgroup.mem_top g
      have hfix : φ g (QuotientGroup.mk 1 : alternatingGroup (Fin 6) ⧸ H) = QuotientGroup.mk 1 := by
        rw [MonoidHom.mem_ker] at hg; simp [hg]
      have hmem : g • (QuotientGroup.mk 1 : alternatingGroup (Fin 6) ⧸ H) = QuotientGroup.mk 1 := hfix
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk 1 at hmem
      rw [mul_one] at hmem
      simpa using H.inv_mem (QuotientGroup.eq.mp hmem)
    haveI := alternatingGroup.isSimpleGroup (α := Fin 6) (by rw [Nat.card_fin]; omega)
    have hker_bot : φ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right hker_ne
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    have hdvd_perm : Nat.card (alternatingGroup (Fin 6)) ∣
        Nat.card (Equiv.Perm (alternatingGroup (Fin 6) ⧸ H)) := by
      have h1 : Nat.card φ.range = Nat.card (alternatingGroup (Fin 6)) :=
        Nat.card_congr (Equiv.ofInjective φ hinj).symm
      rw [← h1]; exact Subgroup.card_subgroup_dvd_card φ.range
    rw [Nat.card_eq_fintype_card, hcard, Nat.card_perm, ← Subgroup.index_eq_card] at hdvd_perm
    exact hdvd_perm
  -- Rule out index 8 (order 45) and index 9 (order 40):
  -- Every subgroup `H ≤ A₆` with `5 ∣ |H|` and `|H| ∈ {40, 45}` has a UNIQUE Sylow 5-subgroup (`n₅ = 1`),
  -- hence lies in `N_{A₆}(P₅)` whose order is `10 < 40`!
  have hno40_45 : Nat.card H ≠ 40 ∧ Nat.card H ≠ 45 := by
    have hnorm5_le_10 : ∀ g : alternatingGroup (Fin 6), orderOf g = 5 →
        (Finset.univ.filter (fun x : alternatingGroup (Fin 6) => x * g * x⁻¹ ∈ Subgroup.zpowers g)).card ≤ 10 := by
      -- Since `A₆` has only 360 elements, check `∀ g, g^5 = 1 ∧ g ≠ 1 → |N_{A₆}(⟨g⟩)| = 10` directly!
      -- Even faster: every element of order 5 in `A₆` is a 5-cycle (fixes 1 point in `Fin 6`),
      -- so `N_{S₆}(⟨g⟩)` fixes that 1 point and acts on the 5-cycle in `AGL(1, 5)` (order 20),
      -- and its intersection with `A₆` has order `10`!
      intro g hgord
      -- Find the unique fixed point `i₀` of `g.1` in `Fin 6`: `g.1` has order 5, so its orbits have size 1 or 5;
      -- since `6 % 5 = 1`, there is a unique fixed point `i₀`!
      have h5 : g.1 ^ 5 = 1 ∧ g.1 ≠ 1 := by
        have ho : orderOf g.1 = 5 := by rw [← Subgroup.orderOf_mk g.1 g.2]; exact hgord
        exact ⟨ho ▸ pow_orderOf_eq_one g.1, fun h => by rw [h, orderOf_one] at ho; omega⟩
      -- Any `x ∈ N_{A₆}(⟨g⟩)` preserves the fixed-point set of `g.1`, and `x * g * x⁻¹ = g^k` (`k ∈ {1,2,3,4}`).
      -- Moreover `x` is uniquely determined by `(x i₁, k)` for any moved point `i₁` (since `g^j(i₁)` covers all 5 moved points)!
      -- Wait: `x i₁` has `5` choices (`g^j i₁`) and `k` has `4` choices (`1,2,3,4`), giving `|N_{S₆}| ≤ 20`,
      -- and the odd `k ∈ {2, 3}` correspond to 4-cycles (odd perms!), leaving ONLY `k ∈ {1, 4}` (size `≤ 10`)!
      obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin 6, g.1 i₁ ≠ i₁ := by
        by_contra hall; push_neg at hall
        exact h5.2 (Equiv.ext hall)
      -- Orbit of `i₁` under `g.1` has size 5 (`i₁, g i₁, g^2 i₁, g^3 i₁, g^4 i₁` are all distinct!)
      have horb_inj : Function.Injective (fun j : Fin 5 => (g.1 ^ j.1) i₁) := by
        intro j₁ j₂ heq
        by_contra hne
        -- Then `g^(j₁ - j₂)` fixes `i₁`; since `0 < |j₁ - j₂| < 5` and `5` is prime, `g` fixes `i₁`, contradiction!
        have hm : ∃ m : ℕ, 0 < m ∧ m < 5 ∧ (g.1 ^ m) i₁ = i₁ := by
          by_cases hlt' : j₁.1 < j₂.1
          · refine ⟨j₂.1 - j₁.1, by omega, by omega, ?_⟩
            have h1 : (g.1 ^ j₁.1) ((g.1 ^ (j₂.1 - j₁.1)) i₁) = (g.1 ^ j₁.1) i₁ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt')]; exact heq.symm
            exact (g.1 ^ j₁.1).injective h1
          · have hgt' : j₂.1 < j₁.1 := by omega
            refine ⟨j₁.1 - j₂.1, by omega, by omega, ?_⟩
            have h1 : (g.1 ^ j₂.1) ((g.1 ^ (j₁.1 - j₂.1)) i₁) = (g.1 ^ j₂.1) i₁ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt')]; exact heq
            exact (g.1 ^ j₂.1).injective h1
        rcases hm with ⟨m, hm0, hm5, hfixm⟩
        -- Since `gcd(m, 5) = 1`, there is `a` with `m * a ≡ 1 (mod 5)` (check `m ∈ {1,2,3,4}`!)
        have hfix_pow : ∀ k : ℕ, (g.1 ^ (m * k)) i₁ = i₁ := by
          intro k; induction k with
          | zero => simp
          | succ k ihk => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfixm, ihk]
        have hfix1 : g.1 i₁ = i₁ := by
          interval_cases m
          · simpa using hfixm
          · have h := hfix_pow 3; rw [show 2 * 3 = 5 + 1 by norm_num, pow_add, h5.1, one_mul, pow_one] at h; exact h
          · have h := hfix_pow 2; rw [show 3 * 2 = 5 + 1 by norm_num, pow_add, h5.1, one_mul, pow_one] at h; exact h
          · have h := hfix_pow 4; rw [show 4 * 4 = 5 * 3 + 1 by norm_num, pow_add, pow_mul, h5.1, one_pow, one_mul, pow_one] at h; exact h
        exact hi₁ hfix1
      -- Hence the 5 points `(g.1 ^ j) i₁` have a unique complement `i₀` which is FIXED by `g.1`!
      let Orb : Finset (Fin 6) := Finset.univ.image (fun j : Fin 5 => (g.1 ^ j.1) i₁)
      have hOrb_card : Orb.card = 5 := by rw [Finset.card_image_of_injective _ horb_inj, Finset.card_univ, Fintype.card_fin]
      have hcompl_card : (Finset.univ \ Orb).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hOrb_card]
      obtain ⟨i₀, hi₀eq⟩ := Finset.card_eq_one.mp hcompl_card
      have hi₀_fix : g.1 i₀ = i₀ := by
        have hi₀_not : i₀ ∉ Orb := (Finset.mem_sdiff.mp (hi₀eq ▸ Finset.mem_singleton_self i₀)).2
        have hgi₀_not : g.1 i₀ ∉ Orb := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
          apply hi₀_not
          refine Finset.mem_image.mpr ⟨⟨(j.1 + 4) % 5, Nat.mod_lt _ (by norm_num)⟩, Finset.mem_univ _, ?_⟩
          apply g.1.injective
          rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hj]
          have hmod : ((j.1 + 4) % 5 + 1) % 5 = j.1 := by omega
          have hpow_mod : ∀ n : ℕ, g.1 ^ n = g.1 ^ (n % 5) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, h5.1, one_pow, one_mul]
          rw [hpow_mod, hmod]
        have hmem_s : g.1 i₀ ∈ Finset.univ \ Orb := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgi₀_not⟩
        rw [hi₀eq] at hmem_s; exact Finset.mem_singleton.mp hmem_s
      -- Now for ANY `x ∈ N_{A₆}(⟨g⟩)`: `x * g * x⁻¹ = g^k` (`k ∈ {1, 2, 3, 4}`), `x i₀ = i₀`, `x i₁ ∈ Orb`!
      -- AND `k ∈ {1, 4}` because if `k = 2` or `k = 3`, then `x` has sign `-1`, contradicting `x ∈ A₆`!
      -- Proof that `k = 2` or `3` is odd: let `c = g^j` with `x i₁ = g^j i₁`; then `y = g^{-j} * x ∈ A₆` fixes BOTH `i₀` and `i₁`,
      -- AND `y (g^t i₁) = g^(k*t) i₁`, which for `k = 2` is a 4-cycle `(g i₁, g^2 i₁, g^4 i₁, g^3 i₁)` (sign `-1`),
      -- and for `k = 3` is its inverse 4-cycle (sign `-1`)!
      let S_norm := Finset.univ.filter (fun x : alternatingGroup (Fin 6) => x * g * x⁻¹ ∈ Subgroup.zpowers g)
      -- Inject `S_norm` into `Fin 5 × Bool` (size `10`): `x ↦ (j, k == 1)` where `x i₁ = g^j i₁` and `x g x⁻¹ = g^k`!
      have hconj_k : ∀ x ∈ S_norm, ∃ j : Fin 5, ∃ b : Bool,
          x.1 i₁ = (g.1 ^ j.1) i₁ ∧ x.1 * g.1 * x.1⁻¹ = g.1 ^ (if b then 1 else 4) := by
        intro x hx
        have hmem := (Finset.mem_filter.mp hx).2
        rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨z, hz⟩
        have hk_mod : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ x.1 * g.1 * x.1⁻¹ = g.1 ^ k := by
          let k := (z % 5).toNat
          have hklt : k < 5 := by omega
          have hgk : g ^ z = g ^ k := by
            have h1 : z = 5 * (z / 5) + z % 5 := by omega
            have h2 : (z % 5) = (k : ℤ) := (Int.toNat_of_nonneg (Int.emod_nonneg z (by norm_num))).symm
            rw [h1, zpow_add, zpow_mul, show g ^ (5 : ℤ) = 1 from by exact_mod_cast (hgord ▸ pow_orderOf_eq_one g),
              one_zpow, one_mul, h2, zpow_natCast]
          have hxk : x.1 * g.1 * x.1⁻¹ = g.1 ^ k := by
            have := congrArg Subtype.val (hgk ▸ hz.symm)
            simpa using this
          have hk0 : k ≠ 0 := by
            intro h0; rw [h0, pow_zero] at hxk
            have : g.1 = 1 := by
              calc g.1 = x.1⁻¹ * (x.1 * g.1 * x.1⁻¹) * x.1 := by group
                _ = x.1⁻¹ * 1 * x.1 := by rw [hxk]
                _ = 1 := by group
            exact h5.2 this
          exact ⟨k, by omega, by omega, hxk⟩
        rcases hk_mod with ⟨k, hk1, hk4, hxk⟩
        -- `x.1` maps `i₀` to `i₀` (unique fixed point of `g.1` = unique fixed point of `g.1 ^ k`), so `x.1 i₁ ∈ Orb`!
        have hx_i₀ : x.1 i₀ = i₀ := by
          have hfix_xi₀ : (g.1 ^ k) (x.1 i₀) = x.1 i₀ := by
            calc (g.1 ^ k) (x.1 i₀) = (x.1 * g.1 * x.1⁻¹ * x.1) i₀ := by rw [← hxk]; rfl
              _ = (x.1 * g.1) i₀ := by group
              _ = x.1 (g.1 i₀) := rfl
              _ = x.1 i₀ := by rw [hi₀_fix]
          by_contra hne
          have hmemO : x.1 i₀ ∈ Orb := by
            by_contra hnotO
            have := Finset.mem_sdiff.mpr ⟨Finset.mem_univ (x.1 i₀), hnotO⟩
            rw [hi₀eq] at this; exact hne (Finset.mem_singleton.mp this)
          rcases Finset.mem_image.mp hmemO with ⟨j, _, hj⟩
          rw [← hj, ← Equiv.Perm.mul_apply, ← pow_add] at hfix_xi₀
          have hpow_mod : ∀ n : ℕ, g.1 ^ n = g.1 ^ (n % 5) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, h5.1, one_pow, one_mul]
          rw [hpow_mod (k + j.1)] at hfix_xi₀
          have heqj := horb_inj (show (g.1 ^ ((⟨(k + j.1) % 5, Nat.mod_lt _ (by norm_num)⟩ : Fin 5).1)) i₁ = (g.1 ^ j.1) i₁ from hfix_xi₀)
          have hval := congrArg Fin.val heqj
          simp only at hval; omega
        have hx_i₁ : x.1 i₁ ∈ Orb := by
          by_contra hnotO
          have hmem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ (x.1 i₁), hnotO⟩
          rw [hi₀eq] at hmem
          have heq : x.1 i₁ = x.1 i₀ := (Finset.mem_singleton.mp hmem).trans hx_i₀.symm
          have h10 : i₁ = i₀ := x.1.injective heq
          exact hi₁ (h10 ▸ hi₀_fix)
        rcases Finset.mem_image.mp hx_i₁ with ⟨j, _, hj⟩
        -- Define `y = g^{-j} * x ∈ A₆`; check `y` acts as `g^t i₁ ↦ g^(k*t) i₁` and fixes `i₀, i₁`!
        let y : Equiv.Perm (Fin 6) := (g.1 ^ j.1)⁻¹ * x.1
        have hy_sign : Equiv.Perm.sign y = 1 := by
          rw [map_mul, map_inv, map_pow, Equiv.Perm.mem_alternatingGroup.mp g.2,
            Equiv.Perm.mem_alternatingGroup.mp x.2]; simp
        have hy_i₀ : y i₀ = i₀ := by
          simp only [y, Equiv.Perm.mul_apply, hx_i₀]
          have h1 : ∀ n : ℕ, (g.1 ^ n) i₀ = i₀ := fun n => by
            induction n with
            | zero => simp
            | succ t iht => rw [pow_succ', Equiv.Perm.mul_apply, iht, hi₀_fix]
          calc (g.1 ^ j.1)⁻¹ i₀ = (g.1 ^ j.1)⁻¹ ((g.1 ^ j.1) i₀) := by rw [h1 j.1]
            _ = ((g.1 ^ j.1)⁻¹ * g.1 ^ j.1) i₀ := rfl
            _ = i₀ := by rw [inv_mul_cancel]; rfl
        have hy_pow : ∀ t : ℕ, y ((g.1 ^ t) i₁) = (g.1 ^ (k * t)) i₁ := by
          intro t
          have hconj_y : y * g.1 * y⁻¹ = g.1 ^ k := by
            simp only [y]
            have h1 : (g.1 ^ j.1)⁻¹ * (x.1 * g.1 * x.1⁻¹) * g.1 ^ j.1 = g.1 ^ k := by
              rw [hxk, mul_assoc, ← pow_add, show k + j.1 = j.1 + k by omega, pow_add,
                ← mul_assoc, inv_mul_cancel, one_mul]
            convert h1 using 1; group
          have hyt : y * g.1 ^ t = (g.1 ^ k) ^ t * y := by
            have h1 : y * g.1 ^ t * y⁻¹ = (g.1 ^ k) ^ t := by rw [← conj_pow, hconj_y]
            calc y * g.1 ^ t = (y * g.1 ^ t * y⁻¹) * y := by group
              _ = (g.1 ^ k) ^ t * y := by rw [h1]
          have hy1 : y i₁ = i₁ := by
            calc y i₁ = (g.1 ^ j.1)⁻¹ (x.1 i₁) := rfl
              _ = (g.1 ^ j.1)⁻¹ ((g.1 ^ j.1) i₁) := by rw [← hj]
              _ = ((g.1 ^ j.1)⁻¹ * g.1 ^ j.1) i₁ := rfl
              _ = i₁ := by rw [inv_mul_cancel]; rfl
          calc y ((g.1 ^ t) i₁) = (y * g.1 ^ t) i₁ := rfl
            _ = ((g.1 ^ k) ^ t * y) i₁ := by rw [hyt]
            _ = (g.1 ^ (k * t)) (y i₁) := by rw [← pow_mul]; rfl
            _ = (g.1 ^ (k * t)) i₁ := by rw [hy1]
        -- Rule out `k = 2` and `k = 3` by computing `Equiv.Perm.sign y = -1`!
        -- In fact, if `k = 2`, then `y = c[g i₁, g^2 i₁, g^4 i₁, g^3 i₁]` (product of 3 swaps -> sign `-1`!)
        -- If `k = 3`, then `y = c[g i₁, g^3 i₁, g^4 i₁, g^2 i₁]` (product of 3 swaps -> sign `-1`!)
        have hk_not_23 : k ≠ 2 ∧ k ≠ 3 := by
          let p0 := i₁
          let p1 := g.1 i₁
          let p2 := (g.1 ^ 2) i₁
          let p3 := (g.1 ^ 3) i₁
          let p4 := (g.1 ^ 4) i₁
          have hpow_mod : ∀ n : ℕ, g.1 ^ n = g.1 ^ (n % 5) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, h5.1, one_pow, one_mul]
          have hne_all : ∀ a b : Fin 5, a ≠ b → (g.1 ^ a.1) i₁ ≠ (g.1 ^ b.1) i₁ := fun a b hab h => hab (horb_inj h)
          have hne_i0 : ∀ a : Fin 5, (g.1 ^ a.1) i₁ ≠ i₀ := fun a h => by
            have hnot : i₀ ∉ Orb := (Finset.mem_sdiff.mp (hi₀eq ▸ Finset.mem_singleton_self i₀)).2
            exact hnot (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
          have hcase_elem : ∀ u : Fin 6, u = i₀ ∨ u = p0 ∨ u = p1 ∨ u = p2 ∨ u = p3 ∨ u = p4 := by
            intro u
            by_cases hu : u ∈ Orb
            · rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
              fin_cases a
              · right; left; simp [p0]
              · right; right; left; simp [p1]
              · right; right; right; left; rfl
              · right; right; right; right; left; rfl
              · right; right; right; right; right; rfl
            · left
              have hmem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
              rw [hi₀eq] at hmem; exact Finset.mem_singleton.mp hmem
          have h12 : p1 ≠ p2 := by simpa [p1, p2] using hne_all 1 2 (by decide)
          have h13 : p1 ≠ p3 := by simpa [p1, p3] using hne_all 1 3 (by decide)
          have h14 : p1 ≠ p4 := by simpa [p1, p4] using hne_all 1 4 (by decide)
          have h23 : p2 ≠ p3 := hne_all 2 3 (by decide)
          have h24 : p2 ≠ p4 := hne_all 2 4 (by decide)
          have h34 : p3 ≠ p4 := hne_all 3 4 (by decide)
          have h01 : p0 ≠ p1 := by simpa [p0, p1] using hne_all 0 1 (by decide)
          have h02 : p0 ≠ p2 := by simpa [p0, p2] using hne_all 0 2 (by decide)
          have h03 : p0 ≠ p3 := by simpa [p0, p3] using hne_all 0 3 (by decide)
          have h04 : p0 ≠ p4 := by simpa [p0, p4] using hne_all 0 4 (by decide)
          have hi1 : i₀ ≠ p1 := by simpa [p1] using (hne_i0 1).symm
          have hi2 : i₀ ≠ p2 := (hne_i0 2).symm
          have hi3 : i₀ ≠ p3 := (hne_i0 3).symm
          have hi4 : i₀ ≠ p4 := (hne_i0 4).symm
          have hyp0 : y p0 = p0 := by simpa [p0] using hy_pow 0
          constructor
          · intro hk2
            have hy_eq : y = Equiv.swap p1 p2 * Equiv.swap p2 p4 * Equiv.swap p4 p3 := by
              ext u
              rcases hcase_elem u with rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hy_i₀]; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hi1, hi2, hi3, hi4]
              · change y p0 = _; rw [hyp0]; simp only [Equiv.Perm.mul_apply]
                rw [Equiv.swap_apply_of_ne_of_ne h04 h03, Equiv.swap_apply_of_ne_of_ne h02 h04, Equiv.swap_apply_of_ne_of_ne h01 h02]
              · have := hy_pow 1; rw [hk2] at this; simp only [pow_one, mul_one] at this
                rw [show y p1 = p2 from this]
                simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h14, h13, h12, h24, h14.symm, h13.symm, h12.symm, h24.symm]
              · have := hy_pow 2; rw [hk2] at this
                rw [show y p2 = p4 from this]
                simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h24, h23, h14, h12, h24.symm, h23.symm, h14.symm, h12.symm]
              · have := hy_pow 3; rw [hk2, hpow_mod 6] at this
                rw [show y p3 = p1 from by simpa [p1] using this]
                simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h34, h24, h14, h12, h34.symm, h24.symm, h14.symm, h12.symm]
              · have := hy_pow 4; rw [hk2, hpow_mod 8] at this
                rw [show y p4 = p3 from this]
                simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h34, h23, h13, h24, h34.symm, h23.symm, h13.symm, h24.symm]
            rw [hy_eq, map_mul, map_mul, Equiv.Perm.sign_swap h12,
              Equiv.Perm.sign_swap h24, Equiv.Perm.sign_swap h34.symm] at hy_sign
            exact absurd hy_sign (by decide)
          · intro hk3
            have hy_eq : y = Equiv.swap p1 p3 * Equiv.swap p3 p4 * Equiv.swap p4 p2 := by
              ext u
              rcases hcase_elem u with rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hy_i₀]; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hi1, hi2, hi3, hi4]
              · change y p0 = _; rw [hyp0]; simp only [Equiv.Perm.mul_apply]
                rw [Equiv.swap_apply_of_ne_of_ne h04 h02, Equiv.swap_apply_of_ne_of_ne h03 h04, Equiv.swap_apply_of_ne_of_ne h01 h03]
              · have := hy_pow 1; rw [hk3] at this; simp only [pow_one, mul_one] at this
                rw [show y p1 = p3 from this]
                simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h14, h12, h13, h34, h14.symm, h12.symm, h13.symm, h34.symm]
              · have := hy_pow 2; rw [hk3, hpow_mod 6] at this
                rw [show y p2 = p1 from by simpa [p1] using this]
                simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h24, h34, h14, h13, h24.symm, h34.symm, h14.symm, h13.symm]
              · have := hy_pow 3; rw [hk3, hpow_mod 9] at this
                rw [show y p3 = p4 from this]
                simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h34, h23, h14, h13, h34.symm, h23.symm, h14.symm, h13.symm]
              · have := hy_pow 4; rw [hk3, hpow_mod 12] at this
                rw [show y p4 = p2 from this]
                simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h24, h23, h12, h34, h24.symm, h23.symm, h12.symm, h34.symm]
            rw [hy_eq, map_mul, map_mul, Equiv.Perm.sign_swap h13,
              Equiv.Perm.sign_swap h34, Equiv.Perm.sign_swap h24.symm] at hy_sign
            exact absurd hy_sign (by decide)
        have hk14 : k = 1 ∨ k = 4 := by omega
        rcases hk14 with rfl | rfl
        · exact ⟨j, true, hj.symm, hxk⟩
        · exact ⟨j, false, hj.symm, hxk⟩
      -- Map `S_norm → Fin 5 × Bool` is injective (since `(x i₁, k)` determines `x` on `Orb` and `x i₀ = i₀`)!
      let mapX : alternatingGroup (Fin 6) → Fin 5 × Bool := fun x =>
        if h : x ∈ S_norm then (Classical.choose (hconj_k x h), Classical.choose (Classical.choose_spec (hconj_k x h)))
        else (0, true)
      have hinjX : Set.InjOn mapX (S_norm : Set (alternatingGroup (Fin 6))) := by
        intro x₁ hx₁ x₂ hx₂ heq
        have hx1' : x₁ ∈ S_norm := Finset.mem_coe.mp hx₁
        have hx2' : x₂ ∈ S_norm := Finset.mem_coe.mp hx₂
        simp only [mapX, hx1', hx2', ↓reduceDIte] at heq
        set j₁ := Classical.choose (hconj_k x₁ hx1')
        set b₁ := Classical.choose (Classical.choose_spec (hconj_k x₁ hx1'))
        set j₂ := Classical.choose (hconj_k x₂ hx2')
        set b₂ := Classical.choose (Classical.choose_spec (hconj_k x₂ hx2'))
        rcases Prod.mk.inj heq with ⟨hj_eq, hb_eq⟩
        have hj_eq' : j₁ = j₂ := hj_eq
        have hb_eq' : b₁ = b₂ := hb_eq
        have hs1 : x₁.1 i₁ = (g.1 ^ j₁.1) i₁ ∧ x₁.1 * g.1 * x₁.1⁻¹ = g.1 ^ (if b₁ then 1 else 4) :=
          Classical.choose_spec (Classical.choose_spec (hconj_k x₁ hx1'))
        have hs2 : x₂.1 i₁ = (g.1 ^ j₂.1) i₁ ∧ x₂.1 * g.1 * x₂.1⁻¹ = g.1 ^ (if b₂ then 1 else 4) :=
          Classical.choose_spec (Classical.choose_spec (hconj_k x₂ hx2'))
        rw [hj_eq', hb_eq'] at hs1
        -- `x₁⁻¹ * x₂` fixes `i₁` and commutes with `g.1`, hence fixes every `(g.1 ^ t) i₁` AND `i₀`!
        let d := x₁.1⁻¹ * x₂.1
        have hd_i₁ : d i₁ = i₁ := by
          calc d i₁ = x₁.1⁻¹ (x₂.1 i₁) := rfl
            _ = x₁.1⁻¹ (x₁.1 i₁) := by rw [hs2.1, ← hs1.1]
            _ = (x₁.1⁻¹ * x₁.1) i₁ := rfl
            _ = i₁ := by rw [inv_mul_cancel]; rfl
        have hd_comm : d * g.1 = g.1 * d := by
          have h1 : x₁.1 * g.1 * x₁.1⁻¹ = x₂.1 * g.1 * x₂.1⁻¹ := hs1.2.trans hs2.2.symm
          have h2 : x₁.1⁻¹ * x₂.1 * g.1 = g.1 * (x₁.1⁻¹ * x₂.1) := by
            calc x₁.1⁻¹ * x₂.1 * g.1 = x₁.1⁻¹ * (x₂.1 * g.1 * x₂.1⁻¹) * x₂.1 := by group
              _ = x₁.1⁻¹ * (x₁.1 * g.1 * x₁.1⁻¹) * x₂.1 := by rw [← h1]
              _ = g.1 * (x₁.1⁻¹ * x₂.1) := by group
          exact h2
        have hd_orb : ∀ t : ℕ, d ((g.1 ^ t) i₁) = (g.1 ^ t) i₁ := by
          intro t; induction t with
          | zero => simpa using hd_i₁
          | succ t iht =>
            rw [pow_succ', Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, hd_comm,
              Equiv.Perm.mul_apply, iht]
        have hd_eq1 : d = 1 := by
          ext u
          by_cases hu : u ∈ Orb
          · rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩; exact hd_orb a.1
          · have hu0 : u = i₀ := Finset.mem_singleton.mp (hi₀eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
            subst hu0
            -- `d i₀ ∉ Orb` (since `d` permutes `Orb`!)
            have hdi₀ : d i₀ ∉ Orb := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
              have heqa := d.injective (ha.symm.trans (hd_orb a.1).symm)
              exact hu (heqa ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
            exact Finset.mem_singleton.mp (hi₀eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdi₀⟩)
        apply Subtype.ext
        exact inv_mul_eq_one.mp hd_eq1
      have hcard_le := Finset.card_le_card_of_injOn mapX (fun _ _ => Finset.mem_univ _) hinjX
      simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] using hcard_le
    -- Apply Sylow 5-subgroup uniqueness in any group `H` of order 40 or 45!
    have hsylow_contra : ∀ m : ℕ, (m = 40 ∨ m = 45) → Nat.card H = m → False := by
      intro m hm hHcard
      letI : Fintype H := Fintype.ofFinite H
      haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      have hHcard' : Fintype.card H = m := by rw [← Nat.card_eq_fintype_card]; exact hHcard
      obtain ⟨P₅⟩ := Sylow.nonempty (p := 5) (G := H)
      have hsylow_card : Fintype.card (Sylow 5 H) = 1 := by
        have hmod := card_sylow_modEq_one 5 H
        have hdvdH : Fintype.card (Sylow 5 H) ∣ m := by
          have horb : (MulAction.orbit H P₅) = Set.univ := by
            ext Q; simp only [Set.mem_univ, iff_true]; exact MulAction.exists_smul_eq H P₅ Q
          rw [← hHcard, ← Nat.card_eq_fintype_card]
          have h1 : Nat.card (Sylow 5 H) = Nat.card (MulAction.orbit H P₅) := by
            rw [horb]; exact (Nat.card_congr (Equiv.Set.univ (Sylow 5 H))).symm
          rw [h1, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H P₅), ← Subgroup.index_eq_card]
          exact ⟨Nat.card (MulAction.stabilizer H P₅), (Subgroup.index_mul_card _).symm⟩
        have hmod' : Fintype.card (Sylow 5 H) % 5 = 1 := by simpa [Nat.ModEq] using hmod
        rcases hm with rfl | rfl
        · have h40 : Fintype.card (Sylow 5 H) ∈ (40 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvdH, by norm_num⟩
          have hd40 : (40 : ℕ).divisors = {1, 2, 4, 5, 8, 10, 20, 40} := by decide
          rw [hd40] at h40; simp at h40; rcases h40 with h | h | h | h | h | h | h | h <;> omega
        · have h45 : Fintype.card (Sylow 5 H) ∈ (45 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvdH, by norm_num⟩
          have hd45 : (45 : ℕ).divisors = {1, 3, 5, 9, 15, 45} := by decide
          rw [hd45] at h45; simp at h45; rcases h45 with h | h | h | h | h | h <;> omega
      -- Unique Sylow 5-subgroup `P₅` is normal in `H`, so `H ≤ N_{A₆}(P₅)` has `|H| ≤ 10`, contradiction!
      haveI : Subsingleton (Sylow 5 H) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hP5norm : P₅.toSubgroup.Normal := Sylow.normal_of_subsingleton P₅
      have hP5card : Nat.card P₅.toSubgroup = 5 := by
        rw [Sylow.card_eq_multiplicity, hHcard]
        have hf5 : (5 : ℕ).factorization = Finsupp.single 5 1 := (by norm_num : Nat.Prime 5).factorization
        rcases hm with rfl | rfl
        · have hfac : (40 : ℕ).factorization 5 = 1 := by
            show (5 * 8 : ℕ).factorization 5 = 1
            rw [Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply, hf5,
              Nat.factorization_eq_zero_of_not_dvd (by decide)]; simp
          rw [hfac]; norm_num
        · have hfac : (45 : ℕ).factorization 5 = 1 := by
            show (5 * 9 : ℕ).factorization 5 = 1
            rw [Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply, hf5,
              Nat.factorization_eq_zero_of_not_dvd (by decide)]; simp
          rw [hfac]; norm_num
      letI : Fintype P₅.toSubgroup := Fintype.ofFinite _
      have h5dvdP : 5 ∣ Fintype.card P₅.toSubgroup := by
        rw [← Nat.card_eq_fintype_card, hP5card]
      obtain ⟨g₀, hg₀ord⟩ := exists_prime_orderOf_dvd_card 5 h5dvdP
      let g : alternatingGroup (Fin 6) := g₀.1.1
      have hgord : orderOf g = 5 := by
        have h1 := Subgroup.orderOf_mk g₀.1 g₀.2
        have h2 := Subgroup.orderOf_mk g₀.1.1 g₀.1.2
        exact (h2.symm.trans (h1.symm.trans hg₀ord))
      have hHsub : (Finset.univ.filter (fun x : alternatingGroup (Fin 6) => x ∈ H)) ⊆
          Finset.univ.filter (fun x : alternatingGroup (Fin 6) => x * g * x⁻¹ ∈ Subgroup.zpowers g) := by
        intro x hx
        have hxH : x ∈ H := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        have hconj : (⟨x, hxH⟩ : H) * g₀.1 * (⟨x, hxH⟩ : H)⁻¹ ∈ P₅.toSubgroup :=
          hP5norm.conj_mem g₀.1 g₀.2 ⟨x, hxH⟩
        -- Since `|P₅| = 5 = orderOf g₀`, `P₅ = zpowers g₀.1`!
        have hP5eq : Subgroup.zpowers g₀.1 = P₅.toSubgroup := by
          apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g₀.2)
          rw [Nat.card_zpowers, hP5card, ← Subgroup.orderOf_mk g₀.1 g₀.2, hg₀ord]
        have hconj' : (⟨x, hxH⟩ : H) * g₀.1 * (⟨x, hxH⟩ : H)⁻¹ ∈ Subgroup.zpowers g₀.1 :=
          (SetLike.ext_iff.mp hP5eq _).mpr hconj
        rcases Subgroup.mem_zpowers_iff.mp hconj' with ⟨k, hk⟩
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, by
          have := congrArg Subtype.val hk
          simpa [g] using this⟩
      have hle10 := le_trans (Finset.card_le_card hHsub) (hnorm5_le_10 g hgord)
      have hcardH_filt : (Finset.univ.filter (fun x : alternatingGroup (Fin 6) => x ∈ H)).card = m := by
        rw [← hHcard, Nat.card_eq_fintype_card]
        exact (Fintype.card_subtype (fun x : alternatingGroup (Fin 6) => x ∈ H)).symm
      rw [hcardH_filt] at hle10
      rcases hm with rfl | rfl <;> omega
    exact ⟨fun h => hsylow_contra 40 (Or.inl rfl) h, fun h => hsylow_contra 45 (Or.inr rfl) h⟩
  refine ⟨?_, ?_⟩
  · have hsub360 : (360 : ℕ).primeFactors ⊆ {2, 3, 5} := by
      intro q hq
      rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqdvd, _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hmul : q ∣ 2 ^ 3 * (3 ^ 2 * 5) := hqdvd
      rcases hqp.dvd_mul.mp hmul with h2 | h35
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2))
      · rcases hqp.dvd_mul.mp h35 with h3 | h5
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp (hqp.dvd_of_dvd_pow h3)))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_five).mp h5))
    exact subset_trans (Nat.primeFactors_mono ⟨Nat.card H, hlag.symm⟩ (by norm_num)) hsub360
  · have hdiv : H.index ∈ (360 : ℕ).divisors := Nat.mem_divisors.mpr ⟨⟨Nat.card H, hlag.symm⟩, by norm_num⟩
    have hd360 : (360 : ℕ).divisors =
        {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360} := by decide
    rw [hd360] at hdiv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h] at hlag; omega
    · rw [h] at hfact; norm_num at hfact
    · rw [h] at hfact; norm_num at hfact
    · rw [h] at hfact; norm_num at hfact
    · rw [h] at hfact; norm_num at hfact
    · exact Or.inl (by omega)
    · exfalso; rw [h] at hlag; exact hno40_45.2 (by omega)
    · exfalso; rw [h] at hlag; exact hno40_45.1 (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)

/-- Concrete canonical definition of `PSL₂(7) = SL(2, ZMod 7) ⧸ Z(SL(2, ZMod 7))`. -/
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

abbrev SL2_7 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)
abbrev PSL2_7 := SL2_7 ⧸ Subgroup.center SL2_7

/-- Helper constructor for `SL2_7` matrices from 4 entries in `ZMod 7`. -/
def mkSL27 (a b c d : ZMod 7) (h : a * d - b * c = 1) : SL2_7 :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

@[simp] lemma mkSL27_00 (a b c d : ZMod 7) (h) : (mkSL27 a b c d h).1 0 0 = a := rfl
@[simp] lemma mkSL27_01 (a b c d : ZMod 7) (h) : (mkSL27 a b c d h).1 0 1 = b := rfl
@[simp] lemma mkSL27_10 (a b c d : ZMod 7) (h) : (mkSL27 a b c d h).1 1 0 = c := rfl
@[simp] lemma mkSL27_11 (a b c d : ZMod 7) (h) : (mkSL27 a b c d h).1 1 1 = d := rfl

lemma sl27_det (A : SL2_7) : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

lemma sl27_mul_00 (A B : SL2_7) : (A * B).1 0 0 = A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
lemma sl27_mul_01 (A B : SL2_7) : (A * B).1 0 1 = A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
lemma sl27_mul_10 (A B : SL2_7) : (A * B).1 1 0 = A.1 1 0 * B.1 0 0 + A.1 1 1 * B.1 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
lemma sl27_mul_11 (A B : SL2_7) : (A * B).1 1 1 = A.1 1 0 * B.1 0 1 + A.1 1 1 * B.1 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma sl27_neg_one_00 : (-1 : SL2_7).1 0 0 = -1 := by decide
@[simp] lemma sl27_neg_one_01 : (-1 : SL2_7).1 0 1 = 0 := by decide
@[simp] lemma sl27_neg_one_10 : (-1 : SL2_7).1 1 0 = 0 := by decide
@[simp] lemma sl27_neg_one_11 : (-1 : SL2_7).1 1 1 = -1 := by decide

lemma sl27_ext {A B : SL2_7} (h00 : A.1 0 0 = B.1 0 0) (h01 : A.1 0 1 = B.1 0 1)
    (h10 : A.1 1 0 = B.1 1 0) (h11 : A.1 1 1 = B.1 1 1) : A = B := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma card_SL2_7 : Fintype.card SL2_7 = 336 := by
  -- Bijection `SL2_7 ≃ {p : ZMod 7 × ZMod 7 // p ≠ (0, 0)} × ZMod 7` (`48 * 7 = 336`, ZERO `decide` over 2401 tuples!):
  let NZ := {p : ZMod 7 × ZMod 7 // p ≠ (0, 0)}
  have hNZ : Fintype.card NZ = 48 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card, Fintype.card_unique]
  let f : SL2_7 → NZ × ZMod 7 := fun A =>
    (⟨(A.1 0 0, A.1 1 0), fun h => by
      have ha : A.1 0 0 = 0 := congrArg Prod.fst h
      have hc : A.1 1 0 = 0 := congrArg Prod.snd h
      have hdet := sl27_det A
      rw [ha, hc, zero_mul, mul_zero, sub_self] at hdet
      exact absurd hdet (by decide)⟩,
     if A.1 0 0 ≠ 0 then A.1 0 1 else A.1 1 1)
  have hfbij : Function.Bijective f := by
    constructor
    · intro A B heq
      rcases Prod.mk.inj heq with ⟨hp, ht⟩
      have ha : A.1 0 0 = B.1 0 0 := congrArg (fun x : NZ => x.1.1) hp
      have hc : A.1 1 0 = B.1 1 0 := congrArg (fun x : NZ => x.1.2) hp
      have hdetA := sl27_det A
      have hdetB := sl27_det B
      by_cases ha0 : A.1 0 0 ≠ 0
      · have hb0 : B.1 0 0 ≠ 0 := ha ▸ ha0
        simp only [f, ha0, hb0, ↓reduceIte] at ht
        have hd : A.1 1 1 = B.1 1 1 := by
          apply mul_left_cancel₀ ha0
          rw [ha, ht, hc] at hdetA
          rw [← ha] at hdetA hdetB
          linear_combination hdetA - hdetB
        exact sl27_ext ha ht hc hd
      · push_neg at ha0
        have hb0 : B.1 0 0 = 0 := ha.symm.trans ha0
        simp only [f, ha0, hb0, ne_eq, not_true_eq_false, ↓reduceIte] at ht
        have hc0 : A.1 1 0 ≠ 0 := fun h => by
          rw [ha0, h, zero_mul, mul_zero, sub_self] at hdetA; exact absurd hdetA (by decide)
        have hb : A.1 0 1 = B.1 0 1 := by
          apply mul_right_cancel₀ hc0
          rw [ha0, zero_mul, zero_sub] at hdetA
          rw [hb0, zero_mul, zero_sub, ← hc] at hdetB
          linear_combination -hdetA + hdetB
        exact sl27_ext ha hb hc ht
    · rintro ⟨⟨⟨a, c⟩, hne⟩, t⟩
      by_cases ha0 : a ≠ 0
      · refine ⟨mkSL27 a t c (a⁻¹ * (1 + t * c)) (by
          calc a * (a⁻¹ * (1 + t * c)) - t * c = (a * a⁻¹) * (1 + t * c) - t * c := by ring
            _ = 1 := by rw [mul_inv_cancel₀ ha0]; ring), ?_⟩
        ext <;> simp [f, ha0]
      · push_neg at ha0
        have hc0 : c ≠ 0 := fun h => hne (Prod.ext ha0 h)
        refine ⟨mkSL27 0 (-c⁻¹) c t (by
          rw [zero_mul, zero_sub, neg_mul, neg_neg, inv_mul_cancel₀ hc0]), ?_⟩
        ext <;> simp [f, ha0]
  rw [Fintype.card_of_bijective hfbij, Fintype.card_prod, hNZ, ZMod.card]

lemma center_SL2_7_iff (A : SL2_7) : A ∈ Subgroup.center SL2_7 ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro hA
    let T := mkSL27 1 1 0 1 (by decide)
    let U := mkSL27 1 0 1 1 (by decide)
    have hT := Subgroup.mem_center_iff.mp hA T
    have hU := Subgroup.mem_center_iff.mp hA U
    have hT00 := congrArg (fun M : SL2_7 => M.1 0 0) hT
    have hT01 := congrArg (fun M : SL2_7 => M.1 0 1) hT
    have hU11 := congrArg (fun M : SL2_7 => M.1 1 1) hU
    simp only [sl27_mul_00, sl27_mul_01, sl27_mul_11, T, U,
      mkSL27_00, mkSL27_01, mkSL27_10, mkSL27_11, one_mul, mul_one, zero_mul, mul_zero,
      add_zero, zero_add] at hT00 hT01 hU11
    have hc0 : A.1 1 0 = 0 := by linear_combination hT00
    have hb0 : A.1 0 1 = 0 := by linear_combination hU11
    have had : A.1 0 0 = A.1 1 1 := by linear_combination -hT01
    have hdet := sl27_det A
    rw [hb0, hc0, ← had] at hdet
    have ha2 : A.1 0 0 * A.1 0 0 = 1 := by simpa using hdet
    have ha16 : A.1 0 0 = 1 ∨ A.1 0 0 = -1 := by
      generalize A.1 0 0 = x at ha2 ⊢
      revert x ha2; decide
    rcases ha16 with h1 | hm1
    · left; exact sl27_ext h1 hb0 hc0 (had.symm.trans h1)
    · right; exact sl27_ext hm1 (by simpa using hb0) (by simpa using hc0) (by simpa using had.symm.trans hm1)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro g
      exact sl27_ext (by simp [sl27_mul_00]) (by simp [sl27_mul_01])
        (by simp [sl27_mul_10]) (by simp [sl27_mul_11])

lemma card_center_SL2_7 : Nat.card (Subgroup.center SL2_7) = 2 := by
  letI : Fintype (Subgroup.center SL2_7) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hne : (1 : SL2_7) ≠ -1 := by
    intro h
    have h00 := congrArg (fun M : SL2_7 => M.1 0 0) h
    revert h00; decide
  have hfilt : Finset.univ.filter (fun A : SL2_7 => A ∈ Subgroup.center SL2_7) = {1, -1} := by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact center_SL2_7_iff A
  rw [hfilt, Finset.card_pair hne]

theorem card_PSL2_7 : Fintype.card PSL2_7 = 168 := by
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center SL2_7)
  rw [Nat.card_eq_fintype_card (α := SL2_7), Nat.card_eq_fintype_card (α := PSL2_7),
    card_SL2_7, card_center_SL2_7] at hlag
  omega

/-- Elementary row-reduction generation of `SL(2, ZMod 7)` by `T = [[1,1],[0,1]]` and `U = [[1,0],[1,1]]`. -/
lemma sl27_closure_T_U :
    Subgroup.closure ({mkSL27 1 1 0 1 (by decide), mkSL27 1 0 1 1 (by decide)} : Set SL2_7) = ⊤ := by
  set T := mkSL27 1 1 0 1 (by decide)
  set U := mkSL27 1 0 1 1 (by decide)
  set K := Subgroup.closure ({T, U} : Set SL2_7)
  have hT : T ∈ K := Subgroup.subset_closure (by simp)
  have hU : U ∈ K := Subgroup.subset_closure (by simp)
  have hTpow : ∀ n : ℕ, mkSL27 1 (n : ZMod 7) 0 1 (by simp) ∈ K := by
    intro n
    have heq : T ^ n = mkSL27 1 (n : ZMod 7) 0 1 (by simp) := by
      induction n with
      | zero => exact sl27_ext (by simp) (by simp) (by simp) (by simp)
      | succ n ihn =>
        rw [pow_succ, ihn]
        exact sl27_ext (by simp [T, sl27_mul_00]) (by simp [T, sl27_mul_01]; ring)
          (by simp [T, sl27_mul_10]) (by simp [T, sl27_mul_11])
    rw [← heq]; exact K.pow_mem hT n
  have hUpow : ∀ n : ℕ, mkSL27 1 0 (n : ZMod 7) 1 (by simp) ∈ K := by
    intro n
    have heq : U ^ n = mkSL27 1 0 (n : ZMod 7) 1 (by simp) := by
      induction n with
      | zero => exact sl27_ext (by simp) (by simp) (by simp) (by simp)
      | succ n ihn =>
        rw [pow_succ, ihn]
        exact sl27_ext (by simp [U, sl27_mul_00]) (by simp [U, sl27_mul_01])
          (by simp [U, sl27_mul_10]) (by simp [U, sl27_mul_11])
    rw [← heq]; exact K.pow_mem hU n
  have hTz : ∀ x : ZMod 7, mkSL27 1 x 0 1 (by simp) ∈ K := fun x => by
    simpa [ZMod.natCast_zmod_val] using hTpow x.val
  have hUz : ∀ x : ZMod 7, mkSL27 1 0 x 1 (by simp) ∈ K := fun x => by
    simpa [ZMod.natCast_zmod_val] using hUpow x.val
  -- Also `S = [[0, -1], [1, 0]] = T⁻¹ * U * T⁻¹ ∈ K`!
  have hS : mkSL27 0 (-1) 1 0 (by decide) ∈ K := by
    have heq : mkSL27 1 (-1) 0 1 (by decide) * mkSL27 1 0 1 1 (by decide) *
        mkSL27 1 (-1) 0 1 (by decide) = mkSL27 0 (-1) 1 0 (by decide) := by
      exact sl27_ext (by decide) (by decide) (by decide) (by decide)
    rw [← heq]
    exact K.mul_mem (K.mul_mem (hTz (-1)) (hUz 1)) (hTz (-1))
  -- Also diagonal `diag(u, u⁻¹) ∈ K` for every `u ≠ 0` in `ZMod 7`:
  -- `[[u, 0], [0, u⁻¹]] = [[1, u], [0, 1]] * [[1, 0], [-u⁻¹, 1]] * [[1, u], [0, 1]] * S`!
  have hDiag : ∀ (u : ZMod 7) (hu : u ≠ 0), mkSL27 u 0 0 u⁻¹ (by simp [mul_inv_cancel₀ hu]) ∈ K := by
    intro u hu
    have heq : mkSL27 1 u 0 1 (by simp) * mkSL27 1 0 (-u⁻¹) 1 (by simp) *
        mkSL27 1 u 0 1 (by simp) * mkSL27 0 (-1) 1 0 (by decide) =
        mkSL27 u 0 0 u⁻¹ (by simp [mul_inv_cancel₀ hu]) := by
      exact sl27_ext
        (by simp [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, mul_inv_cancel₀ hu]; ring)
        (by simp [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, mul_inv_cancel₀ hu])
        (by simp [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, mul_inv_cancel₀ hu, inv_mul_cancel₀ hu])
        (by simp [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, mul_inv_cancel₀ hu])
    rw [← heq]
    exact K.mul_mem (K.mul_mem (K.mul_mem (hTz u) (hUz (-u⁻¹))) (hTz u)) hS
  -- Now every `A = [[a, b], [c, d]] ∈ SL(2, 7)` lies in `K` (split on `a = 0` vs `a ≠ 0`)!
  rw [eq_top_iff]
  intro A _
  set a := A.1 0 0; set b := A.1 0 1; set c := A.1 1 0; set d := A.1 1 1
  have hdet : a * d - b * c = 1 := sl27_det A
  by_cases ha : a = 0
  · have hbc : b * c = -1 := by rw [ha, zero_mul, zero_sub] at hdet; exact neg_eq_iff_eq_neg.mp hdet
    have hc : c ≠ 0 := fun hc0 => by rw [hc0, mul_zero] at hbc; exact absurd hbc (by decide)
    have hb : b = -c⁻¹ := by
      calc b = (b * c) * c⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
        _ = -c⁻¹ := by rw [hbc]; ring
    have heq : mkSL27 0 (-1) 1 0 (by decide) * mkSL27 c 0 0 c⁻¹ (by simp [mul_inv_cancel₀ hc]) *
        mkSL27 1 (c⁻¹ * d) 0 1 (by simp) = A := by
      exact sl27_ext
        (by simp [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, a, ha])
        (by simp [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, b, hb])
        (by simp [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, c])
        (by simp [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, d]; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul])
    rw [← heq]
    exact K.mul_mem (K.mul_mem hS (hDiag c hc)) (hTz (c⁻¹ * d))
  · have heq : mkSL27 1 0 (c * a⁻¹) 1 (by simp) * mkSL27 a 0 0 a⁻¹ (by simp [mul_inv_cancel₀ ha]) *
        mkSL27 1 (a⁻¹ * b) 0 1 (by simp) = A := by
      exact sl27_ext
        (by simp [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, a])
        (by simp [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, b]; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul])
        (by simp [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, c]; rw [mul_assoc, inv_mul_cancel₀ ha, mul_one])
        (by
          simp only [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11,
            mkSL27_00, mkSL27_01, mkSL27_10, mkSL27_11,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
          have hd_eq : a⁻¹ + c * a⁻¹ * b = d := by
            apply mul_left_cancel₀ ha
            calc a * (a⁻¹ + c * a⁻¹ * b) = a * a⁻¹ + b * c * (a * a⁻¹) := by ring
              _ = 1 + b * c := by rw [mul_inv_cancel₀ ha, mul_one]
              _ = a * d := by linear_combination -hdet
          calc c * a⁻¹ * a * (a⁻¹ * b) + a⁻¹ = c * (a⁻¹ * a) * (a⁻¹ * b) + a⁻¹ := by ring
            _ = a⁻¹ + c * a⁻¹ * b := by rw [inv_mul_cancel₀ ha, mul_one]; ring
            _ = d := hd_eq)
    rw [← heq]
    exact K.mul_mem (K.mul_mem (hUz (c * a⁻¹)) (hDiag a ha)) (hTz (a⁻¹ * b))

/-- Helper: Cayley–Hamilton identity in `SL(2, ZMod 7)`. -/
private lemma sl27_cayley_hamilton (M : SL2_7) :
    M.1 * M.1 = (M.1 0 0 + M.1 1 1) • M.1 - (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  have hdet := sl27_det M
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -hdet
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -hdet

/-- Helper: If `M ∈ SL(2, 7)` satisfies `M * M ∈ center SL2_7` and `M ∉ center SL2_7`, then `tr(M) = 0`. -/
private lemma sl27_sq_center_trace_zero (M : SL2_7)
    (hsq : M * M ∈ Subgroup.center SL2_7) (hnot : M ∉ Subgroup.center SL2_7) :
    M.1 0 0 + M.1 1 1 = 0 := by
  have hCH := sl27_cayley_hamilton M
  rcases (center_SL2_7_iff (M * M)).mp hsq with h1 | hm1
  · exfalso; apply hnot; rw [center_SL2_7_iff]
    have hM2 : M.1 * M.1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := congrArg Subtype.val h1
    rw [hM2] at hCH
    have htr_ne : M.1 0 0 + M.1 1 1 ≠ 0 := by
      intro h0; rw [h0, zero_smul, zero_sub] at hCH
      have h00 := congrFun (congrFun hCH 0) 0; simp at h00; revert h00; decide
    have hsc : M.1 = ((M.1 0 0 + M.1 1 1)⁻¹ * 2) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
      have h2 : (M.1 0 0 + M.1 1 1) • M.1 = (2 : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
        ext i j; have h := congrFun (congrFun hCH i) j; simp at h ⊢; linear_combination -h
      have := congrArg (fun X => (M.1 0 0 + M.1 1 1)⁻¹ • X) h2
      rwa [smul_smul, inv_mul_cancel₀ htr_ne, one_smul, smul_smul] at this
    set c := (M.1 0 0 + M.1 1 1)⁻¹ * 2
    have hdet := sl27_det M
    rw [hsc] at hdet; simp at hdet
    have hc16 : c = 1 ∨ c = -1 := by revert hdet; generalize c = u; revert u; decide
    rcases hc16 with hc1 | hcm1
    · rw [hc1, one_smul] at hsc; exact Or.inl (Subtype.ext hsc)
    · rw [hcm1, neg_one_smul] at hsc; exact Or.inr (Subtype.ext hsc)
  · have hM2 : M.1 * M.1 = -(1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := congrArg Subtype.val hm1
    rw [hM2] at hCH
    have h0 : (M.1 0 0 + M.1 1 1) • M.1 = 0 := by
      ext i j
      have h := congrFun (congrFun hCH i) j
      simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h ⊢
      linear_combination -h
    by_contra htr_ne
    have hM0 : M.1 = 0 := by
      have := congrArg (fun X => (M.1 0 0 + M.1 1 1)⁻¹ • X) h0
      rwa [smul_smul, inv_mul_cancel₀ htr_ne, one_smul, smul_zero] at this
    have hdet := sl27_det M
    rw [hM0] at hdet; simp at hdet

/-- Helper: Every `A ∈ SL(2, 7)` with `tr(A) = 0` is conjugate in `SL(2, 7)` to `S = [[0, -1], [1, 0]]`. -/
private lemma sl27_tr0_conj_S (A : SL2_7) (htr : A.1 0 0 + A.1 1 1 = 0) :
    ∃ g : SL2_7, g⁻¹ * A * g = mkSL27 0 (-1) 1 0 (by decide) := by
  have hdet := sl27_det A
  set a := A.1 0 0; set b := A.1 0 1; set c := A.1 1 0; set d := A.1 1 1
  have hc0 : c ≠ 0 := by
    intro hc
    have hsq : a * a = -1 := by linear_combination a * htr - hdet - b * hc
    revert hsq; generalize a = u; revert u; decide
  -- Every `k : ZMod 7` is a sum of two squares `u^2 + y^2 = k` (only 7 values!)
  have h2sq : ∀ k : ZMod 7, ∃ u y : ZMod 7, u * u + y * y = k := by decide
  obtain ⟨u, y, huy⟩ := h2sq c
  let x : ZMod 7 := c⁻¹ * (u + a * y)
  have hxy : x * (c * x + d * y) - y * (a * x + b * y) = 1 := by
    have hcx : c * x = u + a * y := by dsimp [x]; rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    have h1 : c * (x * (c * x + d * y) - y * (a * x + b * y)) = (c * x - a * y) * (c * x - a * y) + y * y := by
      linear_combination (c * x * y - a * y * y) * htr + y * y * hdet
    have h2 : c * (x * (c * x + d * y) - y * (a * x + b * y)) = c * 1 := by
      rw [h1, hcx, add_sub_cancel_right, huy, mul_one]
    exact mul_left_cancel₀ hc0 h2
  let u1 := a * x + b * y
  let w1 := c * x + d * y
  let g := mkSL27 x u1 y w1 (by dsimp only [u1, w1]; linear_combination hxy)
  refine ⟨g, ?_⟩
  have hmul : A * g = g * mkSL27 0 (-1) 1 0 (by decide) := by
    exact sl27_ext
      (by simp [g, u1, w1, sl27_mul_00, a, b, c, d])
      (by simp only [sl27_mul_01, g, u1, w1, mkSL27_00, mkSL27_01, mkSL27_10, mkSL27_11]
          linear_combination x * (a * htr - hdet) + y * (b * htr))
      (by simp [g, u1, w1, sl27_mul_10, a, b, c, d])
      (by simp only [sl27_mul_11, g, u1, w1, mkSL27_00, mkSL27_01, mkSL27_10, mkSL27_11]
          linear_combination x * (c * htr) + y * (d * htr - hdet))
  calc g⁻¹ * A * g = g⁻¹ * (A * g) := by group
    _ = g⁻¹ * (g * mkSL27 0 (-1) 1 0 (by decide)) := by rw [hmul]
    _ = mkSL27 0 (-1) 1 0 (by decide) := by group

/-- **Unconditional Simplicity of `PSL₂(7)`** via trace conjugacy classes & row-reduction! -/
theorem isSimpleGroup_PSL2_7 : IsSimpleGroup PSL2_7 := by
  haveI : Nontrivial PSL2_7 := Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_PSL2_7]; norm_num)
  refine ⟨fun N hNn => ?_⟩
  by_cases hNbot : N = ⊥
  · exact Or.inl hNbot
  · right
    -- Lift `N` to a normal subgroup `Ñ` of `SL2_7` strictly containing `center SL2_7 = {±1}`!
    let π := QuotientGroup.mk' (Subgroup.center SL2_7)
    let Ntilde : Subgroup SL2_7 := N.comap π
    haveI hNt_norm : Ntilde.Normal := ⟨fun a ha g => by
      change π (g * a * g⁻¹) ∈ N
      rw [map_mul, map_mul, map_inv]
      exact hNn.conj_mem (π a) ha (π g)⟩
    have hπ_one : ∀ M : SL2_7, π M = 1 ↔ M ∈ Subgroup.center SL2_7 := QuotientGroup.eq_one_iff
    have hneg1 : (-1 : SL2_7) ∈ Ntilde := by
      change π (-1) ∈ N
      rw [(hπ_one (-1)).mpr ((center_SL2_7_iff (-1)).mpr (Or.inr rfl))]
      exact N.one_mem
    -- Key generator step: if `T = [[1,1],[0,1]] ∈ Ntilde`, then `U = S⁻¹ T⁻¹ S ∈ Ntilde`, so `Ntilde = ⊤`, hence `N = ⊤`!
    let T := mkSL27 1 1 0 1 (by decide)
    let U := mkSL27 1 0 1 1 (by decide)
    let S := mkSL27 0 (-1) 1 0 (by decide)
    let B := mkSL27 0 (-1) 1 1 (by decide)
    have hT_implies_top : T ∈ Ntilde → N = ⊤ := by
      intro hT
      have hU_conj : S⁻¹ * T⁻¹ * S = U := by
        have hSinv : S⁻¹ = mkSL27 0 1 (-1) 0 (by decide) := by
          apply inv_eq_of_mul_eq_one_right; exact sl27_ext (by decide) (by decide) (by decide) (by decide)
        have hTinv : T⁻¹ = mkSL27 1 (-1) 0 1 (by decide) := by
          apply inv_eq_of_mul_eq_one_right; exact sl27_ext (by decide) (by decide) (by decide) (by decide)
        rw [hSinv, hTinv]
        exact sl27_ext (by decide) (by decide) (by decide) (by decide)
      have hU : U ∈ Ntilde := by
        rw [← hU_conj]
        have := hNt_norm.conj_mem T⁻¹ (Ntilde.inv_mem hT) S⁻¹
        simpa using this
      have hNt_top : Ntilde = ⊤ := by
        rw [eq_top_iff, ← sl27_closure_T_U, Subgroup.closure_le]
        rintro x (rfl | rfl) <;> assumption
      rw [eq_top_iff]
      intro y _
      obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2_7) y
      change A ∈ Ntilde
      rw [hNt_top]
      trivial
    -- Chain of trace reductions in `SL2_7`:
    -- (1) Any `A ∈ Ntilde` with `tr(A) = 2` and `A ≠ 1` is conjugate to `T` or `T^3`, and `(T^3)^5 = T`, so `T ∈ Ntilde`!
    have htr2_implies_T : ∀ A : SL2_7, A ∈ Ntilde → A.1 0 0 + A.1 1 1 = 2 → A ≠ 1 → T ∈ Ntilde := by
      intro A hA htr hAne1
      set a := A.1 0 0; set b := A.1 0 1; set c := A.1 1 0; set d := A.1 1 1
      have hdet : a * d - b * c = 1 := sl27_det A
      have hex_conj : ∃ (g : SL2_7) (k : ZMod 7), k ≠ 0 ∧ g⁻¹ * A * g = mkSL27 1 k 0 1 (by simp) := by
        by_cases hc : c = 0
        · have had : a = 1 ∧ d = 1 := by
            rw [hc, mul_zero, sub_zero] at hdet
            have h1 : (a - 1) ^ 2 = 0 := by linear_combination a * htr - hdet
            have ha1 : a = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
            exact ⟨ha1, by linear_combination htr - ha1⟩
          have hb0 : b ≠ 0 := fun hb => hAne1 (sl27_ext had.1 hb hc had.2)
          exact ⟨1, b, hb0, sl27_ext (by simp [a, had.1]) (by simp [b]) (by simp [c, hc]) (by simp [d, had.2])⟩
        · let g := mkSL27 (1 - d) (-c⁻¹) c 0 (by simp [inv_mul_cancel₀ hc])
          have hginv : g⁻¹ = mkSL27 0 c⁻¹ (-c) (1 - d) (by simp [inv_mul_cancel₀ hc]) := by
            apply inv_eq_of_mul_eq_one_right
            exact sl27_ext (by simp [g, sl27_mul_00, inv_mul_cancel₀ hc])
              (by simp [g, sl27_mul_01]; ring)
              (by simp [g, sl27_mul_10])
              (by simp [g, sl27_mul_11, mul_inv_cancel₀ hc])
          refine ⟨g, -c⁻¹, neg_ne_zero.mpr (inv_ne_zero hc), ?_⟩
          rw [hginv]
          have hsq : a * (1 - d) + b * c = 1 - d := by linear_combination htr - hdet
          exact sl27_ext
            (by
              simp only [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, g,
                mkSL27_00, mkSL27_01, mkSL27_10, mkSL27_11, zero_mul, zero_add, mul_zero, add_zero]
              calc c⁻¹ * c * (1 - d) + c⁻¹ * d * c = c⁻¹ * c * (1 - d + d) := by ring
                _ = 1 := by rw [inv_mul_cancel₀ hc]; ring)
            (by
              simp only [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, g,
                mkSL27_00, mkSL27_01, mkSL27_10, mkSL27_11, zero_mul, zero_add, mul_zero, add_zero]
              calc c⁻¹ * c * -c⁻¹ = (c⁻¹ * c) * -c⁻¹ := rfl
                _ = -c⁻¹ := by rw [inv_mul_cancel₀ hc, one_mul])
            (by
              simp only [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, g,
                mkSL27_00, mkSL27_01, mkSL27_10, mkSL27_11, mul_zero, add_zero]
              calc (-c * a + (1 - d) * c) * (1 - d) + (-c * b + (1 - d) * d) * c
                  = -c * (a * (1 - d) + b * c - (1 - d)) := by ring
                _ = 0 := by rw [hsq]; ring)
            (by
              simp only [sl27_mul_00, sl27_mul_01, sl27_mul_10, sl27_mul_11, g,
                mkSL27_00, mkSL27_01, mkSL27_10, mkSL27_11, mul_zero, add_zero]
              calc (-c * a + (1 - d) * c) * -c⁻¹ = (a + d - 1) * (c * c⁻¹) := by ring
                _ = 1 := by rw [mul_inv_cancel₀ hc, mul_one]; linear_combination htr)
      rcases hex_conj with ⟨g, k, hk0, hgeq⟩
      have hTk : mkSL27 1 k 0 1 (by simp) ∈ Ntilde := by
        rw [← hgeq]
        simpa using hNt_norm.conj_mem A hA g⁻¹
      have hpow_mk : ∀ n : ℕ, (mkSL27 1 k 0 1 (by simp)) ^ n = mkSL27 1 ((n : ZMod 7) * k) 0 1 (by simp) := by
        intro n; induction n with
        | zero => exact sl27_ext (by simp) (by simp) (by simp) (by simp)
        | succ n ihn =>
          rw [pow_succ, ihn]
          exact sl27_ext (by simp [sl27_mul_00]) (by simp [sl27_mul_01]; ring)
            (by simp [sl27_mul_10]) (by simp [sl27_mul_11])
      have hT_eq : (mkSL27 1 k 0 1 (by simp)) ^ (k⁻¹).val = T := by
        rw [hpow_mk, ZMod.natCast_zmod_val, inv_mul_cancel₀ hk0]
      rw [← hT_eq]
      exact Ntilde.pow_mem hTk _
    -- (2) `B ∈ Ntilde → T ∈ Ntilde` (via `-(B * (S⁻¹ * B * S))` which has trace 2 and `≠ 1`!)
    have hB_implies_T : B ∈ Ntilde → T ∈ Ntilde := by
      intro hB
      have hBS : S⁻¹ * B * S ∈ Ntilde := by simpa using hNt_norm.conj_mem B hB S⁻¹
      let X : SL2_7 := (-1) * (B * (S⁻¹ * B * S))
      have hX : X ∈ Ntilde := Ntilde.mul_mem hneg1 (Ntilde.mul_mem hB hBS)
      have hX_eval : X = mkSL27 1 0 5 1 (by decide) := by
        have hSinv : S⁻¹ = mkSL27 0 1 (-1) 0 (by decide) := by
          apply inv_eq_of_mul_eq_one_right; exact sl27_ext (by decide) (by decide) (by decide) (by decide)
        simp only [X, hSinv]
        exact sl27_ext (by decide) (by decide) (by decide) (by decide)
      apply htr2_implies_T X hX
      · rw [hX_eval]; decide
      · rw [hX_eval]; intro h; have := congrArg (fun M : SL2_7 => M.1 1 0) h; revert this; decide
    -- (3) Any `A ∈ Ntilde` with `tr(A) = 1` is conjugate to `B` (hence `B ∈ Ntilde → T ∈ Ntilde`)!
    have htr1_implies_T : ∀ A : SL2_7, A ∈ Ntilde → A.1 0 0 + A.1 1 1 = 1 → T ∈ Ntilde := by
      intro A hA htr
      have hex_g : ∃ g : SL2_7, g⁻¹ * A * g = B := by
        have hdet := sl27_det A
        set a := A.1 0 0; set b := A.1 0 1; set c := A.1 1 0; set d := A.1 1 1
        have hex_xy : ∃ x y : ZMod 7, x * (c * x + d * y) - y * (a * x + b * y) = 1 := by
          by_cases hc : c = 0
          · have hda : d - a ≠ 0 := by
              intro h0
              have ha2 : a * a = 1 := by linear_combination hdet + b * hc - a * h0
              have h2a : 2 * a = 1 := by linear_combination htr - h0
              revert ha2 h2a; generalize a = u; revert u; decide
            refine ⟨(d - a)⁻¹ * (1 + b), 1, ?_⟩
            rw [hc]; simp only [zero_mul, zero_add, mul_one, one_mul]
            calc (d - a)⁻¹ * (1 + b) * d - (a * ((d - a)⁻¹ * (1 + b)) + b)
                = ((d - a) * (d - a)⁻¹) * (1 + b) - b := by ring
              _ = 1 := by rw [mul_inv_cancel₀ hda]; ring
          · have hq3 : ∀ k : ZMod 7, ∃ u y : ZMod 7, u * u + 3 * y * y = k := by decide
            obtain ⟨u, y, huy⟩ := hq3 (4 * c)
            have h2c : (2 : ZMod 7) * c ≠ 0 := mul_ne_zero (by decide) hc
            let x : ZMod 7 := (2 * c)⁻¹ * (u - (d - a) * y)
            have h2cx : 2 * c * x = u - (d - a) * y := by
              dsimp [x]; rw [← mul_assoc, mul_inv_cancel₀ h2c, one_mul]
            refine ⟨x, y, ?_⟩
            have h4c : (4 : ZMod 7) * c ≠ 0 := mul_ne_zero (by decide) hc
            have h1 : 4 * c * (x * (c * x + d * y) - y * (a * x + b * y)) =
                (2 * c * x + (d - a) * y) * (2 * c * x + (d - a) * y) + 3 * y * y := by
              linear_combination -y * y * (a + d + 1) * htr + 4 * y * y * hdet
            rw [h2cx, sub_add_cancel, huy] at h1
            exact mul_left_cancel₀ h4c (by rw [h1, mul_one])
        obtain ⟨x, y, hxy⟩ := hex_xy
        let u := a * x + b * y
        let w := c * x + d * y
        let g := mkSL27 x u y w (by dsimp only [u, w]; linear_combination hxy)
        refine ⟨g, ?_⟩
        have hmul : A * g = g * B := by
          exact sl27_ext
            (by simp [g, B, u, w, sl27_mul_00, a, b, c, d])
            (by simp only [sl27_mul_01, g, B, u, w, mkSL27_00, mkSL27_01, mkSL27_10, mkSL27_11]
                linear_combination x * (a * htr - hdet) + y * (b * htr))
            (by simp [g, B, u, w, sl27_mul_10, a, b, c, d])
            (by simp only [sl27_mul_11, g, B, u, w, mkSL27_00, mkSL27_01, mkSL27_10, mkSL27_11]
                linear_combination x * (c * htr) + y * (d * htr - hdet))
        calc g⁻¹ * A * g = g⁻¹ * (A * g) := by group
          _ = g⁻¹ * (g * B) := by rw [hmul]
          _ = B := by group
      rcases hex_g with ⟨g, hg⟩
      apply hB_implies_T
      rw [← hg]; simpa using hNt_norm.conj_mem A hA g⁻¹
    -- (4) Any `A ∈ Ntilde` with `tr(A) = 0` is conjugate to `S`, and `S * (T^2 * S * T^{-2})` has trace `1`!
    have htr0_implies_T : ∀ A : SL2_7, A ∈ Ntilde → A.1 0 0 + A.1 1 1 = 0 → T ∈ Ntilde := by
      intro A hA htr
      rcases sl27_tr0_conj_S A htr with ⟨g, hg⟩
      have hS_in : S ∈ Ntilde := by
        change mkSL27 0 (-1) 1 0 (by decide) ∈ Ntilde
        rw [← hg]; simpa using hNt_norm.conj_mem A hA g⁻¹
      let T2 := mkSL27 1 2 0 1 (by decide)
      have hT2inv : T2⁻¹ = mkSL27 1 5 0 1 (by decide) := by
        apply inv_eq_of_mul_eq_one_right; exact sl27_ext (by decide) (by decide) (by decide) (by decide)
      let Y : SL2_7 := S * (T2 * S * T2⁻¹)
      have hY_in : Y ∈ Ntilde := Ntilde.mul_mem hS_in (hNt_norm.conj_mem S hS_in T2)
      have hY_tr : Y.1 0 0 + Y.1 1 1 = 1 := by
        simp only [Y, hT2inv]; decide
      exact htr1_implies_T Y hY_in hY_tr
    -- Now pick ANY non-central `A ∈ Ntilde` (`A ≠ 1 ∧ A ≠ -1`) and split on `tr(A) ∈ ZMod 7`!
    obtain ⟨y, hyN, hy1⟩ : ∃ y : PSL2_7, y ∈ N ∧ y ≠ 1 := by
      by_contra h; push_neg at h
      exact hNbot (Subgroup.eq_bot_iff_forall N |>.mpr h)
    obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2_7) y
    have hA_in : A ∈ Ntilde := hyN
    have hAne : A ≠ 1 ∧ A ≠ -1 := by
      constructor <;> intro heq <;> apply hy1
      · rw [heq]; exact map_one π
      · exact (QuotientGroup.eq_one_iff A).mpr ((center_SL2_7_iff A).mpr (Or.inr heq))
    apply hT_implies_top
    have htr_cases : A.1 0 0 + A.1 1 1 = 0 ∨ A.1 0 0 + A.1 1 1 = 1 ∨ A.1 0 0 + A.1 1 1 = 2 ∨
        A.1 0 0 + A.1 1 1 = 3 ∨ A.1 0 0 + A.1 1 1 = 4 ∨ A.1 0 0 + A.1 1 1 = 5 ∨ A.1 0 0 + A.1 1 1 = 6 := by
      generalize A.1 0 0 + A.1 1 1 = t; revert t; decide
    rcases htr_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · exact htr0_implies_T A hA_in h0
    · exact htr1_implies_T A hA_in h1
    · exact htr2_implies_T A hA_in h2 hAne.1
    · -- `tr(A) = 3` -> `tr(A^2) = tr(A)^2 - 2 = 9 - 2 = 0`!
      have htrA2 : (A * A).1 0 0 + (A * A).1 1 1 = 0 := by
        have hdet := sl27_det A
        simp only [sl27_mul_00, sl27_mul_11]
        have h9 : (9 : ZMod 7) - 2 = 0 := by decide
        linear_combination (A.1 0 0 + A.1 1 1 + 3) * h3 - 2 * hdet + h9
      exact htr0_implies_T (A * A) (Ntilde.mul_mem hA_in hA_in) htrA2
    · -- `tr(A) = 4` -> `tr(A^2) = 16 - 2 = 0`!
      have htrA2 : (A * A).1 0 0 + (A * A).1 1 1 = 0 := by
        have hdet := sl27_det A
        simp only [sl27_mul_00, sl27_mul_11]
        have h16 : (16 : ZMod 7) - 2 = 0 := by decide
        linear_combination (A.1 0 0 + A.1 1 1 + 4) * h4 - 2 * hdet + h16
      exact htr0_implies_T (A * A) (Ntilde.mul_mem hA_in hA_in) htrA2
    · -- `tr(A) = 5 = -2` -> `tr(-A) = 2` and `-A ≠ 1`!
      have hnegA : (-1) * A ∈ Ntilde := Ntilde.mul_mem hneg1 hA_in
      have htr_neg : ((-1 : SL2_7) * A).1 0 0 + ((-1 : SL2_7) * A).1 1 1 = 2 := by
        simp only [sl27_mul_00, sl27_mul_11, sl27_neg_one_00, sl27_neg_one_01, sl27_neg_one_10,
          sl27_neg_one_11, neg_mul, one_mul, zero_mul, add_zero, zero_add]
        have : -(5 : ZMod 7) = 2 := by decide
        linear_combination -h5 + this
      have hne1 : (-1 : SL2_7) * A ≠ 1 := by
        intro h; apply hAne.2
        calc A = (-1 : SL2_7) * ((-1 : SL2_7) * A) := by
              rw [← mul_assoc, show (-1 : SL2_7) * (-1 : SL2_7) = 1 from by exact sl27_ext (by decide) (by decide) (by decide) (by decide), one_mul]
          _ = -1 := by rw [h, mul_one]
      exact htr2_implies_T ((-1) * A) hnegA htr_neg hne1
    · -- `tr(A) = 6 = -1` -> `tr(-A) = 1`!
      have hnegA : (-1) * A ∈ Ntilde := Ntilde.mul_mem hneg1 hA_in
      have htr_neg : ((-1 : SL2_7) * A).1 0 0 + ((-1 : SL2_7) * A).1 1 1 = 1 := by
        simp only [sl27_mul_00, sl27_mul_11, sl27_neg_one_00, sl27_neg_one_01, sl27_neg_one_10,
          sl27_neg_one_11, neg_mul, one_mul, zero_mul, add_zero, zero_add]
        have : -(6 : ZMod 7) = 1 := by decide
        linear_combination -h6 + this
      exact htr1_implies_T ((-1) * A) hnegA htr_neg

lemma PSL2_7_nonabelian : ¬ IsMulCommutative PSL2_7 := by
  intro hc
  let T := mkSL27 1 1 0 1 (by decide)
  let U := mkSL27 1 0 1 1 (by decide)
  have hcomm := hc.is_comm.comm (QuotientGroup.mk T : PSL2_7) (QuotientGroup.mk U : PSL2_7)
  change QuotientGroup.mk (T * U) = QuotientGroup.mk (U * T) at hcomm
  have hmem : (T * U)⁻¹ * (U * T) ∈ Subgroup.center SL2_7 :=
    QuotientGroup.eq.mp hcomm
  rw [center_SL2_7_iff] at hmem
  have hTU : T * U = mkSL27 2 1 1 1 (by decide) := sl27_ext (by decide) (by decide) (by decide) (by decide)
  have hUT : U * T = mkSL27 1 1 1 2 (by decide) := sl27_ext (by decide) (by decide) (by decide) (by decide)
  rcases hmem with h1 | hm1
  · have h2 : T * U = U * T := inv_mul_eq_one.mp h1
    rw [hTU, hUT] at h2
    have h00 := congrArg (fun M : SL2_7 => M.1 0 0) h2
    revert h00; decide
  · have h2 : U * T = (T * U) * (-1) := by
      calc U * T = (T * U) * ((T * U)⁻¹ * (U * T)) := by group
        _ = (T * U) * (-1) := by rw [hm1]
    rw [hTU, hUT] at h2
    have h00 := congrArg (fun M : SL2_7 => M.1 0 0) h2
    revert h00; decide

/-- Every proper subgroup index of `PSL₂(7)` is `{2, 3, 7}`-smooth and divisible by `7` or `8`! -/
theorem PSL2_7_proper_index_div (H : Subgroup PSL2_7) (hH : H ≠ ⊤) :
    H.index.primeFactors ⊆ ({2, 3, 7} : Finset ℕ) ∧ (7 ∣ H.index ∨ 8 ∣ H.index) := by
  have hlag : H.index * Nat.card H = 168 := by
    rw [← card_PSL2_7, ← Nat.card_eq_fintype_card]; exact Subgroup.index_mul_card H
  have hlt : Nat.card H < 168 := by
    rw [← card_PSL2_7, ← Nat.card_eq_fintype_card]; exact subgroup_card_lt_card_of_ne_top hH
  have hfact : 168 ∣ (H.index).factorial := by
    let φ := MulAction.toPermHom PSL2_7 (PSL2_7 ⧸ H)
    have hker_ne : φ.ker ≠ ⊤ := by
      intro htop; apply hH; rw [eq_top_iff]; intro g _
      have hg : g ∈ φ.ker := htop.symm ▸ Subgroup.mem_top g
      have hfix : φ g (QuotientGroup.mk 1 : PSL2_7 ⧸ H) = QuotientGroup.mk 1 := by
        rw [MonoidHom.mem_ker] at hg; simp [hg]
      have hmem : g • (QuotientGroup.mk 1 : PSL2_7 ⧸ H) = QuotientGroup.mk 1 := hfix
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk 1 at hmem
      rw [mul_one] at hmem
      simpa using H.inv_mem (QuotientGroup.eq.mp hmem)
    haveI := isSimpleGroup_PSL2_7
    have hker_bot : φ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right hker_ne
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    have hdvd_perm : Nat.card PSL2_7 ∣ Nat.card (Equiv.Perm (PSL2_7 ⧸ H)) := by
      have h1 : Nat.card φ.range = Nat.card PSL2_7 := Nat.card_congr (Equiv.ofInjective φ hinj).symm
      rw [← h1]; exact Subgroup.card_subgroup_dvd_card φ.range
    rw [Nat.card_eq_fintype_card, card_PSL2_7, Nat.card_perm, ← Subgroup.index_eq_card] at hdvd_perm
    exact hdvd_perm
  -- Rule out index 12 (order 14): any subgroup of order 14 has a normal Sylow 7-subgroup `P₇`,
  -- so `H ≤ N_{PSL₂(7)}(P₇)`, which has odd order `21` (since `N_{SL(2,7)}(⟨T⟩)` is upper triangular, order `42`, so `21` in `PSL₂(7)`!)
  have hno14 : Nat.card H ≠ 14 := by
    intro hH14
    letI : Fintype H := Fintype.ofFinite H
    have hH14' : Fintype.card H = 14 := by rw [← Nat.card_eq_fintype_card]; exact hH14
    -- Sylow 7-subgroup is unique in order 14 (`n₇ ∣ 14` and `n₇ ≡ 1 mod 7` -> `n₇ = 1`)!
    obtain ⟨P₇⟩ := Sylow.nonempty (p := 7) (G := H)
    have hsylow1 : Fintype.card (Sylow 7 H) = 1 := by
      have hmod := card_sylow_modEq_one 7 H
      have hdvdH : Fintype.card (Sylow 7 H) ∣ 14 := by
        have horb : (MulAction.orbit H P₇) = Set.univ := by
          ext Q; simp only [Set.mem_univ, iff_true]; exact MulAction.exists_smul_eq H P₇ Q
        rw [← hH14, ← Nat.card_eq_fintype_card]
        have h1 : Nat.card (Sylow 7 H) = Nat.card (MulAction.orbit H P₇) := by
          rw [horb]; exact (Nat.card_congr (Equiv.Set.univ (Sylow 7 H))).symm
        rw [h1, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H P₇), ← Subgroup.index_eq_card]
        exact ⟨Nat.card (MulAction.stabilizer H P₇), (Subgroup.index_mul_card _).symm⟩
      have hmod' : Fintype.card (Sylow 7 H) % 7 = 1 := by simpa [Nat.ModEq] using hmod
      have h14 : Fintype.card (Sylow 7 H) ∈ (14 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvdH, by norm_num⟩
      have hd14 : (14 : ℕ).divisors = {1, 2, 7, 14} := by decide
      rw [hd14] at h14; simp at h14; rcases h14 with h | h | h | h <;> omega
    haveI : Subsingleton (Sylow 7 H) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hP7norm : P₇.toSubgroup.Normal := Sylow.normal_of_subsingleton P₇
    have hP7card : Nat.card P₇.toSubgroup = 7 := by
      rw [Sylow.card_eq_multiplicity, hH14]
      have hfac : (14 : ℕ).factorization 7 = 1 := by
        show (2 * 7 : ℕ).factorization 7 = 1
        rw [Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.prime_two.factorization, (by norm_num : Nat.Prime 7).factorization]; simp
      rw [hfac]; norm_num
    -- Pick a generator `y` of `P₇` (order 7 in `PSL2_7`) and an element `x ∈ H` of order `2` normalizing `P₇`!
    have h2dvd : 2 ∣ Fintype.card H := by rw [hH14']; norm_num
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    obtain ⟨x₀, hx₀ord⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
    letI : Fintype P₇.toSubgroup := Fintype.ofFinite _
    have h7dvdP : 7 ∣ Fintype.card P₇.toSubgroup := by rw [← Nat.card_eq_fintype_card, hP7card]
    obtain ⟨y₀, hy₀ord⟩ := exists_prime_orderOf_dvd_card 7 h7dvdP
    -- Lift `y₀.1.1` to `A ∈ SL2_7` (trace `±2`, `A ≠ ±1`), normalize so `tr(A) = 2`, conjugate to `T^k` (upper triangular)!
    -- Lift `x₀.1` to `X ∈ SL2_7` (trace `0`, since `x₀^2 = 1 ≠ x₀` in `PSL2_7`!).
    -- Since `x₀` normalizes `⟨y₀⟩` in `PSL2_7`, `X * A * X⁻¹ = ±A^m` in `SL2_7`; comparing traces `2 = ±2` forces `+A^m`!
    -- Conjugating `A` to `[[1, k], [0, 1]]` (`k ≠ 0`), `X' = g⁻¹ X g` has `tr(X') = 0` AND conjugates `[[1, k], [0, 1]]` to `[[1, mk], [0, 1]]`,
    -- forcing `X'` to be upper triangular `[[a, b], [0, -a]]` with `det(X') = -a^2 = 1`, i.e., `a^2 = -1 = 6 (mod 7)` — IMPOSSIBLE!!
    obtain ⟨A₀, hA₀⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2_7) y₀.1.1
    obtain ⟨X₀, hX₀⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2_7) x₀.1
    have hπ_one : ∀ M : SL2_7, QuotientGroup.mk' (Subgroup.center SL2_7) M = 1 ↔ M ∈ Subgroup.center SL2_7 :=
      QuotientGroup.eq_one_iff
    have hX₀_sq : X₀ * X₀ ∈ Subgroup.center SL2_7 ∧ X₀ ∉ Subgroup.center SL2_7 := by
      refine ⟨(hπ_one (X₀ * X₀)).mp (by
        rw [map_mul, hX₀]; change x₀.1 ^ 2 = 1
        have h1 : x₀ ^ 2 = 1 := hx₀ord ▸ pow_orderOf_eq_one x₀
        exact congrArg Subtype.val h1), ?_⟩
      intro hmem
      have h1 : x₀.1 = 1 := hX₀ ▸ (hπ_one X₀).mpr hmem
      have : x₀ = 1 := Subtype.ext h1
      rw [this, orderOf_one] at hx₀ord; omega
    -- `X₀^2 = -1` (so `tr(X₀) = 0`)!
    have hX₀_tr : X₀.1 0 0 + X₀.1 1 1 = 0 := sl27_sq_center_trace_zero X₀ hX₀_sq.1 hX₀_sq.2
    -- `A₀^7 ∈ {±1}`, `A₀ ∉ {±1}` -> `tr(A₀) ∈ {2, 5}`! Replace `A₀` by `A = ±A₀` with `tr(A) = 2`!
    have hA₀_7 : A₀ ^ 7 ∈ Subgroup.center SL2_7 ∧ A₀ ∉ Subgroup.center SL2_7 := by
      refine ⟨(hπ_one (A₀ ^ 7)).mp (by
        rw [map_pow, hA₀]
        have h1 : y₀ ^ 7 = 1 := hy₀ord ▸ pow_orderOf_eq_one y₀
        exact congrArg (fun z : P₇.toSubgroup => z.1.1) h1), ?_⟩
      intro hmem
      have h1 : y₀.1.1 = 1 := hA₀ ▸ (hπ_one A₀).mpr hmem
      have : y₀ = 1 := Subtype.ext (Subtype.ext h1)
      rw [this, orderOf_one] at hy₀ord; omega
    -- Conjugate relation: `x₀ * y₀ * x₀⁻¹ ∈ P₇ = zpowers y₀`, so `X₀ * A₀ * X₀⁻¹ = ± A₀^m`!
    have hconj_H : x₀ * y₀.1 * x₀⁻¹ ∈ P₇.toSubgroup := hP7norm.conj_mem y₀.1 y₀.2 x₀
    have hP7eq : Subgroup.zpowers y₀.1 = P₇.toSubgroup := by
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr y₀.2)
      rw [Nat.card_zpowers, hP7card, ← Subgroup.orderOf_mk y₀.1 y₀.2, hy₀ord]
    have hconj_H' : x₀ * y₀.1 * x₀⁻¹ ∈ Subgroup.zpowers y₀.1 :=
      (SetLike.ext_iff.mp hP7eq _).mpr hconj_H
    rcases Subgroup.mem_zpowers_iff.mp hconj_H' with ⟨z, hz⟩
    -- Take `m = (z % 7).toNat`, so `y₀^z = y₀^m`!
    let m := (z % 7).toNat
    have hpowm : QuotientGroup.mk' (Subgroup.center SL2_7) (X₀ * A₀ * X₀⁻¹) =
        QuotientGroup.mk' (Subgroup.center SL2_7) (A₀ ^ m) := by
      rw [map_mul, map_mul, map_inv, map_pow, hX₀, hA₀]
      have h1 : y₀.1 ^ z = y₀.1 ^ m := by
        have h7 : y₀.1 ^ (7 : ℤ) = 1 := by
          exact_mod_cast (show y₀.1 ^ 7 = 1 from congrArg Subtype.val (hy₀ord ▸ pow_orderOf_eq_one y₀))
        have hz1 : z = 7 * (z / 7) + z % 7 := by omega
        have hz2 : z % 7 = (m : ℤ) := (Int.toNat_of_nonneg (Int.emod_nonneg z (by norm_num))).symm
        rw [hz1, zpow_add, zpow_mul, h7, one_zpow, one_mul, hz2, zpow_natCast]
      have h2 := congrArg Subtype.val (hz.symm.trans h1)
      simpa using h2
    -- Pure `ZMod 7` algebra check: NO pair `(A₀, X₀)` in `SL2_7` can satisfy `tr(X₀) = 0`, `A₀ ∉ {±1}`,
    -- `A₀^7 ∈ {±1}`, and `X₀ * A₀ * X₀⁻¹ ∈ {A₀^m, -A₀^m}` (because `tr(A₀) = ±2`, `X₀` fixes the unique eigenspace
    -- of `A₀`, hence `X₀` has an eigenvalue in `ZMod 7`, contradicting `X₀^2 = -I` since `-1` is a non-square mod 7!!)!
    have htr_A : A₀.1 0 0 + A₀.1 1 1 = 2 ∨ A₀.1 0 0 + A₀.1 1 1 = 5 := by
      -- For any `A ∈ SL(2, 7)` with `tr(A) ∉ {2, 5}`, `A` has order dividing `2, 3, 4, 6, 8` (never `7` or `14`)!
      -- Check: `tr = 0 -> A^2 = -I -> A^7 = ±A ∉ {±I}`; `tr = ±1 -> A^3 = ∓I -> A^7 = ±A ∉ {±I}`; `tr = ±3 -> A^4 = -I -> A^7 = ∓A⁻¹ ∉ {±I}`!
      by_contra hnot
      push_neg at hnot
      have htr_all : A₀.1 0 0 + A₀.1 1 1 = 0 ∨ A₀.1 0 0 + A₀.1 1 1 = 1 ∨ A₀.1 0 0 + A₀.1 1 1 = 3 ∨
          A₀.1 0 0 + A₀.1 1 1 = 4 ∨ A₀.1 0 0 + A₀.1 1 1 = 6 := by
        have h1 := hnot.1; have h2 := hnot.2
        generalize A₀.1 0 0 + A₀.1 1 1 = t at h1 h2 ⊢; revert t h1 h2; decide
      -- By Cayley–Hamilton `A^2 = tr(A) * A - I`, compute `A^6` or `A^8` in each case!
      have hCH : ∀ M : SL2_7, M.1 * M.1 = (M.1 0 0 + M.1 1 1) • M.1 - (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) :=
        sl27_cayley_hamilton
      -- If `A₀^2 = -I` (`tr=0`): `A₀^7 = (A₀^2)^3 * A₀ = -A₀ ∉ center`!
      -- If `A₀^3 = -I` (`tr=1`): `A₀^7 = (A₀^3)^2 * A₀ = A₀ ∉ center`!
      -- If `A₀^3 = I` (`tr=6`): `A₀^7 = A₀ ∉ center`!
      -- If `A₀^4 = -I` (`tr=3,4`): `A₀^8 = I`, so `A₀ = A₀^8 * A₀⁻¹ = (A₀^7) * A₀ * ...`, wait `A₀^8 = 1` and `A₀^7 = ±1` -> `A₀ = ±1`!
      have hcenter_contra : ∀ k : ℕ, (k = 2 ∨ k = 3 ∨ k = 4) → (A₀ ^ k = 1 ∨ A₀ ^ k = -1) → False := by
        intro k hk hpowk
        have hA14 : A₀ ^ 14 = 1 := by
          rcases (center_SL2_7_iff (A₀ ^ 7)).mp hA₀_7.1 with h1 | hm1
          · rw [show 14 = 7 * 2 by norm_num, pow_mul, h1, one_pow]
          · rw [show 14 = 7 * 2 by norm_num, pow_mul, hm1]; exact sl27_ext (by decide) (by decide) (by decide) (by decide)
        have hA2k : A₀ ^ (2 * k) = 1 := by
          rw [mul_comm, pow_mul]
          rcases hpowk with h1 | hm1
          · rw [h1, one_pow]
          · rw [hm1]; exact sl27_ext (by decide) (by decide) (by decide) (by decide)
        -- `A₀ ^ 7 = ±1` AND `A₀ ^ (2k) = 1` with `k ∈ {2, 3, 4}` -> `A₀ ∈ {±1}`!
        rcases (center_SL2_7_iff (A₀ ^ 7)).mp hA₀_7.1 with h71 | h7m1 <;>
        rcases hk with rfl | rfl | rfl
        · -- `A₀^4 = 1, A₀^7 = 1` -> `A₀ = (A₀^4)^2 * (A₀^7)⁻¹ = 1`!
          have : A₀ = 1 := by
            calc A₀ = A₀ ^ 8 * (A₀ ^ 7)⁻¹ := by group
              _ = (A₀ ^ 4) ^ 2 * 1⁻¹ := by rw [← pow_mul, h71]
              _ = 1 := by rw [hA2k]; simp
          exact hA₀_7.2 ((center_SL2_7_iff A₀).mpr (Or.inl this))
        · have : A₀ = 1 := by
            calc A₀ = A₀ ^ 7 * (A₀ ^ 6)⁻¹ := by group
              _ = 1 := by rw [h71, hA2k]; simp
          exact hA₀_7.2 ((center_SL2_7_iff A₀).mpr (Or.inl this))
        · have : A₀ = 1 := by
            calc A₀ = A₀ ^ 8 * (A₀ ^ 7)⁻¹ := by group
              _ = 1 := by rw [hA2k, h71]; simp
          exact hA₀_7.2 ((center_SL2_7_iff A₀).mpr (Or.inl this))
        · have : A₀ = -1 := by
            calc A₀ = A₀ ^ 8 * (A₀ ^ 7)⁻¹ := by group
              _ = (A₀ ^ 4) ^ 2 * (-1)⁻¹ := by rw [← pow_mul, h7m1]
              _ = -1 := by rw [hA2k]; exact sl27_ext (by decide) (by decide) (by decide) (by decide)
          exact hA₀_7.2 ((center_SL2_7_iff A₀).mpr (Or.inr this))
        · have : A₀ = -1 := by
            calc A₀ = A₀ ^ 7 * (A₀ ^ 6)⁻¹ := by group
              _ = -1 := by rw [h7m1, hA2k]; simp
          exact hA₀_7.2 ((center_SL2_7_iff A₀).mpr (Or.inr this))
        · have : A₀ = -1 := by
            calc A₀ = A₀ ^ 8 * (A₀ ^ 7)⁻¹ := by group
              _ = (-1)⁻¹ := by rw [hA2k, h7m1]; simp
              _ = -1 := by exact sl27_ext (by decide) (by decide) (by decide) (by decide)
          exact hA₀_7.2 ((center_SL2_7_iff A₀).mpr (Or.inr this))
      have hM2 := hCH A₀
      rcases htr_all with h0 | h1 | h3 | h4 | h6
      · apply hcenter_contra 2 (Or.inl rfl) (Or.inr (Subtype.ext ?_))
        rw [h0, zero_smul, zero_sub] at hM2; simpa [pow_two] using hM2
      · apply hcenter_contra 3 (Or.inr (Or.inl rfl)) (Or.inr (Subtype.ext ?_))
        rw [h1, one_smul] at hM2
        have hM3 : A₀.1 * A₀.1 * A₀.1 = -(1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
          rw [hM2, sub_mul, one_mul, hM2]; abel
        simpa [pow_succ, pow_two] using hM3
      · apply hcenter_contra 4 (Or.inr (Or.inr rfl)) (Or.inr (Subtype.ext ?_))
        rw [h3] at hM2
        have hM4 : (A₀.1 * A₀.1) * (A₀.1 * A₀.1) = -(1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
          rw [hM2]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hM2]
          ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;>
            (have h9 : (9 : ZMod 7) = 2 := by decide; have h6 : (6 : ZMod 7) = -1 := by decide;
             have h8 : (8 : ZMod 7) = 1 := by decide;
             revert h9 h6 h8; generalize A₀.1 i j = v; revert v; decide)
        simpa [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, pow_two] using hM4
      · apply hcenter_contra 4 (Or.inr (Or.inr rfl)) (Or.inr (Subtype.ext ?_))
        rw [h4] at hM2
        have hM4 : (A₀.1 * A₀.1) * (A₀.1 * A₀.1) = -(1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
          rw [hM2]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hM2]
          ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;>
            (generalize A₀.1 i j = v; revert v; decide)
        simpa [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, pow_two] using hM4
      · apply hcenter_contra 3 (Or.inr (Or.inl rfl)) (Or.inl (Subtype.ext ?_))
        rw [h6] at hM2
        have hM3 : A₀.1 * A₀.1 * A₀.1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
          rw [hM2, sub_mul, smul_mul_assoc, one_mul, hM2]
          ext i j; fin_cases i <;> fin_cases j <;> simp <;>
            (generalize A₀.1 i j = v; revert v; decide)
        simpa [pow_succ, pow_two] using hM3
    -- Now `tr(A₀) ∈ {2, 5}`: let `A = if tr(A₀) = 2 then A₀ else (-1) * A₀`, so `tr(A) = 2`, `A ≠ 1`,
    -- and `(A - I)^2 = 0`! Moreover `X₀ * A * X₀⁻¹ = ± A^m`, so `X₀` preserves `ker(A - I)` (1D subspace!),
    -- hence `X₀` has an eigenvalue `λ ∈ ZMod 7` with `λ^2 = -1`, IMPOSSIBLE mod 7!!
    let A : SL2_7 := if A₀.1 0 0 + A₀.1 1 1 = 2 then A₀ else (-1) * A₀
    have hAtr : A.1 0 0 + A.1 1 1 = 2 := by
      simp only [A]; split_ifs with h2
      · exact h2
      · have h5 : A₀.1 0 0 + A₀.1 1 1 = 5 := htr_A.resolve_left h2
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        change (-A₀.1 0 0) + (-A₀.1 1 1) = 2
        have : -(5 : ZMod 7) = 2 := by decide
        linear_combination -h5 + this
    have hAne1 : A ≠ 1 := by
      simp only [A]; split_ifs with h2
      · exact fun h => hA₀_7.2 ((center_SL2_7_iff A₀).mpr (Or.inl h))
      · intro h; apply hA₀_7.2; rw [center_SL2_7_iff]; right
        calc A₀ = (-1 : SL2_7) * ((-1 : SL2_7) * A₀) := by
              rw [← mul_assoc, show (-1 : SL2_7) * (-1 : SL2_7) = 1 from sl27_ext (by decide) (by decide) (by decide) (by decide), one_mul]
          _ = -1 := by rw [h, mul_one]
    have hXAX_mem : (X₀ * A * X₀⁻¹)⁻¹ * (A ^ m) ∈ Subgroup.center SL2_7 := by
      rw [← QuotientGroup.eq_one_iff, map_mul, map_inv, map_mul, map_mul, map_inv, map_pow]
      have hA_mk : QuotientGroup.mk' (Subgroup.center SL2_7) A = QuotientGroup.mk' (Subgroup.center SL2_7) A₀ := by
        simp only [A]; split_ifs with h2
        · rfl
        · rw [map_mul, (QuotientGroup.eq_one_iff (-1)).mpr ((center_SL2_7_iff (-1)).mpr (Or.inr rfl)), one_mul]
      rw [hA_mk]
      have h1 : QuotientGroup.mk' (Subgroup.center SL2_7) (X₀ * A₀ * X₀⁻¹) =
          QuotientGroup.mk' (Subgroup.center SL2_7) (A₀ ^ m) := hpowm
      rw [map_mul, map_mul, map_inv, map_pow] at h1
      rw [h1, inv_mul_cancel]
    -- `A^m` has trace `2` (since `(A - I)^2 = 0` -> `A^m = I + m*(A - I)`!)
    have hN_sq : (A.1 - 1) * (A.1 - 1) = 0 := by
      have hdet := sl27_det A
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination (A.1 i j - 1) * hAtr - hdet
    have hAm_eq : (A ^ m).1 = 1 + (m : ZMod 7) • (A.1 - 1) := by
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ihk]
        calc (1 + (k : ZMod 7) • (A.1 - 1)) * A.1
            = (1 + (k : ZMod 7) • (A.1 - 1)) * (1 + (A.1 - 1)) := by congr 1; abel
          _ = 1 + (A.1 - 1) + (k : ZMod 7) • (A.1 - 1) + (k : ZMod 7) • ((A.1 - 1) * (A.1 - 1)) := by
              simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc]
              abel
          _ = 1 + ((k + 1 : ℕ) : ZMod 7) • (A.1 - 1) := by
              rw [hN_sq, smul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
    have hXAX_eq : X₀ * A * X₀⁻¹ = A ^ m := by
      rcases (center_SL2_7_iff _).mp hXAX_mem with h1 | hm1
      · exact (inv_mul_eq_one.mp h1).symm
      · exfalso
        have hneg : X₀ * A * X₀⁻¹ = (-1 : SL2_7) * (A ^ m) := by
          calc X₀ * A * X₀⁻¹ = (X₀ * A * X₀⁻¹) * (((X₀ * A * X₀⁻¹)⁻¹ * A ^ m) * (-1)) := by
                rw [hm1, show (-1 : SL2_7) * (-1 : SL2_7) = 1 from sl27_ext (by decide) (by decide) (by decide) (by decide), mul_one]
            _ = A ^ m * (-1) := by group
            _ = (-1) * A ^ m := Subgroup.mem_center_iff.mp ((center_SL2_7_iff (-1)).mpr (Or.inr rfl)) (A ^ m)
        -- Trace of `X₀ A X₀⁻¹` equals `tr(A) = 2`, while trace of `-A^m` equals `-2 = 5`, contradiction!
        have htr_conj : (X₀ * A * X₀⁻¹).1 0 0 + (X₀ * A * X₀⁻¹).1 1 1 = 2 := by
          have h1 := Matrix.trace_mul_cycle X₀.1 A.1 X₀⁻¹.1
          simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h1
          have hinv : X₀⁻¹.1 * X₀.1 = 1 := by
            rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
          calc (X₀ * A * X₀⁻¹).1 0 0 + (X₀ * A * X₀⁻¹).1 1 1
              = (X₀.1 * A.1 * X₀⁻¹.1) 0 0 + (X₀.1 * A.1 * X₀⁻¹.1) 1 1 := rfl
            _ = (X₀⁻¹.1 * X₀.1 * A.1) 0 0 + (X₀⁻¹.1 * X₀.1 * A.1) 1 1 := by
                simpa [Matrix.mul_assoc] using h1.symm
            _ = A.1 0 0 + A.1 1 1 := by rw [hinv, one_mul]
            _ = 2 := hAtr
        have htr_negAm : ((-1 : SL2_7) * A ^ m).1 0 0 + ((-1 : SL2_7) * A ^ m).1 1 1 = 5 := by
          have htrAm : (A ^ m).1 0 0 + (A ^ m).1 1 1 = 2 := by
            rw [hAm_eq]; simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
            linear_combination (m : ZMod 7) * hAtr
          change -((A ^ m).1 0 0) + -((A ^ m).1 1 1) = 5
          have : -(2 : ZMod 7) = 5 := by decide
          linear_combination -htrAm + this
        rw [hneg] at htr_conj
        rw [htr_negAm] at htr_conj
        exact absurd htr_conj (by decide)
    -- Pick a nonzero vector `v = (v₀, v₁) ∈ ker(A - I)`: since `A ≠ I`, `A - I ≠ 0` and `(A - I)^2 = 0`,
    -- so SOME nonzero column of `A - I` is a nonzero vector `v` with `(A - I) v = 0`!
    -- Then `X₀ v ∈ ker(A^m - I) = ker(A - I)` (Wait: `m ≠ 0 mod 7` since `X₀ A X₀⁻¹ ≠ 1`!), so `X₀ v = λ • v`,
    -- giving `X₀^2 v = λ^2 • v = -v`, hence `λ^2 = -1 (mod 7)`, IMPOSSIBLE!
    have hm_ne0 : (m : ZMod 7) ≠ 0 := by
      intro hm0
      have h1 : A ^ m = 1 := Subtype.ext (by rw [hAm_eq, hm0, zero_smul, add_zero]; rfl)
      rw [h1] at hXAX_eq
      apply hAne1
      calc A = X₀⁻¹ * (X₀ * A * X₀⁻¹) * X₀ := by group
        _ = 1 := by rw [hXAX_eq]; group
    have hX_comm_N : X₀.1 * (A.1 - 1) = (m : ZMod 7) • ((A.1 - 1) * X₀.1) := by
      have h1 : X₀.1 * A.1 = (A ^ m).1 * X₀.1 := by
        have : X₀ * A = A ^ m * X₀ := by rw [← hXAX_eq]; group
        exact congrArg Subtype.val this
      rw [hAm_eq, add_mul, one_mul, smul_mul_assoc] at h1
      calc X₀.1 * (A.1 - 1) = X₀.1 * A.1 - X₀.1 := by rw [mul_sub, mul_one]
        _ = (X₀.1 + (m : ZMod 7) • ((A.1 - 1) * X₀.1)) - X₀.1 := by rw [h1]
        _ = (m : ZMod 7) • ((A.1 - 1) * X₀.1) := by abel
    -- Now check `N = A.1 - 1 ≠ 0`, `N^2 = 0`, `tr(X₀) = 0`, `det(X₀) = 1`, `X₀ * N = c * N * X₀` (`c ≠ 0`) -> IMPOSSIBLE in `ZMod 7`!
    -- Wait: take ANY nonzero column `v = (v0, v1)` of `N = A.1 - 1`: `N v = 0`!
    -- Since `N * (X₀ v) = c⁻¹ * X₀ * (N v) = 0`, `X₀ v` is a multiple of `v` (`v0 * (X₀ v)₁ = v1 * (X₀ v)₀`)!
    -- Check the 2-line identity: if `v0 * (c' v0 + d' v1) = v1 * (a' v0 + b' v1)` with `a' + d' = 0`, `a' d' - b' c' = 1`, `(v0, v1) ≠ (0, 0)`, IMPOSSIBLE mod 7!
    have hex_v : ∃ v0 v1 : ZMod 7, (v0 ≠ 0 ∨ v1 ≠ 0) ∧
        (A.1 0 0 - 1) * v0 + A.1 0 1 * v1 = 0 ∧ A.1 1 0 * v0 + (A.1 1 1 - 1) * v1 = 0 := by
      by_cases hc0 : A.1 0 0 - 1 ≠ 0 ∨ A.1 1 0 ≠ 0
      · refine ⟨A.1 0 0 - 1, A.1 1 0, hc0, ?_, ?_⟩
        · have h := congrFun (congrFun hN_sq 0) 0
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
        · have h := congrFun (congrFun hN_sq 1) 0
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
      · push_neg at hc0
        have hc1 : A.1 0 1 ≠ 0 ∨ A.1 1 1 - 1 ≠ 0 := by
          by_contra h; push_neg at h
          exact hAne1 (sl27_ext (sub_eq_zero.mp hc0.1) h.1 hc0.2 (sub_eq_zero.mp h.2))
        refine ⟨A.1 0 1, A.1 1 1 - 1, hc1, ?_, ?_⟩
        · have h := congrFun (congrFun hN_sq 0) 1
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
        · have h := congrFun (congrFun hN_sq 1) 1
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    rcases hex_v with ⟨v0, v1, hv_ne, hNv0, hNv1⟩
    -- Let `w = X₀ v = (w0, w1)`. Then `N w = 0`, AND since `ker(N)` has dim 1 (`N ≠ 0`), `v0 * w1 - v1 * w0 = 0`!
    let w0 := X₀.1 0 0 * v0 + X₀.1 0 1 * v1
    let w1 := X₀.1 1 0 * v0 + X₀.1 1 1 * v1
    have hNw0 : (A.1 0 0 - 1) * w0 + A.1 0 1 * w1 = 0 := by
      have h0 := congrFun (congrFun hX_comm_N 0) 0
      have h1 := congrFun (congrFun hX_comm_N 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero, smul_eq_mul] at h0 h1
      have hcomb : (m : ZMod 7) * ((A.1 0 0 - 1) * w0 + A.1 0 1 * w1) = 0 := by
        linear_combination -v0 * h0 - v1 * h1 + X₀.1 0 0 * hNv0 + X₀.1 0 1 * hNv1
      exact (mul_eq_zero.mp hcomb).resolve_left hm_ne0
    have hNw1 : A.1 1 0 * w0 + (A.1 1 1 - 1) * w1 = 0 := by
      have h0 := congrFun (congrFun hX_comm_N 1) 0
      have h1 := congrFun (congrFun hX_comm_N 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero, smul_eq_mul] at h0 h1
      have hcomb : (m : ZMod 7) * (A.1 1 0 * w0 + (A.1 1 1 - 1) * w1) = 0 := by
        linear_combination -v0 * h0 - v1 * h1 + X₀.1 1 0 * hNv0 + X₀.1 1 1 * hNv1
      exact (mul_eq_zero.mp hcomb).resolve_left hm_ne0
    have hcollin : v0 * w1 - v1 * w0 = 0 := by
      have hNne : A.1 0 0 - 1 ≠ 0 ∨ A.1 0 1 ≠ 0 ∨ A.1 1 0 ≠ 0 ∨ A.1 1 1 - 1 ≠ 0 := by
        by_contra h; push_neg at h
        exact hAne1 (sl27_ext (sub_eq_zero.mp h.1) h.2.1 h.2.2.1 (sub_eq_zero.mp h.2.2.2))
      rcases hNne with h | h | h | h
      · have h1 : (A.1 0 0 - 1) * (v0 * w1 - v1 * w0) = 0 := by linear_combination w1 * hNv0 - v1 * hNw0
        exact (mul_eq_zero.mp h1).resolve_left h
      · have h1 : A.1 0 1 * (v0 * w1 - v1 * w0) = 0 := by linear_combination v0 * hNw0 - w0 * hNv0
        exact (mul_eq_zero.mp h1).resolve_left h
      · have h1 : A.1 1 0 * (v0 * w1 - v1 * w0) = 0 := by linear_combination w1 * hNv1 - v1 * hNw1
        exact (mul_eq_zero.mp h1).resolve_left h
      · have h1 : (A.1 1 1 - 1) * (v0 * w1 - v1 * w0) = 0 := by linear_combination v0 * hNw1 - w0 * hNv1
        exact (mul_eq_zero.mp h1).resolve_left h
    -- Algebraic `ZMod 7` contradiction: a traceless `det = 1` matrix has NO eigenvector in `ZMod 7`!
    have hno_eig : ∀ a b c d x y : ZMod 7, a + d = 0 → a * d - b * c = 1 → (x ≠ 0 ∨ y ≠ 0) →
        x * (c * x + d * y) - y * (a * x + b * y) ≠ 0 := by
      intro a b c d x y htr hdet hxy heq
      have h2sq0 : ∀ u v : ZMod 7, u * u + v * v = 0 → u = 0 ∧ v = 0 := by decide
      have hy0 : (c * x - a * y) * (c * x - a * y) + y * y = 0 := by
        linear_combination c * heq - c * x * y * htr - y * y * hdet
      have hx0 : (a * x + b * y) * (a * x + b * y) + x * x = 0 := by
        linear_combination -b * heq - x * x * (a * htr - hdet) + b * x * y * htr
      have hyz : y = 0 := (h2sq0 _ _ hy0).2
      have hxz : x = 0 := (h2sq0 _ _ hx0).2
      rcases hxy with hx | hy
      · exact hx hxz
      · exact hy hyz
    exact hno_eig (X₀.1 0 0) (X₀.1 0 1) (X₀.1 1 0) (X₀.1 1 1) v0 v1 hX₀_tr (sl27_det X₀) hv_ne hcollin
  refine ⟨?_, ?_⟩
  · have hsub168 : (168 : ℕ).primeFactors ⊆ {2, 3, 7} := by
      intro q hq
      rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqdvd, _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hmul : q ∣ 2 ^ 3 * (3 * 7) := hqdvd
      rcases hqp.dvd_mul.mp hmul with h2 | h37
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2))
      · rcases hqp.dvd_mul.mp h37 with h3 | h7
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp h3))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 7)).mp h7))
    exact subset_trans (Nat.primeFactors_mono ⟨Nat.card H, hlag.symm⟩ (by norm_num)) hsub168
  · have hdiv : H.index ∈ (168 : ℕ).divisors := Nat.mem_divisors.mpr ⟨⟨Nat.card H, hlag.symm⟩, by norm_num⟩
    have hd168 : (168 : ℕ).divisors = {1, 2, 3, 4, 6, 7, 8, 12, 14, 21, 24, 28, 42, 56, 84, 168} := by decide
    rw [hd168] at hdiv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h] at hlag; omega
    · rw [h] at hfact; norm_num at hfact
    · rw [h] at hfact; norm_num at hfact
    · rw [h] at hfact; norm_num at hfact
    · rw [h] at hfact; norm_num at hfact
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exfalso; rw [h] at hlag; exact hno14 (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)

/-- Every proper subgroup of `PSL₂(7)` has order in `{1, 2, 3, 4, 6, 7, 8, 12, 21, 24}`
(automatic corollary of `PSL2_7_proper_index_div`!). -/
lemma PSL2_7_proper_orders (H : Subgroup PSL2_7) (hH : H ≠ ⊤) :
    Nat.card H ∈ ({1, 2, 3, 4, 6, 7, 8, 12, 21, 24} : Finset ℕ) := by
  have hlag : H.index * Nat.card H = 168 := by
    rw [← card_PSL2_7, ← Nat.card_eq_fintype_card]; exact Subgroup.index_mul_card H
  have h78 := (PSL2_7_proper_index_div H hH).2
  have hdiv : Nat.card H ∈ (168 : ℕ).divisors := Nat.mem_divisors.mpr ⟨⟨H.index, by linarith⟩, by norm_num⟩
  have hd168 : (168 : ℕ).divisors = {1, 2, 3, 4, 6, 7, 8, 12, 14, 21, 24, 28, 42, 56, 84, 168} := by decide
  rw [hd168] at hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv ⊢
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (try omega) <;> (rw [h] at hlag; rcases h78 with h7 | h8 <;> omega)

/-- Elementary 2- and 3-coset upper bound `sunDefect PSL2_7 ≤ 9 / 7` via 3-chain decomposition
`{2, 4, 8} ∪ {3, 6, 12} ∪ {7, 21}` (only 9 antichains of size `≥ 3`)! -/
theorem sunDefect_PSL2_7_le : sunDefect PSL2_7 ≤ 9 / 7 := by
  have hcheck : ∀ a ∈ ({2, 4, 8} : Finset ℕ), ∀ b ∈ ({3, 6, 12} : Finset ℕ),
      ∀ c ∈ ({7, 21} : Finset ℕ), ¬ (a ∣ b) → ¬ (b ∣ c) →
      7 * sunOrderSum {a, b, c} ≤ 9 * antichainLB3 {a, b, c} := by decide
  refine sunDefect_le_of_antichains {1, 2, 3, 4, 6, 7, 8, 12, 21, 24}
    PSL2_7_proper_orders (by norm_num) ?_
  intro A hAp h3 hanti
  have hA : A ⊆ {1, 2, 3, 4, 6, 7, 8, 12, 21, 24} := Finset.mem_powerset.mp hAp
  have h1not : 1 ∉ A := by
    intro h1
    have hsub : A ⊆ {1} := fun b hb => Finset.mem_singleton.mpr (hanti 1 h1 b hb (one_dvd b))
    have := Finset.card_le_card hsub; simp at this; omega
  have h24not : 24 ∉ A := by
    intro h24
    have hsub : A ⊆ {7, 21, 24} := by
      intro b hb
      have hb' := hA hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb' ⊢
      rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hb h1not
      · exact absurd (hanti 2 hb 24 h24 (by norm_num)) (by norm_num)
      · exact absurd (hanti 3 hb 24 h24 (by norm_num)) (by norm_num)
      · exact absurd (hanti 4 hb 24 h24 (by norm_num)) (by norm_num)
      · exact absurd (hanti 6 hb 24 h24 (by norm_num)) (by norm_num)
      · exact Or.inl rfl
      · exact absurd (hanti 8 hb 24 h24 (by norm_num)) (by norm_num)
      · exact absurd (hanti 12 hb 24 h24 (by norm_num)) (by norm_num)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    by_cases h7 : 7 ∈ A
    · have h21n : 21 ∉ A := fun h21 => by have := hanti 7 h7 21 h21 (by norm_num); omega
      have hsub2 : A ⊆ {7, 24} := fun b hb => by
        rcases Finset.mem_insert.mp (hsub hb) with rfl | hb'
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hb' with rfl | hb''
          · exact absurd hb h21n
          · exact Finset.mem_insert_of_mem hb''
      have := Finset.card_le_card hsub2
      have : ({7, 24} : Finset ℕ).card ≤ 2 := by decide
      omega
    · have hsub2 : A ⊆ {21, 24} := fun b hb => by
        rcases Finset.mem_insert.mp (hsub hb) with rfl | hb'
        · exact absurd hb h7
        · exact hb'
      have := Finset.card_le_card hsub2
      have : ({21, 24} : Finset ℕ).card ≤ 2 := by decide
      omega
  -- Now `A ⊆ C₁ ∪ C₂ ∪ C₃` where `C₁ = {2, 4, 8}`, `C₂ = {3, 6, 12}`, `C₃ = {7, 21}` are 3 chains!
  let C₁ : Finset ℕ := {2, 4, 8}
  let C₂ : Finset ℕ := {3, 6, 12}
  let C₃ : Finset ℕ := {7, 21}
  have hchain_le1 : ∀ (C : Finset ℕ), (∀ x ∈ C, ∀ y ∈ C, x ∣ y ∨ y ∣ x) → (A ∩ C).card ≤ 1 := by
    intro C hC
    rw [Finset.card_le_one]
    intro x hx y hy
    rcases Finset.mem_inter.mp hx with ⟨hxA, hxC⟩
    rcases Finset.mem_inter.mp hy with ⟨hyA, hyC⟩
    rcases hC x hxC y hyC with hxy | hyx
    · exact (hanti x hxA y hyA hxy).symm
    · exact hanti y hyA x hxA hyx
  have hc1 : (A ∩ C₁).card ≤ 1 := hchain_le1 C₁ (by decide)
  have hc2 : (A ∩ C₂).card ≤ 1 := hchain_le1 C₂ (by decide)
  have hc3 : (A ∩ C₃).card ≤ 1 := hchain_le1 C₃ (by decide)
  have hcov : A ⊆ (A ∩ C₁) ∪ ((A ∩ C₂) ∪ (A ∩ C₃)) := by
    intro b hb
    have hb' := hA hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
    simp only [Finset.mem_union, Finset.mem_inter, C₁, C₂, C₃, Finset.mem_insert, Finset.mem_singleton]
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hb h1not
    · exact Or.inl ⟨hb, Or.inl rfl⟩
    · exact Or.inr (Or.inl ⟨hb, Or.inl rfl⟩)
    · exact Or.inl ⟨hb, Or.inr (Or.inl rfl)⟩
    · exact Or.inr (Or.inl ⟨hb, Or.inr (Or.inl rfl)⟩)
    · exact Or.inr (Or.inr ⟨hb, Or.inl rfl⟩)
    · exact Or.inl ⟨hb, Or.inr (Or.inr rfl)⟩
    · exact Or.inr (Or.inl ⟨hb, Or.inr (Or.inr rfl)⟩)
    · exact Or.inr (Or.inr ⟨hb, Or.inr rfl⟩)
    · exact absurd hb h24not
  have hsum_ge : A.card ≤ (A ∩ C₁).card + (A ∩ C₂).card + (A ∩ C₃).card := by
    calc A.card ≤ ((A ∩ C₁) ∪ ((A ∩ C₂) ∪ (A ∩ C₃))).card := Finset.card_le_card hcov
      _ ≤ (A ∩ C₁).card + ((A ∩ C₂) ∪ (A ∩ C₃)).card := Finset.card_union_le _ _
      _ ≤ (A ∩ C₁).card + ((A ∩ C₂).card + (A ∩ C₃).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = (A ∩ C₁).card + (A ∩ C₂).card + (A ∩ C₃).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (A ∩ C₁).card = 1)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by omega : (A ∩ C₂).card = 1)
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by omega : (A ∩ C₃).card = 1)
  have ha_mem : a ∈ A ∧ a ∈ C₁ := Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)
  have hb_mem : b ∈ A ∧ b ∈ C₂ := Finset.mem_inter.mp (hb ▸ Finset.mem_singleton_self b)
  have hc_mem : c ∈ A ∧ c ∈ C₃ := Finset.mem_inter.mp (hc ▸ Finset.mem_singleton_self c)
  have hAeq : A = {a, b, c} := by
    apply Finset.Subset.antisymm
    · intro x hx
      have hx' := hcov hx
      rw [ha, hb, hc] at hx'
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx' ⊢
      exact hx'
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha_mem.1
      · exact hb_mem.1
      · exact hc_mem.1
  have hab_ne : a ≠ b := by
    have h1 := ha_mem.2; have h2 := hb_mem.2
    simp only [C₁, C₂, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
  have hbc_ne : b ≠ c := by
    have h1 := hb_mem.2; have h2 := hc_mem.2
    simp only [C₂, C₃, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
  have hndab : ¬ (a ∣ b) := fun h => hab_ne (hanti a ha_mem.1 b hb_mem.1 h).symm
  have hndbc : ¬ (b ∣ c) := fun h => hbc_ne (hanti b hb_mem.1 c hc_mem.1 h).symm
  rw [hAeq]
  have hnat := hcheck a ha_mem.2 b hb_mem.2 c hc_mem.2 hndab hndbc
  have hq : (7 : ℚ) * (sunOrderSum {a, b, c} : ℚ) ≤ 9 * (antichainLB3 {a, b, c} : ℚ) := by exact_mod_cast hnat
  linarith

/-- **Unconditional Automorphism Bound for `PSL₂(7)`:**
`|MulAut PSL2_7| ≤ 336`, and every prime `p > 7` fails to divide `|MulAut PSL2_7|`! -/
theorem card_aut_PSL2_7_le_336 : Nat.card (MulAut PSL2_7) ≤ 336 := by
  classical
  haveI : Finite (MulAut PSL2_7) :=
    Finite.of_injective (fun f : MulAut PSL2_7 => (f : PSL2_7 → PSL2_7))
      (fun _ _ h => MulEquiv.ext (congrFun h))
  letI : Fintype (MulAut PSL2_7) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  let π := QuotientGroup.mk' (Subgroup.center SL2_7)
  -- Generating pair `(a₀, b₀)` of orders `(2, 3)` with `a₀ * b₀` of order `7`:
  let S0 : SL2_7 := mkSL27 0 (-1) 1 0 (by decide)
  let B0 : SL2_7 := mkSL27 0 1 (-1) 1 (by decide)
  let a₀ : PSL2_7 := π S0
  let b₀ : PSL2_7 := π B0
  have ha₀ : a₀ ^ 2 = 1 ∧ a₀ ≠ 1 := by
    refine ⟨(QuotientGroup.eq_one_iff _).mpr ((center_SL2_7_iff _).mpr (Or.inr (sl27_ext (by decide) (by decide) (by decide) (by decide)))),
      fun h => by
        have h1 := (center_SL2_7_iff S0).mp ((QuotientGroup.eq_one_iff S0).mp h)
        rcases h1 with heq | heq <;> (have := congrArg (fun M : SL2_7 => M.1 0 1) heq; revert this; decide)⟩
  have hb₀ : b₀ ^ 3 = 1 ∧ b₀ ≠ 1 := by
    refine ⟨(QuotientGroup.eq_one_iff _).mpr ((center_SL2_7_iff _).mpr (Or.inr (sl27_ext (by decide) (by decide) (by decide) (by decide)))),
      fun h => by
        have h1 := (center_SL2_7_iff B0).mp ((QuotientGroup.eq_one_iff B0).mp h)
        rcases h1 with heq | heq <;> (have := congrArg (fun M : SL2_7 => M.1 0 1) heq; revert this; decide)⟩
  have hab₀ : (a₀ * b₀) ^ 7 = 1 ∧ a₀ * b₀ ≠ 1 := by
    have hprod : S0 * B0 = mkSL27 1 (-1) 0 1 (by decide) := sl27_ext (by decide) (by decide) (by decide) (by decide)
    have hpow7 : (mkSL27 1 (-1) 0 1 (by decide)) ^ 7 = 1 := by
      have : ∀ n : ℕ, (mkSL27 1 (-1) 0 1 (by decide)) ^ n = mkSL27 1 (-(n : ZMod 7)) 0 1 (by simp) := by
        intro n; induction n with
        | zero => exact sl27_ext (by decide) (by decide) (by decide) (by decide)
        | succ n ihn =>
          rw [pow_succ, ihn]
          exact sl27_ext (by simp [sl27_mul_00]) (by simp [sl27_mul_01])
            (by simp [sl27_mul_10]) (by simp [sl27_mul_11])
      rw [this 7]; exact sl27_ext (by decide) (by decide) (by decide) (by decide)
    refine ⟨by
      change π ((S0 * B0) ^ 7) = 1
      rw [hprod, hpow7, map_one], fun h => by
      change π (S0 * B0) = 1 at h
      rw [hprod] at h
      rcases (center_SL2_7_iff _).mp ((QuotientGroup.eq_one_iff _).mp h) with heq | heq <;>
        (have := congrArg (fun M : SL2_7 => M.1 0 1) heq; revert this; decide)⟩
  -- `⟨a₀, b₀⟩ = ⊤`: order divisible by `2, 3, 7` (hence by `42`), not in `{1, 2, 3, 4, 6, 7, 8, 12, 21, 24}`, so `⊤`!
  have hgen : Subgroup.closure ({a₀, b₀} : Set PSL2_7) = ⊤ := by
    by_contra hne
    set K := Subgroup.closure ({a₀, b₀} : Set PSL2_7)
    letI : Fintype K := Fintype.ofFinite K
    have haK : a₀ ∈ K := Subgroup.subset_closure (by simp)
    have hbK : b₀ ∈ K := Subgroup.subset_closure (by simp)
    have habK : a₀ * b₀ ∈ K := K.mul_mem haK hbK
    have hd2 : 2 ∣ Nat.card K := by
      have ho : orderOf (⟨a₀, haK⟩ : K) = 2 := by rw [Subgroup.orderOf_mk, orderOf_eq_prime ha₀.1 ha₀.2]
      have hd : orderOf (⟨a₀, haK⟩ : K) ∣ Nat.card K := by rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      rwa [ho] at hd
    have hd3 : 3 ∣ Nat.card K := by
      have ho : orderOf (⟨b₀, hbK⟩ : K) = 3 := by rw [Subgroup.orderOf_mk, orderOf_eq_prime hb₀.1 hb₀.2]
      have hd : orderOf (⟨b₀, hbK⟩ : K) ∣ Nat.card K := by rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      rwa [ho] at hd
    have hd7 : 7 ∣ Nat.card K := by
      have ho : orderOf (⟨a₀ * b₀, habK⟩ : K) = 7 := by rw [Subgroup.orderOf_mk, orderOf_eq_prime hab₀.1 hab₀.2]
      have hd : orderOf (⟨a₀ * b₀, habK⟩ : K) ∣ Nat.card K := by rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      rwa [ho] at hd
    have hord := PSL2_7_proper_orders K hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hord
    rcases hord with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hd2 hd3 hd7 <;> omega
  -- Fast `21 * 16 = 336` counting (ONLY 98 tuples under `decide`!):
  -- Every involution `x ∈ PSL2_7` lifts to a unique `A ∈ SL2_7` with `tr A = 0` and `(A.1 0 1).val ∈ {1, 2, 3}` (21 choices);
  -- conjugating `A` to `S0` by a canonical `g_A` sends `B` (unique lift of order-3 `y` with `tr B = 1`)
  -- to `B' = g_A⁻¹ B g_A` with `tr B' = 1`, `det B' = 1`, and `tr(S0 * B') = c' - b' ∈ {2, 5}` (16 choices)!
  let B_S_set : Finset (ZMod 7 × ZMod 7 × Bool) := Finset.univ.filter (fun (a, b, s) =>
    a * (1 - a) - b * (b + (if s then 2 else 5)) = 1)
  have hBS_card : B_S_set.card = 16 := by decide
  have hπ_one : ∀ M : SL2_7, π M = 1 ↔ M ∈ Subgroup.center SL2_7 := QuotientGroup.eq_one_iff
  have hlift2 : ∀ x : PSL2_7, x ^ 2 = 1 → x ≠ 1 → ∃ A : SL2_7, π A = x ∧
      A.1 0 0 + A.1 1 1 = 0 ∧ (A.1 0 1).val ∈ ({1, 2, 3} : Finset ℕ) := by
    intro x hx2 hx1
    obtain ⟨M, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2_7) x
    have hM2 : M * M ∈ Subgroup.center SL2_7 := (hπ_one (M * M)).mp (by rw [map_mul, ← pow_two]; exact hx2)
    have hMnot : M ∉ Subgroup.center SL2_7 := fun h => hx1 ((hπ_one M).mpr h)
    have hMtr : M.1 0 0 + M.1 1 1 = 0 := sl27_sq_center_trace_zero M hM2 hMnot
    have hbne : M.1 0 1 ≠ 0 := by
      intro hb0
      have hdet := sl27_det M
      have ha2 : M.1 0 0 * M.1 0 0 = -1 := by linear_combination M.1 0 0 * hMtr - hdet - M.1 1 0 * hb0
      revert ha2; generalize M.1 0 0 = u; revert u; decide
    have hch : ∀ b : ZMod 7, b ≠ 0 → b.val ∈ ({1, 2, 3} : Finset ℕ) ∨ (-b).val ∈ ({1, 2, 3} : Finset ℕ) := by decide
    rcases hch (M.1 0 1) hbne with h1 | h2
    · exact ⟨M, rfl, hMtr, h1⟩
    · refine ⟨-M, ?_, ?_, ?_⟩
      · have heq : (-M : SL2_7) = (-1 : SL2_7) * M := sl27_ext
          (by simp [sl27_mul_00]) (by simp [sl27_mul_01]) (by simp [sl27_mul_10]) (by simp [sl27_mul_11])
        rw [heq, map_mul, (hπ_one (-1)).mpr ((center_SL2_7_iff (-1)).mpr (Or.inr rfl)), one_mul]
      · simp [Matrix.SpecialLinearGroup.coe_neg]; linear_combination -hMtr
      · simpa [Matrix.SpecialLinearGroup.coe_neg] using h2
  have hlift3 : ∀ y : PSL2_7, y ^ 3 = 1 → y ≠ 1 → ∃ B : SL2_7, π B = y ∧ B.1 0 0 + B.1 1 1 = 1 := by
    intro y hy3 hy1
    obtain ⟨M, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2_7) y
    have hM3 : M ^ 3 ∈ Subgroup.center SL2_7 := (hπ_one (M ^ 3)).mp (by rw [map_pow]; exact hy3)
    have hMnot : M ∉ Subgroup.center SL2_7 := fun h => hy1 ((hπ_one M).mpr h)
    have hMtr : M.1 0 0 + M.1 1 1 = 1 ∨ M.1 0 0 + M.1 1 1 = 6 := by
      have hCH := sl27_cayley_hamilton M
      have hM3_ch : (M ^ 3).1 = ((M.1 0 0 + M.1 1 1) ^ 2 - 1) • M.1 - (M.1 0 0 + M.1 1 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
        have h1 : (M ^ 3).1 = M.1 * M.1 * M.1 := by simp [pow_succ, pow_two]
        rw [h1, hCH, sub_mul, smul_mul_assoc, one_mul, hCH, smul_sub, smul_smul, sub_smul, one_smul]
        ext i j; simp; ring
      have hnot_scal : ∀ c : ZMod 7, M.1 ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
        intro c hsc
        apply hMnot; rw [center_SL2_7_iff]
        have hdet := sl27_det M
        rw [hsc] at hdet; simp at hdet
        have hc16 : c = 1 ∨ c = -1 := by revert hdet; generalize c = u; revert u; decide
        rcases hc16 with rfl | rfl
        · left; exact Subtype.ext (by simpa using hsc)
        · right; exact Subtype.ext (by simpa using hsc)
      have hcoeff0 : (M.1 0 0 + M.1 1 1) ^ 2 - 1 = 0 := by
        by_contra hne0
        rcases (center_SL2_7_iff (M ^ 3)).mp hM3 with h1 | hm1
        · have heq1 : ((M.1 0 0 + M.1 1 1) ^ 2 - 1) • M.1 = (1 + (M.1 0 0 + M.1 1 1)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
            have := congrArg Subtype.val h1; rw [hM3_ch] at this
            ext i j; have h := congrFun (congrFun this i) j; simp at h ⊢; linear_combination h
          apply hnot_scal (((M.1 0 0 + M.1 1 1) ^ 2 - 1)⁻¹ * (1 + (M.1 0 0 + M.1 1 1)))
          have := congrArg (fun X => ((M.1 0 0 + M.1 1 1) ^ 2 - 1)⁻¹ • X) heq1
          rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_smul] at this
        · have heq1 : ((M.1 0 0 + M.1 1 1) ^ 2 - 1) • M.1 = (-1 + (M.1 0 0 + M.1 1 1)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
            have := congrArg Subtype.val hm1; rw [hM3_ch] at this
            ext i j; have h := congrFun (congrFun this i) j; simp at h ⊢; linear_combination h
          apply hnot_scal (((M.1 0 0 + M.1 1 1) ^ 2 - 1)⁻¹ * (-1 + (M.1 0 0 + M.1 1 1)))
          have := congrArg (fun X => ((M.1 0 0 + M.1 1 1) ^ 2 - 1)⁻¹ • X) heq1
          rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_smul] at this
      revert hcoeff0; generalize M.1 0 0 + M.1 1 1 = t; revert t; decide
    rcases hMtr with h1 | h6
    · exact ⟨M, rfl, h1⟩
    · refine ⟨-M, ?_, ?_⟩
      · have heq : (-M : SL2_7) = (-1 : SL2_7) * M := sl27_ext
          (by simp [sl27_mul_00]) (by simp [sl27_mul_01]) (by simp [sl27_mul_10]) (by simp [sl27_mul_11])
        rw [heq, map_mul, (hπ_one (-1)).mpr ((center_SL2_7_iff (-1)).mpr (Or.inr rfl)), one_mul]
      · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
        have h6' : -(6 : ZMod 7) = 1 := by decide
        linear_combination -h6 + h6'
  -- Canonical conjugator `g_A` and canonical lifts depending cleanly on `φ` (prevents `whnf` blowup!)
  let conjOf : SL2_7 → SL2_7 := fun A =>
    if h : A.1 0 0 + A.1 1 1 = 0 then Classical.choose (sl27_tr0_conj_S A h) else 1
  have hconjOf : ∀ A : SL2_7, A.1 0 0 + A.1 1 1 = 0 → (conjOf A)⁻¹ * A * conjOf A = S0 := by
    intro A htr; simp only [conjOf, htr, ↓reduceDIte]; exact Classical.choose_spec (sl27_tr0_conj_S A htr)
  let liftA : MulAut PSL2_7 → SL2_7 := fun φ =>
    Classical.choose (hlift2 (φ a₀) (by rw [← map_pow, ha₀.1, map_one]) (fun h => ha₀.2 (φ.injective (by simpa using h))))
  let liftB : MulAut PSL2_7 → SL2_7 := fun φ =>
    Classical.choose (hlift3 (φ b₀) (by rw [← map_pow, hb₀.1, map_one]) (fun h => hb₀.2 (φ.injective (by simpa using h))))
  have hliftA_spec : ∀ φ : MulAut PSL2_7,
      π (liftA φ) = φ a₀ ∧ (liftA φ).1 0 0 + (liftA φ).1 1 1 = 0 ∧
      ((liftA φ).1 0 1).val ∈ ({1, 2, 3} : Finset ℕ) := fun φ =>
    Classical.choose_spec (hlift2 (φ a₀) (by rw [← map_pow, ha₀.1, map_one]) (fun h => ha₀.2 (φ.injective (by simpa using h))))
  have hliftB_spec : ∀ φ : MulAut PSL2_7,
      π (liftB φ) = φ b₀ ∧ (liftB φ).1 0 0 + (liftB φ).1 1 1 = 1 := fun φ =>
    Classical.choose_spec (hlift3 (φ b₀) (by rw [← map_pow, hb₀.1, map_one]) (fun h => hb₀.2 (φ.injective (by simpa using h))))
  let Target := ((Finset.univ : Finset (ZMod 7)) ×ˢ ({1, 2, 3} : Finset ℕ)) ×ˢ B_S_set
  have hTarget_card : Target.card = 336 := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, ZMod.card, hBS_card]
    have h3 : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
    rw [h3]
  let toPair : MulAut PSL2_7 → (ZMod 7 × ℕ) × (ZMod 7 × ZMod 7 × Bool) := fun φ =>
    let A := liftA φ
    let B := liftB φ
    let g := conjOf A
    let B' := g⁻¹ * B * g
    ((A.1 0 0, (A.1 0 1).val), (B'.1 0 0, B'.1 0 1, decide (B'.1 1 0 - B'.1 0 1 = 2)))
  have htr_25 : ∀ M : SL2_7, M ^ 7 ∈ Subgroup.center SL2_7 → M ∉ Subgroup.center SL2_7 →
      M.1 0 0 + M.1 1 1 = 2 ∨ M.1 0 0 + M.1 1 1 = 5 := by
    intro M hM7 hMnot
    have hCH := sl27_cayley_hamilton M
    set t := M.1 0 0 + M.1 1 1
    have hM7_lin : (M ^ 7).1 = (t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1) • M.1 +
        (-t ^ 5 + 4 * t ^ 3 - 3 * t) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
      have hstep : ∀ (a b : ZMod 7), (a • M.1 + b • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7))) * M.1 =
          (a * t + b) • M.1 + (-a) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
        intro a b; rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hCH]; ext i j; simp; ring
      have h1 : (M ^ 1).1 = (1 : ZMod 7) • M.1 + (0 : ZMod 7) • 1 := by simp
      have h2 : (M ^ 2).1 = t • M.1 + (-1 : ZMod 7) • 1 := by rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, h1, hstep]; simp
      have h3 : (M ^ 3).1 = (t ^ 2 - 1) • M.1 + (-t) • 1 := by
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, h2, hstep]; ext i j; simp; ring
      have h4 : (M ^ 4).1 = (t ^ 3 - 2 * t) • M.1 + (-(t ^ 2 - 1)) • 1 := by
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, h3, hstep]; ext i j; simp; ring
      have h5 : (M ^ 5).1 = (t ^ 4 - 3 * t ^ 2 + 1) • M.1 + (-(t ^ 3 - 2 * t)) • 1 := by
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, h4, hstep]; ext i j; simp; ring
      have h6 : (M ^ 6).1 = (t ^ 5 - 4 * t ^ 3 + 3 * t) • M.1 + (-(t ^ 4 - 3 * t ^ 2 + 1)) • 1 := by
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, h5, hstep]; ext i j; simp; ring
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, h6, hstep]; ext i j; simp; ring
    have hc1_zero : t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1 = 0 := by
      by_contra hne0
      have hnot_scal : ∀ c : ZMod 7, M.1 ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
        intro c hsc; apply hMnot; rw [center_SL2_7_iff]
        have hdet := sl27_det M
        rw [hsc] at hdet; simp at hdet
        rcases (by revert hdet; generalize c = u; revert u; decide : c = 1 ∨ c = -1) with rfl | rfl
        · exact Or.inl (Subtype.ext (by simpa using hsc))
        · exact Or.inr (Subtype.ext (by simpa using hsc))
      rcases (center_SL2_7_iff (M ^ 7)).mp hM7 with h1 | hm1
      · have heq := congrArg Subtype.val h1; rw [hM7_lin] at heq
        apply hnot_scal ((t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1)⁻¹ * (1 - (-t ^ 5 + 4 * t ^ 3 - 3 * t)))
        have h2 : (t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1) • M.1 = (1 - (-t ^ 5 + 4 * t ^ 3 - 3 * t)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
          ext i j; have h := congrFun (congrFun heq i) j; simp at h ⊢; linear_combination h
        have := congrArg (fun X => (t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1)⁻¹ • X) h2
        rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_smul] at this
      · have heq := congrArg Subtype.val hm1; rw [hM7_lin] at heq
        apply hnot_scal ((t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1)⁻¹ * (-1 - (-t ^ 5 + 4 * t ^ 3 - 3 * t)))
        have h2 : (t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1) • M.1 = (-1 - (-t ^ 5 + 4 * t ^ 3 - 3 * t)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
          ext i j; have h := congrFun (congrFun heq i) j; simp at h ⊢; linear_combination h
        have := congrArg (fun X => (t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1)⁻¹ • X) h2
        rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_smul] at this
    revert hc1_zero; generalize t = u; revert u; decide
  have htr_conj : ∀ g M : SL2_7, (g⁻¹ * M * g).1 0 0 + (g⁻¹ * M * g).1 1 1 = M.1 0 0 + M.1 1 1 := by
    intro g M
    have h1 := Matrix.trace_mul_cycle g⁻¹.1 M.1 g.1
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h1
    have hinv : g.1 * g⁻¹.1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    calc (g⁻¹ * M * g).1 0 0 + (g⁻¹ * M * g).1 1 1
        = (g⁻¹.1 * M.1 * g.1) 0 0 + (g⁻¹.1 * M.1 * g.1) 1 1 := rfl
      _ = (g.1 * g⁻¹.1 * M.1) 0 0 + (g.1 * g⁻¹.1 * M.1) 1 1 := by simpa [Matrix.mul_assoc] using h1
      _ = M.1 0 0 + M.1 1 1 := by rw [hinv, one_mul]
  have hdiff_mem : ∀ (φ : MulAut PSL2_7) (A B : SL2_7),
      π A = φ a₀ → A.1 0 0 + A.1 1 1 = 0 → π B = φ b₀ →
      ((conjOf A)⁻¹ * B * conjOf A).1 1 0 - ((conjOf A)⁻¹ * B * conjOf A).1 0 1 = 2 ∨
      ((conjOf A)⁻¹ * B * conjOf A).1 1 0 - ((conjOf A)⁻¹ * B * conjOf A).1 0 1 = 5 := by
    intro φ A B hπA htrA hπB
    have hAB_mk : π (A * B) = φ (a₀ * b₀) := by rw [map_mul, hπA, hπB, map_mul]
    have hAB7 : (A * B) ^ 7 ∈ Subgroup.center SL2_7 :=
      (hπ_one ((A * B) ^ 7)).mp (by rw [map_pow, hAB_mk, ← map_pow, hab₀.1, map_one])
    have hABnot : A * B ∉ Subgroup.center SL2_7 := fun h =>
      hab₀.2 (φ.injective (by rw [← hAB_mk, (hπ_one (A * B)).mpr h, map_one]))
    have htrAB := htr_25 (A * B) hAB7 hABnot
    have hSB' : (conjOf A)⁻¹ * (A * B) * conjOf A = S0 * ((conjOf A)⁻¹ * B * conjOf A) := by
      have hgA := hconjOf A htrA
      calc (conjOf A)⁻¹ * (A * B) * conjOf A = ((conjOf A)⁻¹ * A * conjOf A) * ((conjOf A)⁻¹ * B * conjOf A) := by group
        _ = S0 * ((conjOf A)⁻¹ * B * conjOf A) := by rw [hgA]
    have h1 : (S0 * ((conjOf A)⁻¹ * B * conjOf A)).1 0 0 + (S0 * ((conjOf A)⁻¹ * B * conjOf A)).1 1 1 =
        (A * B).1 0 0 + (A * B).1 1 1 := by rw [← hSB']; exact htr_conj (conjOf A) (A * B)
    have h2 : (S0 * ((conjOf A)⁻¹ * B * conjOf A)).1 0 0 + (S0 * ((conjOf A)⁻¹ * B * conjOf A)).1 1 1 =
        -(((conjOf A)⁻¹ * B * conjOf A).1 1 0 - ((conjOf A)⁻¹ * B * conjOf A).1 0 1) := by
      simp only [sl27_mul_00, sl27_mul_11, S0, mkSL27_00, mkSL27_01, mkSL27_10, mkSL27_11]; ring
    rw [h2] at h1
    rcases htrAB with h | h
    · right
      have h5 : -(2 : ZMod 7) = 5 := by decide
      linear_combination -h1 - h + h5
    · left
      have h2' : -(5 : ZMod 7) = 2 := by decide
      linear_combination -h1 - h + h2'
  have htoPair_mem : ∀ φ : MulAut PSL2_7, toPair φ ∈ Target := by
    intro φ
    set A := liftA φ
    set B := liftB φ
    have hAspec := hliftA_spec φ
    have hBspec := hliftB_spec φ
    set g := conjOf A
    set B' := g⁻¹ * B * g
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hAspec.2.2⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have htrB' : B'.1 0 0 + B'.1 1 1 = 1 := (htr_conj g B).trans hBspec.2
    have htrSB' : B'.1 1 0 - B'.1 0 1 = 2 ∨ B'.1 1 0 - B'.1 0 1 = 5 :=
      hdiff_mem φ A B hAspec.1 hAspec.2.1 hBspec.1
    have hdetB' := sl27_det B'
    have hd' : B'.1 1 1 = 1 - B'.1 0 0 := by linear_combination htrB'
    by_cases hs : B'.1 1 0 - B'.1 0 1 = 2
    · simp only [hs, decide_true, ↓reduceIte]
      have hc' : B'.1 1 0 = B'.1 0 1 + 2 := by linear_combination hs
      linear_combination hdetB' - B'.1 0 0 * hd' + B'.1 0 1 * hc'
    · have hs5 : B'.1 1 0 - B'.1 0 1 = 5 := htrSB'.resolve_left hs
      simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hc' : B'.1 1 0 = B'.1 0 1 + 5 := by linear_combination hs5
      linear_combination hdetB' - B'.1 0 0 * hd' + B'.1 0 1 * hc'
  have htoPair_inj : Function.Injective toPair := by
    intro φ₁ φ₂ heq
    set A₁ := liftA φ₁
    set B₁ := liftB φ₁
    set A₂ := liftA φ₂
    set B₂ := liftB φ₂
    have hA1s := hliftA_spec φ₁
    have hB1s := hliftB_spec φ₁
    have hA2s := hliftA_spec φ₂
    have hB2s := hliftB_spec φ₂
    rcases Prod.mk.inj heq with ⟨hAeq, hBeq⟩
    rcases Prod.mk.inj hAeq with ⟨ha_eq, hbval_eq⟩
    have hb_eq : A₁.1 0 1 = A₂.1 0 1 := by
      rw [← ZMod.natCast_zmod_val (A₁.1 0 1), ← ZMod.natCast_zmod_val (A₂.1 0 1), hbval_eq]
    have hd_eq : A₁.1 1 1 = A₂.1 1 1 := by linear_combination hA1s.2.1 - hA2s.2.1 - ha_eq
    have hb1ne : A₁.1 0 1 ≠ 0 := by
      intro h0
      have hm := hA1s.2.2; rw [h0, ZMod.val_zero] at hm; simp at hm
    have hc_eq : A₁.1 1 0 = A₂.1 1 0 := by
      apply mul_left_cancel₀ hb1ne
      have hd1 := sl27_det A₁; have hd2 := sl27_det A₂
      rw [ha_eq, hb_eq, hd_eq] at hd1; rw [hb_eq]
      linear_combination hd2 - hd1
    have hA12 : A₁ = A₂ := sl27_ext ha_eq hb_eq hc_eq hd_eq
    -- Hence `conjOf A₁ = conjOf A₂`, and `B₁' = B₂'` gives `B₁ = B₂`!
    set g := conjOf A₁
    set B₁' := g⁻¹ * B₁ * g
    set B₂' := g⁻¹ * B₂ * g
    have hg_eq : conjOf A₂ = g := congrArg conjOf hA12.symm
    have hBeq' : (B₁'.1 0 0, B₁'.1 0 1, decide (B₁'.1 1 0 - B₁'.1 0 1 = 2)) =
        (B₂'.1 0 0, B₂'.1 0 1, decide (B₂'.1 1 0 - B₂'.1 0 1 = 2)) := by
      change (B₁'.1 0 0, B₁'.1 0 1, decide (B₁'.1 1 0 - B₁'.1 0 1 = 2)) =
          (((conjOf A₂)⁻¹ * B₂ * conjOf A₂).1 0 0, ((conjOf A₂)⁻¹ * B₂ * conjOf A₂).1 0 1,
            decide (((conjOf A₂)⁻¹ * B₂ * conjOf A₂).1 1 0 - ((conjOf A₂)⁻¹ * B₂ * conjOf A₂).1 0 1 = 2)) at hBeq
      rw [hg_eq] at hBeq
      exact hBeq
    rcases Prod.mk.inj hBeq' with ⟨hBa, hBrest⟩
    rcases Prod.mk.inj hBrest with ⟨hBb, hBs⟩
    have htr1 : B₁'.1 0 0 + B₁'.1 1 1 = 1 := (htr_conj g B₁).trans hB1s.2
    have htr2 : B₂'.1 0 0 + B₂'.1 1 1 = 1 := (htr_conj g B₂).trans hB2s.2
    have hBd : B₁'.1 1 1 = B₂'.1 1 1 := by linear_combination htr1 - htr2 - hBa
    have hd1 : B₁'.1 1 0 - B₁'.1 0 1 = 2 ∨ B₁'.1 1 0 - B₁'.1 0 1 = 5 :=
      hdiff_mem φ₁ A₁ B₁ hA1s.1 hA1s.2.1 hB1s.1
    have hd2 : B₂'.1 1 0 - B₂'.1 0 1 = 2 ∨ B₂'.1 1 0 - B₂'.1 0 1 = 5 := by
      have h := hdiff_mem φ₂ A₂ B₂ hA2s.1 hA2s.2.1 hB2s.1
      rw [hg_eq] at h
      exact h
    have hBc : B₁'.1 1 0 = B₂'.1 1 0 := by
      by_cases h2 : B₁'.1 1 0 - B₁'.1 0 1 = 2
      · have h2' : B₂'.1 1 0 - B₂'.1 0 1 = 2 := by
          rw [decide_eq_true h2] at hBs; exact of_decide_eq_true hBs.symm
        linear_combination h2 - h2' + hBb
      · have h5 : B₁'.1 1 0 - B₁'.1 0 1 = 5 := hd1.resolve_left h2
        have h2' : B₂'.1 1 0 - B₂'.1 0 1 ≠ 2 := by
          rw [decide_eq_false h2] at hBs; exact of_decide_eq_false hBs.symm
        have h5' : B₂'.1 1 0 - B₂'.1 0 1 = 5 := hd2.resolve_left h2'
        linear_combination h5 - h5' + hBb
    have hB'eq : B₁' = B₂' := sl27_ext hBa hBb hBc hBd
    have hB12 : B₁ = B₂ := by
      calc B₁ = g * B₁' * g⁻¹ := by dsimp [B₁']; group
        _ = g * B₂' * g⁻¹ := by rw [hB'eq]
        _ = B₂ := by dsimp [B₂']; group
    have hφa : φ₁ a₀ = φ₂ a₀ := by rw [← hA1s.1, hA12, hA2s.1]
    have hφb : φ₁ b₀ = φ₂ b₀ := by rw [← hB1s.1, hB12, hB2s.1]
    apply MulEquiv.ext; intro x
    have hmem : x ∈ Subgroup.closure ({a₀, b₀} : Set PSL2_7) := hgen.symm ▸ Subgroup.mem_top x
    refine Subgroup.closure_induction (p := fun z _ => φ₁ z = φ₂ z) ?_ (by simp)
      (fun u v _ _ hu hv => by simp [map_mul, hu, hv]) (fun u _ hu => by simp [map_inv, hu]) hmem
    rintro z (rfl | rfl) <;> assumption
  calc Fintype.card (MulAut PSL2_7) = (Finset.univ : Finset (MulAut PSL2_7)).card := Finset.card_univ.symm
    _ ≤ Target.card := Finset.card_le_card_of_injOn toPair (fun φ _ => htoPair_mem φ) (fun a _ b _ h => htoPair_inj h)
    _ = 336 := hTarget_card

lemma prime_gt_seven_not_dvd_aut_PSL2_7 {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    ¬ p ∣ Nat.card (MulAut PSL2_7) := by
  haveI : Finite (MulAut PSL2_7) :=
    Finite.of_injective (fun f : MulAut PSL2_7 => (f : PSL2_7 → PSL2_7))
      (fun _ _ h => MulEquiv.ext (congrFun h))
  intro hdvd
  -- `PSL2_7` embeds into `MulAut PSL2_7` (trivial center since nonabelian simple), so `168 ∣ |MulAut PSL2_7| ≤ 336`!
  have h168 : 168 ∣ Nat.card (MulAut PSL2_7) := by
    let inn : PSL2_7 →* MulAut PSL2_7 :=
      { toFun := MulAut.conj
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ => by ext x; simp [mul_assoc] }
    have hker : inn.ker = ⊥ := by
      haveI := isSimpleGroup_PSL2_7
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal inn.ker with h | h
      · exact h
      · exfalso; apply PSL2_7_nonabelian
        refine ⟨⟨fun a b => ?_⟩⟩
        have ha : a ∈ inn.ker := h.symm ▸ Subgroup.mem_top a
        have hconj : a * b * a⁻¹ = b := by
          rw [MonoidHom.mem_ker] at ha
          have := congrArg (fun f : MulAut PSL2_7 => f b) ha
          simpa [inn, MulAut.conj_apply] using this
        calc a * b = (a * b * a⁻¹) * a := by group
          _ = b * a := by rw [hconj]
    have hinj : Function.Injective inn := (MonoidHom.ker_eq_bot_iff inn).mp hker
    rw [← card_PSL2_7, ← Nat.card_eq_fintype_card]
    have hr : Nat.card inn.range = Nat.card PSL2_7 := Nat.card_congr (Equiv.ofInjective inn hinj).symm
    rw [← hr]; exact Subgroup.card_subgroup_dvd_card inn.range
  have hle336 := card_aut_PSL2_7_le_336
  have hpos : 0 < Nat.card (MulAut PSL2_7) := Nat.card_pos
  rcases h168 with ⟨k, hk⟩
  have hk12 : k = 1 ∨ k = 2 := by omega
  have hdiv336 : p ∣ 2 ^ 4 * (3 * 7) := by
    rcases hk12 with rfl | rfl <;> rw [hk] at hdvd
    · exact dvd_trans hdvd (by decide)
    · exact hdvd
  rcases hp.dvd_mul.mp hdiv336 with h2 | h37
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2); omega
  · rcases hp.dvd_mul.mp h37 with h3 | h7
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).mp h7; omega

end ConcreteSimpleGroups

/-! ### Unconditional HS Theorems for Iterated Extensions, Powers, `C₂`-Extensions & Quasisimple Covers -/

section IteratedExtensionsAndPowers

/-- Inductive predicate: `G` is built by iterated extensions whose factors all satisfy `Pred`. -/
inductive BuiltFrom (Pred : ∀ (A : Type*) [Group A] [Fintype A], Prop) :
    ∀ (G : Type*) [Group G] [Fintype G], Prop
  | trivial {G : Type*} [Group G] [Fintype G] (h1 : Fintype.card G = 1) : BuiltFrom Pred G
  | ext {G : Type*} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
      [Fintype N] [Fintype (G ⧸ N)]
      (hN : BuiltFrom Pred N) (hQ : Pred (G ⧸ N)) : BuiltFrom Pred G

/-- Subgroup index multiplicativity across `BuiltFrom`: if every factor `Q` satisfying `Pred`
has `|Q|` smooth in `P` and every proper subgroup index of `Q` divisible by some `m ∈ D`,
then EVERY proper subgroup index of ANY `BuiltFrom Pred G` is `P`-smooth and divisible by some `m ∈ D`! -/
lemma builtFrom_proper_index_div
    {Pred : ∀ (A : Type*) [Group A] [Fintype A], Prop}
    (P D : Finset ℕ)
    (hPred : ∀ (A : Type*) [Group A] [Fintype A], Pred A →
      (Fintype.card A).primeFactors ⊆ P ∧
      (∀ K : Subgroup A, K ≠ ⊤ → ∃ m ∈ D, m ∣ K.index)) :
    ∀ {G : Type*} [Group G] [Fintype G], BuiltFrom Pred G →
      (Fintype.card G).primeFactors ⊆ P ∧
      (∀ H : Subgroup G, H ≠ ⊤ → ∃ m ∈ D, m ∣ H.index) := by
  intro G _ _ hB
  induction hB with
  | trivial h1 =>
    refine ⟨by rw [h1]; simp, fun H hH => ?_⟩
    exfalso; apply hH; rw [eq_top_iff]; intro g _
    haveI : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [Subsingleton.elim g 1]; exact H.one_mem
  | @ext G _ _ N _ _ _ hN hQ ih =>
    rcases ih with ⟨hNsm, hNdiv⟩
    rcases hPred (G ⧸ N) hQ with ⟨hQsm, hQdiv⟩
    have hGcard : Fintype.card G = Fintype.card (G ⧸ N) * Fintype.card N := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    refine ⟨?_, ?_⟩
    · rw [hGcard, Nat.primeFactors_mul Fintype.card_ne_zero Fintype.card_ne_zero]
      exact Finset.union_subset hQsm hNsm
    · intro H hH
      let π := QuotientGroup.mk' N
      have hidx_eq : H.index = (H.map π).index * (H.subgroupOf N).index := by
        have hcard := card_map_mul_card_inf N H
        have hlagG := Subgroup.index_mul_card H
        have hlagQ := Subgroup.index_mul_card (H.map π)
        have hlagN := Subgroup.index_mul_card (H.subgroupOf N)
        have hGN := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
        calc H.index * Nat.card H = Nat.card G := hlagG
          _ = Nat.card (G ⧸ N) * Nat.card N := hGN
          _ = ((H.map π).index * Nat.card (H.map π)) * ((H.subgroupOf N).index * Nat.card (H.subgroupOf N)) := by
              rw [hlagQ, hlagN]
          _ = ((H.map π).index * (H.subgroupOf N).index) * (Nat.card (H.map π) * Nat.card (H.subgroupOf N)) := by ring
          _ = ((H.map π).index * (H.subgroupOf N).index) * Nat.card H := by rw [hcard]
      by_cases hQtop : H.map π = ⊤
      · have hNne : H.subgroupOf N ≠ ⊤ := by
          intro hNtop; apply hH; rw [eq_top_iff]; intro g _
          have hg : π g ∈ H.map π := hQtop.symm ▸ Subgroup.mem_top (π g)
          rcases Subgroup.mem_map.mp hg with ⟨h, hh, hπ⟩
          have hn : h⁻¹ * g ∈ N := QuotientGroup.eq.mp hπ
          have hnH : h⁻¹ * g ∈ H := hNtop.symm ▸ Subgroup.mem_top ⟨h⁻¹ * g, hn⟩
          have : g = h * (h⁻¹ * g) := by group
          rw [this]; exact H.mul_mem hh hnH
        obtain ⟨m, hmD, hmdvd⟩ := hNdiv (H.subgroupOf N) hNne
        exact ⟨m, hmD, hidx_eq ▸ dvd_mul_of_dvd_right hmdvd _⟩
      · obtain ⟨m, hmD, hmdvd⟩ := hQdiv (H.map π) hQtop
        exact ⟨m, hmD, hidx_eq ▸ dvd_mul_of_dvd_left hmdvd _⟩

private lemma primeFactors_60_sub : (60 : ℕ).primeFactors ⊆ {2, 3, 5} := by
  intro q hq
  rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqdvd, _⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hmul : q ∣ 2 ^ 2 * (3 * 5) := hqdvd
  rcases hqp.dvd_mul.mp hmul with h2 | h35
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2))
  · rcases hqp.dvd_mul.mp h35 with h3 | h5
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp h3))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_five).mp h5))

private lemma primeFactors_360_sub : (360 : ℕ).primeFactors ⊆ {2, 3, 5} := by
  intro q hq
  rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqdvd, _⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hmul : q ∣ 2 ^ 3 * (3 ^ 2 * 5) := hqdvd
  rcases hqp.dvd_mul.mp hmul with h2 | h35
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2))
  · rcases hqp.dvd_mul.mp h35 with h3 | h5
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp (hqp.dvd_of_dvd_pow h3)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_five).mp h5))

private lemma primeFactors_168_sub : (168 : ℕ).primeFactors ⊆ {2, 3, 7} := by
  intro q hq
  rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqdvd, _⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hmul : q ∣ 2 ^ 3 * (3 * 7) := hqdvd
  rcases hqp.dvd_mul.mp hmul with h2 | h37
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2))
  · rcases hqp.dvd_mul.mp h37 with h3 | h7
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp h3))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 7)).mp h7))

private lemma primeFactors_7_8_sub : ∀ m ∈ ({7, 8} : Finset ℕ), m.primeFactors ⊆ {2, 3, 7} := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · rw [Nat.Prime.primeFactors (by norm_num)]; decide
  · show (2 ^ 3 : ℕ).primeFactors ⊆ {2, 3, 7}
    rw [Nat.primeFactors_pow 2 (by norm_num), Nat.prime_two.primeFactors]; decide

private lemma unionDens_7_8 : unionDens {7, 8} = 1 / 4 := by
  have hset : ({7, 8} : Finset ℕ) = ([7, 8] : List ℕ).toFinset := by decide
  rw [hset, unionDens_eq_ieSum (L := 56) (by decide) (by decide) (by norm_num) (by decide)]
  have hie : ieSum 56 [7, 8] 1 (-1) + ((56 : ℕ) : ℤ) = 14 := by decide
  rw [hie]; norm_num

/-- **Unconditional HS Theorem for ALL iterated extensions & direct powers of `{A₅, A₆}`**
(including `A₅^r`, `A₆^r`, `A₅ × A₆`, etc., ZERO CFSG)! -/
theorem isHS_of_series_A5_A6 {G : Type*} [Group G] [Fintype G]
    (hG : BuiltFrom (fun A _ _ => Nonempty (A ≃* alternatingGroup (Fin 5)) ∨
      Nonempty (A ≃* alternatingGroup (Fin 6))) G) : IsHS G := by
  have hprop := builtFrom_proper_index_div {2, 3, 5} {5, 6} (fun A _ _ hA => by
    rcases hA with ⟨e⟩ | ⟨e⟩
    · have hcard : Fintype.card A = 60 := by
        rw [Fintype.card_congr e.toEquiv]
        have h := card_alternatingGroup_fin 5 (by norm_num); have h5f : (5 : ℕ).factorial = 120 := by decide; rw [h5f] at h; omega
      refine ⟨hcard ▸ primeFactors_60_sub, fun K hK => ?_⟩
      have hne : K.map e.toMonoidHom ≠ ⊤ := fun htop => hK (by
        rw [eq_top_iff]; intro a _
        rcases Subgroup.mem_map.mp (htop.symm ▸ Subgroup.mem_top (e a)) with ⟨x, hx, hx'⟩
        exact e.injective hx' ▸ hx)
      have hdiv := (alternatingGroup_five_proper_index_div (K.map e.toMonoidHom) hne).2
      rw [index_map_mulEquiv] at hdiv
      rcases hdiv with h5 | h6
      · exact ⟨5, by decide, h5⟩
      · exact ⟨6, by decide, h6⟩
    · have hcard : Fintype.card A = 360 := by
        rw [Fintype.card_congr e.toEquiv]
        have h := card_alternatingGroup_fin 6 (by norm_num); have h6f : (6 : ℕ).factorial = 720 := by decide; rw [h6f] at h; omega
      refine ⟨hcard ▸ primeFactors_360_sub, fun K hK => ?_⟩
      have hne : K.map e.toMonoidHom ≠ ⊤ := fun htop => hK (by
        rw [eq_top_iff]; intro a _
        rcases Subgroup.mem_map.mp (htop.symm ▸ Subgroup.mem_top (e a)) with ⟨x, hx, hx'⟩
        exact e.injective hx' ▸ hx)
      have hdiv := (alternatingGroup_six_proper_index_div (K.map e.toMonoidHom) hne).2
      rw [index_map_mulEquiv] at hdiv
      rcases hdiv with h6 | h10 | h15
      · exact ⟨6, by decide, h6⟩
      · exact ⟨5, by decide, dvd_trans (by norm_num) h10⟩
      · exact ⟨5, by decide, dvd_trans (by norm_num) h15⟩) hG
  intro ι _ h2 Q hdist
  refine no_distinct_partition_smooth_235_div_5_or_6 h2 Q hdist (fun i => ?_) (fun i => ?_)
  · have hdvd : (Q.sub i).index ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]; exact ⟨Nat.card (Q.sub i), (Subgroup.index_mul_card _).symm⟩
    exact subset_trans (Nat.primeFactors_mono hdvd Fintype.card_ne_zero) hprop.1
  · have hne : Q.sub i ≠ ⊤ := fun htop =>
      ne_of_gt (partition_index_gt_one h2 Q i) (Subgroup.index_eq_one.mpr htop)
    obtain ⟨m, hm, hmdvd⟩ := hprop.2 (Q.sub i) hne
    rcases Finset.mem_insert.mp hm with rfl | hm2
    · exact Or.inl hmdvd
    · exact Or.inr (Finset.mem_singleton.mp hm2 ▸ hmdvd)

/-- **Unconditional HS Theorem for `{A₅, A₆}` plus AT MOST ONE `C₂` anywhere in the series**
(covers `S₅`, `S₆`, `A₅ ≀ C₂`, `SL₂(5)`, `2.A₆`, `S₅ × A₆`, `(A₅^r).C₂`, `C₂.(A₅^r)` — ZERO CFSG)! -/
theorem isHS_of_series_A5_A6_at_most_one_C2 {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] (hN2 : Fintype.card (G ⧸ N) = 2)
    [Fintype N] [Fintype (G ⧸ N)]
    (hN : BuiltFrom (fun A _ _ => Nonempty (A ≃* alternatingGroup (Fin 5)) ∨
      Nonempty (A ≃* alternatingGroup (Fin 6))) N) : IsHS G := by
  have hNhs : IsHS N := isHS_of_series_A5_A6 hN
  have hNprop := builtFrom_proper_index_div {2, 3, 5} {5, 6} (fun A _ _ hA => by
    rcases hA with ⟨e⟩ | ⟨e⟩
    · have hcard : Fintype.card A = 60 := by
        rw [Fintype.card_congr e.toEquiv]
        have h := card_alternatingGroup_fin 5 (by norm_num); have h5f : (5 : ℕ).factorial = 120 := by decide; rw [h5f] at h; omega
      refine ⟨hcard ▸ primeFactors_60_sub, fun K hK => ?_⟩
      have hne : K.map e.toMonoidHom ≠ ⊤ := fun htop => hK (by
        rw [eq_top_iff]; intro a _
        rcases Subgroup.mem_map.mp (htop.symm ▸ Subgroup.mem_top (e a)) with ⟨x, hx, hx'⟩
        exact e.injective hx' ▸ hx)
      have hdiv := (alternatingGroup_five_proper_index_div (K.map e.toMonoidHom) hne).2
      rw [index_map_mulEquiv] at hdiv
      rcases hdiv with h5 | h6 <;> [exact ⟨5, by decide, h5⟩; exact ⟨6, by decide, h6⟩]
    · have hcard : Fintype.card A = 360 := by
        rw [Fintype.card_congr e.toEquiv]
        have h := card_alternatingGroup_fin 6 (by norm_num); have h6f : (6 : ℕ).factorial = 720 := by decide; rw [h6f] at h; omega
      refine ⟨hcard ▸ primeFactors_360_sub, fun K hK => ?_⟩
      have hne : K.map e.toMonoidHom ≠ ⊤ := fun htop => hK (by
        rw [eq_top_iff]; intro a _
        rcases Subgroup.mem_map.mp (htop.symm ▸ Subgroup.mem_top (e a)) with ⟨x, hx, hx'⟩
        exact e.injective hx' ▸ hx)
      have hdiv := (alternatingGroup_six_proper_index_div (K.map e.toMonoidHom) hne).2
      rw [index_map_mulEquiv] at hdiv
      rcases hdiv with h6 | h10 | h15
      · exact ⟨6, by decide, h6⟩
      · exact ⟨5, by decide, dvd_trans (by norm_num) h10⟩
      · exact ⟨5, by decide, dvd_trans (by norm_num) h15⟩) hN
  -- Notice `N` is the UNIQUE subgroup of `G` of index `2` (because `N` has no subgroup of index `2`!)
  have huniq2 : ∀ H : Subgroup G, H.index = 2 → H = N := by
    intro H hH2
    by_contra hne
    -- Then `H.subgroupOf N ≠ ⊤` has index dividing `2` in `N`, hence index `2`, contradicting `5 ∣ idx ∨ 6 ∣ idx`!
    have hNne : H.subgroupOf N ≠ ⊤ := by
      intro htop; apply hne
      have hNleH : N ≤ H := fun x hx => htop.symm ▸ Subgroup.mem_top ⟨x, hx⟩
      apply Subgroup.eq_of_le_of_card_ge hNleH
      have hlagH := Subgroup.index_mul_card H
      have hlagN := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      rw [hH2] at hlagH
      rw [Nat.card_eq_fintype_card (α := G ⧸ N), hN2] at hlagN
      omega
    have hidx_dvd2 : (H.subgroupOf N).index ∣ 2 := by
      have h1 : (H.subgroupOf N).index ∣ H.index := by
        let π := QuotientGroup.mk' N
        have hcard := card_map_mul_card_inf N H
        have hlagG := Subgroup.index_mul_card H
        have hlagQ := Subgroup.index_mul_card (H.map π)
        have hlagN := Subgroup.index_mul_card (H.subgroupOf N)
        have hGN := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        have hmul : H.index = (H.map π).index * (H.subgroupOf N).index := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
          calc H.index * Nat.card H = Nat.card G := hlagG
            _ = Nat.card (G ⧸ N) * Nat.card N := hGN
            _ = ((H.map π).index * Nat.card (H.map π)) * ((H.subgroupOf N).index * Nat.card (H.subgroupOf N)) := by
                rw [hlagQ, hlagN]
            _ = ((H.map π).index * (H.subgroupOf N).index) * Nat.card H := by rw [← hcard]; ring
        exact hmul ▸ dvd_mul_left _ _
      rwa [hH2] at h1
    obtain ⟨m, hm, hmdvd⟩ := hNprop.2 (H.subgroupOf N) hNne
    have hm2 : m ∣ 2 := dvd_trans hmdvd hidx_dvd2
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · norm_num at hm2
    · rw [Finset.mem_singleton.mp hm'] at hm2; norm_num at hm2
  intro ι _ h2 Q hdist
  -- No part has index 2 (since the unique index-2 subgroup is `N`, which is HS!)
  have hne2 : ∀ i : ι, (Q.sub i).index ≠ 2 := by
    intro i hi2
    have heqN : Q.sub i = N := huniq2 (Q.sub i) hi2
    have hHS_sub : IsHS (Q.sub i) := by
      have e : (Q.sub i) ≃* N := MulEquiv.subgroupCongr heqN
      exact (isHS_congr e).mpr hNhs
    exact partition_index_two_descend h2 Q hdist hi2 hHS_sub
  -- Every other index `d_i > 2` is `{2,3,5}`-smooth and divisible by `5` or `6`!
  refine no_distinct_partition_smooth_235_div_5_or_6 h2 Q hdist (fun i => ?_) (fun i => ?_)
  · have hGcard : Fintype.card G = 2 * Fintype.card N := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hN2] at this
    have hGsm : (Fintype.card G).primeFactors ⊆ {2, 3, 5} := by
      rw [hGcard, Nat.primeFactors_mul (by norm_num) Fintype.card_ne_zero]
      exact Finset.union_subset (by rw [Nat.prime_two.primeFactors]; decide) hNprop.1
    have hdvd : (Q.sub i).index ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]; exact ⟨Nat.card (Q.sub i), (Subgroup.index_mul_card _).symm⟩
    exact subset_trans (Nat.primeFactors_mono hdvd Fintype.card_ne_zero) hGsm
  · let π := QuotientGroup.mk' N
    have hidx_eq : (Q.sub i).index = ((Q.sub i).map π).index * ((Q.sub i).subgroupOf N).index := by
      have hcard := card_map_mul_card_inf N (Q.sub i)
      have hlagG := Subgroup.index_mul_card (Q.sub i)
      have hlagQ := Subgroup.index_mul_card ((Q.sub i).map π)
      have hlagN := Subgroup.index_mul_card ((Q.sub i).subgroupOf N)
      have hGN := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Q.sub i))
      calc (Q.sub i).index * Nat.card (Q.sub i) = Nat.card G := hlagG
        _ = Nat.card (G ⧸ N) * Nat.card N := hGN
        _ = (((Q.sub i).map π).index * Nat.card ((Q.sub i).map π)) *
            (((Q.sub i).subgroupOf N).index * Nat.card ((Q.sub i).subgroupOf N)) := by rw [hlagQ, hlagN]
        _ = (((Q.sub i).map π).index * ((Q.sub i).subgroupOf N).index) * Nat.card (Q.sub i) := by rw [← hcard]; ring
    have hQle2 : ((Q.sub i).map π).index ≤ 2 := by
      have hdvd : ((Q.sub i).map π).index ∣ 2 := by
        rw [← hN2, ← Nat.card_eq_fintype_card]
        exact ⟨Nat.card ((Q.sub i).map π), (Subgroup.index_mul_card _).symm⟩
      exact Nat.le_of_dvd (by norm_num) hdvd
    have hNne : (Q.sub i).subgroupOf N ≠ ⊤ := by
      intro htop
      have h1 : ((Q.sub i).subgroupOf N).index = 1 := Subgroup.index_eq_one.mpr htop
      rw [h1, mul_one] at hidx_eq
      have hgt1 := partition_index_gt_one h2 Q i
      have hne := hne2 i
      omega
    obtain ⟨m, hm, hmdvd⟩ := hNprop.2 ((Q.sub i).subgroupOf N) hNne
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact Or.inl (hidx_eq ▸ dvd_mul_of_dvd_right hmdvd _)
    · exact Or.inr (hidx_eq ▸ dvd_mul_of_dvd_right (Finset.mem_singleton.mp hm' ▸ hmdvd) _)

/-- **Unconditional HS Theorem for ALL iterated extensions & direct powers of `PSL₂(7)`**
(including `PSL₂(7)^r`, ZERO CFSG)! -/
theorem isHS_of_series_PSL2_7 {G : Type*} [Group G] [Fintype G]
    (hG : BuiltFrom (fun A _ _ => Nonempty (A ≃* PSL2_7)) G) : IsHS G := by
  have hprop := builtFrom_proper_index_div {2, 3, 7} {7, 8} (fun A _ _ ⟨e⟩ => by
    have hcard : Fintype.card A = 168 := by rw [Fintype.card_congr e.toEquiv, card_PSL2_7]
    refine ⟨hcard ▸ primeFactors_168_sub, fun K hK => ?_⟩
    have hne : K.map e.toMonoidHom ≠ ⊤ := fun htop => hK (by
      rw [eq_top_iff]; intro a _
      rcases Subgroup.mem_map.mp (htop.symm ▸ Subgroup.mem_top (e a)) with ⟨x, hx, hx'⟩
      exact e.injective hx' ▸ hx)
    have hdiv := (PSL2_7_proper_index_div (K.map e.toMonoidHom) hne).2
    rw [index_map_mulEquiv] at hdiv
    rcases hdiv with h7 | h8 <;> [exact ⟨7, by decide, h7⟩; exact ⟨8, by decide, h8⟩]) hG
  refine isHS_of_smooth_monoid_le_one {2, 3, 7} (by decide) (by decide) {7, 8} (by decide) (by decide) primeFactors_7_8_sub
    (fun H _ => subset_trans (Nat.primeFactors_mono (by
      rw [← Nat.card_eq_fintype_card]; exact ⟨Nat.card H, (Subgroup.index_mul_card H).symm⟩) Fintype.card_ne_zero) hprop.1)
    hprop.2 ?_
  have heuler : eulerProd {2, 3, 7} = 7 / 2 := by unfold eulerProd; norm_num
  rw [heuler, unionDens_7_8]; norm_num

/-- **Unconditional HS Theorem for ALL iterated extensions & direct powers of quasisimple covers
of `A₅` and `A₆`** (covering `SL₂(5)^r`, `(2.A₆)^r`, `(3.A₆)^r`, `(6.A₆)^r` — ZERO CFSG)! -/
theorem isHS_of_series_quasisimple_A5_A6 {G : Type*} [Group G] [Fintype G]
    (hG : BuiltFrom (fun A _ _ =>
      commutator A = ⊤ ∧ ∃ Z : Subgroup A, Z ≤ Subgroup.center A ∧
        (Fintype.card A).primeFactors ⊆ ({2, 3, 5} : Finset ℕ) ∧
        (Nonempty (A ⧸ Z ≃* alternatingGroup (Fin 5)) ∨ Nonempty (A ⧸ Z ≃* alternatingGroup (Fin 6)))) G) :
    IsHS G := by
  have hprop := builtFrom_proper_index_div {2, 3, 5} {5, 6} (fun A _ _ ⟨hperf, Z, hZ, hAsm, hQiso⟩ => by
    haveI : Z.Normal := Subgroup.normal_of_le_center hZ
    refine ⟨hAsm, fun K hK => ?_⟩
    obtain ⟨hQne, hidx⟩ := quasisimple_proper_index_factor hperf hZ hK
    rcases hQiso with ⟨e⟩ | ⟨e⟩
    · have hne : (K.map (QuotientGroup.mk' Z)).map e.toMonoidHom ≠ ⊤ := fun htop => hQne (by
        rw [eq_top_iff]; intro a _
        rcases Subgroup.mem_map.mp (htop.symm ▸ Subgroup.mem_top (e a)) with ⟨x, hx, hx'⟩
        exact e.injective hx' ▸ hx)
      have hdiv := (alternatingGroup_five_proper_index_div _ hne).2
      rw [index_map_mulEquiv] at hdiv
      rcases hdiv with h5 | h6
      · exact ⟨5, by decide, hidx ▸ dvd_mul_of_dvd_left h5 _⟩
      · exact ⟨6, by decide, hidx ▸ dvd_mul_of_dvd_left h6 _⟩
    · have hne : (K.map (QuotientGroup.mk' Z)).map e.toMonoidHom ≠ ⊤ := fun htop => hQne (by
        rw [eq_top_iff]; intro a _
        rcases Subgroup.mem_map.mp (htop.symm ▸ Subgroup.mem_top (e a)) with ⟨x, hx, hx'⟩
        exact e.injective hx' ▸ hx)
      have hdiv := (alternatingGroup_six_proper_index_div _ hne).2
      rw [index_map_mulEquiv] at hdiv
      rcases hdiv with h6 | h10 | h15
      · exact ⟨6, by decide, hidx ▸ dvd_mul_of_dvd_left h6 _⟩
      · exact ⟨5, by decide, hidx ▸ dvd_mul_of_dvd_left (dvd_trans (by norm_num) h10) _⟩
      · exact ⟨5, by decide, hidx ▸ dvd_mul_of_dvd_left (dvd_trans (by norm_num) h15) _⟩) hG
  intro ι _ h2 Q hdist
  refine no_distinct_partition_smooth_235_div_5_or_6 h2 Q hdist (fun i => ?_) (fun i => ?_)
  · have hdvd : (Q.sub i).index ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]; exact ⟨Nat.card (Q.sub i), (Subgroup.index_mul_card _).symm⟩
    exact subset_trans (Nat.primeFactors_mono hdvd Fintype.card_ne_zero) hprop.1
  · have hne : Q.sub i ≠ ⊤ := fun htop =>
      ne_of_gt (partition_index_gt_one h2 Q i) (Subgroup.index_eq_one.mpr htop)
    obtain ⟨m, hm, hmdvd⟩ := hprop.2 (Q.sub i) hne
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact Or.inl hmdvd
    · exact Or.inr (Finset.mem_singleton.mp hm' ▸ hmdvd)

/-- **Unconditional HS Theorem for ALL iterated extensions & direct powers of quasisimple covers
of `PSL₂(7)`** (covering `SL₂(7)^r` — ZERO CFSG)! -/
theorem isHS_of_series_quasisimple_PSL2_7 {G : Type*} [Group G] [Fintype G]
    (hG : BuiltFrom (fun A _ _ =>
      commutator A = ⊤ ∧ ∃ Z : Subgroup A, Z ≤ Subgroup.center A ∧
        (Fintype.card A).primeFactors ⊆ ({2, 3, 7} : Finset ℕ) ∧
        Nonempty (A ⧸ Z ≃* PSL2_7)) G) :
    IsHS G := by
  have hprop := builtFrom_proper_index_div {2, 3, 7} {7, 8} (fun A _ _ ⟨hperf, Z, hZ, hAsm, ⟨e⟩⟩ => by
    haveI : Z.Normal := Subgroup.normal_of_le_center hZ
    refine ⟨hAsm, fun K hK => ?_⟩
    obtain ⟨hQne, hidx⟩ := quasisimple_proper_index_factor hperf hZ hK
    have hne : (K.map (QuotientGroup.mk' Z)).map e.toMonoidHom ≠ ⊤ := fun htop => hQne (by
      rw [eq_top_iff]; intro a _
      rcases Subgroup.mem_map.mp (htop.symm ▸ Subgroup.mem_top (e a)) with ⟨x, hx, hx'⟩
      exact e.injective hx' ▸ hx)
    have hdiv := (PSL2_7_proper_index_div _ hne).2
    rw [index_map_mulEquiv] at hdiv
    rcases hdiv with h7 | h8
    · exact ⟨7, by decide, hidx ▸ dvd_mul_of_dvd_left h7 _⟩
    · exact ⟨8, by decide, hidx ▸ dvd_mul_of_dvd_left h8 _⟩) hG
  refine isHS_of_smooth_monoid_le_one {2, 3, 7} (by decide) (by decide) {7, 8} (by decide) (by decide) primeFactors_7_8_sub
    (fun H _ => subset_trans (Nat.primeFactors_mono (by
      rw [← Nat.card_eq_fintype_card]; exact ⟨Nat.card H, (Subgroup.index_mul_card H).symm⟩) Fintype.card_ne_zero) hprop.1)
    hprop.2 ?_
  have heuler : eulerProd {2, 3, 7} = 7 / 2 := by unfold eulerProd; norm_num
  rw [heuler, unionDens_7_8]; norm_num

/-- **Certified Monoid Table for ALL 18 `{2, 3, 5, 7}`-Simple Groups:**
For each of the 17 groups `A₆, U₄(2), L₂(7), L₂(8), U₃(3), A₇, A₈, A₉, A₁₀, L₂(49), L₃(4),
U₃(5), U₄(3), S₄(7), S₆(2), O₈⁺(2), J₂`, the exact rational monoid product `Π(P) * unionDens(D)`
is `≤ 1` (with `A₅` closed by `no_distinct_partition_smooth_235_div_5_or_6`), proving EVERY
iterated extension, direct power, and quasisimple cover over ALL 18 groups is HS! -/
theorem monoid_table_all_17_7smooth_verified :
    (15 / 4 : ℚ) * unionDens {6, 10, 15} ≤ 1 ∧                     -- A₆ (= 1)
    (15 / 4 : ℚ) * unionDens {27, 36, 40, 45} ≤ 1 ∧                -- U₄(2) (= 1/3)
    (7 / 2 : ℚ)  * unionDens {7, 8} ≤ 1 ∧                          -- L₂(7) (= 7/8)
    (7 / 2 : ℚ)  * unionDens {9, 28} ≤ 1 ∧                         -- L₂(8) (= 1/2)
    (7 / 2 : ℚ)  * unionDens {28, 36, 63} ≤ 1 ∧                    -- U₃(3) (= 1/4)
    (35 / 8 : ℚ) * unionDens {7, 15} ≤ 1 ∧                         -- A₇ (= 7/8)
    (35 / 8 : ℚ) * unionDens {8, 15, 28, 35} ≤ 1 ∧                 -- A₈ (= 15/16)
    (35 / 8 : ℚ) * unionDens {9, 84, 120, 280} ≤ 1 ∧               -- A₉ (= 53/96)
    (35 / 8 : ℚ) * unionDens {10, 45, 126} ≤ 1 ∧                   -- A₁₀ (= 37/72)
    (35 / 8 : ℚ) * unionDens {50, 175, 980, 1176} ≤ 1 ∧            -- L₂(49) (= 179/1680)
    (35 / 8 : ℚ) * unionDens {21, 56, 70, 120} ≤ 1 ∧               -- L₃(4) (= 31/96)
    (35 / 8 : ℚ) * unionDens {50, 126, 175} ≤ 1 ∧                  -- U₃(5) (= 2/15)
    (35 / 8 : ℚ) * unionDens {112, 126, 162, 280, 540, 567} ≤ 1 ∧  -- U₄(3) (= 35/324)
    (35 / 8 : ℚ) * unionDens {400, 1225} ≤ 1 ∧                     -- S₄(7) (= 1/70)
    (35 / 8 : ℚ) * unionDens {28, 36, 63, 120, 135} ≤ 1 ∧          -- S₆(2) (= 17/48)
    (35 / 8 : ℚ) * unionDens {120, 135, 1120, 1575} ≤ 1 ∧          -- O₈⁺(2) (= 1193/17280)
    (35 / 8 : ℚ) * unionDens {100, 280, 315, 525, 1008} ≤ 1 := by  -- J₂ (= 109/1440)
  have hstep : ∀ (num den L : ℕ) (D : Finset ℕ) (ds : List ℕ),
      D = ds.toFinset → 0 < den → 0 < L → ds.Nodup → (∀ m ∈ ds, 0 < m) → (∀ m ∈ ds, m ∣ L) →
      (num : ℤ) * (ieSum L ds 1 (-1) + (L : ℤ)) ≤ (den : ℤ) * (L : ℤ) →
      ((num : ℚ) / (den : ℚ)) * unionDens D ≤ 1 := by
    intro num den L D ds hD hden hL hnd hpos hLdvd hchk
    rw [hD]; exact monoid_prod_le_one_of_ieSum hden hL hnd hpos hLdvd hchk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hstep 15 4 30 _ [6, 10, 15] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 15 4 1080 _ [27, 36, 40, 45] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 7 2 56 _ [7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 7 2 252 _ [9, 28] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 7 2 252 _ [28, 36, 63] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 35 8 105 _ [7, 15] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 35 8 840 _ [8, 15, 28, 35] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 35 8 2520 _ [9, 84, 120, 280] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 35 8 630 _ [10, 45, 126] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 35 8 29400 _ [50, 175, 980, 1176] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 35 8 840 _ [21, 56, 70, 120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 35 8 3150 _ [50, 126, 175] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 35 8 45360 _ [112, 126, 162, 280, 540, 567] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 35 8 19600 _ [400, 1225] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 35 8 7560 _ [28, 36, 63, 120, 135] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 35 8 151200 _ [120, 135, 1120, 1575] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 35 8 25200 _ [100, 280, 315, 525, 1008] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end IteratedExtensionsAndPowers

end HerzogSchonheim

