module

public import HerzogSchonheim.FiniteCertificates
public import HerzogSchonheim.MonoidAndQuasisimple

/-!
# Main Breakthrough Theorems (Zero CFSG Core, Zero `sorry`, Zero `native_decide`)

This file assembles Engines 1 & 2 (`SunDefect.lean`, `NonSolvableMenon.lean`), the Monoid &
Quasisimple engine (`MonoidAndQuasisimple.lean`), and the Elementary Analytic + Sound Finite
Certificate package (`AnalyticBounds.lean`, `FiniteCertificates.lean`) into our headline theorems:

1. **`solvable_isHS`:** Self-contained proof of Menon's 2026 Solvable Theorem (every finite
   solvable group satisfies the Herzog–Schönheim Conjecture) via Engine 1 + Engine 2.
2. **`theoremA_PSL2_r_all_primes`:** **Parametric Theorem A (all primes `r ≥ 7`):**
   Takes Dickson's subgroup-order classification (`HasDicksonOrders T r`), automorphism-order
   coprimality (`hAut`), and `r'`-index maximal subgroup divisibility (`hLoc7`, `hLoc11`) as
   explicit Lean hypotheses, and proves `IsHS G` for every finite group `G` with
   `HasUniqueNonabelianCF G T`.
3. **`theoremA_PSL2_7_unconditional`:** **Unconditional Theorem A at `r = 7`:**
   Every finite group `G` with `HasUniqueNonabelianCF G PSL2_7` (arbitrary solvable radical &
   quotient) satisfies the Herzog–Schönheim Conjecture from bare Mathlib definitions.
4. **`theoremA_A5_no_nonuniversal_ge_11` & `theoremA_A5_extensions_isHS`:**
   Unconditional `p ≥ 11` elimination for unique nonabelian CF `A₅` using exact `δ(A₅) = 8/7`
   and `|MulAut A₅| ≤ 120`, plus reduction to the explicit `{2,3,5,7}`-quotient HS base
   hypothesis `hBase`.
5. **`theoremB_PSL2_7_homogeneous_powers`:** Separate concrete unconditional theorem for
   `AllNonabelianCFsIso G PSL2_7` with `P^+(|G|) ≤ 7`.
6. **`theoremB1_An_homogeneous_powers`:** **Parametric Theorem B1 (`n ≥ 11`, `P^+(|G|) ≤ n`):**
   Takes explicit Jordan (1873), Bochert (1889), and small-`n` (`11 ≤ n ≤ 15`) subgroup-index
   hypotheses on `S`, and proves `IsHS G` whenever `AllNonabelianCFsIso G S` and `P^+(|G|) ≤ n`.
7. **`theoremB2_PSL2q_homogeneous_powers`:** **Parametric Theorem B2 (`p ≥ 11` prime,
   `q ≥ p - 1`, `P^+(|G|) ≤ p`):** Takes explicit three-branch Dickson reciprocal-sum bounds
   (`hcase`) on the `p'`-index maximal subgroup indices of `S`, and proves `IsHS G` whenever
   `AllNonabelianCFsIso G S` and `P^+(|G|) ≤ p`.
-/

@[expose] public section

namespace HerzogSchonheim

open scoped BigOperators
open Finset

/-! ### Section 1: Helper Lemmas for Largest Prime Factor & Composition Factors -/

section CompositionFactorHelpers

private lemma normal_comap {A B : Type*} [Group A] [Group B] (f : A →* B) (K : Subgroup B)
    [K.Normal] : (K.comap f).Normal :=
  ⟨fun x hx g => by
    change f (g * x * g⁻¹) ∈ K
    rw [map_mul, map_mul, map_inv]
    exact ‹K.Normal›.conj_mem (f x) hx (f g)⟩

private lemma normal_subgroupOf {A : Type*} [Group A] (K : Subgroup A) [K.Normal]
    (H : Subgroup A) : (K.subgroupOf H).Normal :=
  normal_comap H.subtype K

private lemma normal_map_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (K : Subgroup A) [K.Normal] : (K.map e.toMonoidHom).Normal :=
  map_normal_of_surj e.toMonoidHom e.surjective K inferInstance

private lemma isSimpleGroup_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    [IsSimpleGroup A] : IsSimpleGroup B := by
  haveI : Nontrivial B := by
    obtain ⟨a, b, hab⟩ := (inferInstance : Nontrivial A)
    exact ⟨⟨e a, e b, fun h => hab (e.injective h)⟩⟩
  refine ⟨fun K hKn => ?_⟩
  haveI : K.Normal := hKn
  haveI : (K.comap e.toMonoidHom).Normal := normal_comap e.toMonoidHom K
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (K.comap e.toMonoidHom) with hbot | htop
  · left
    rw [eq_bot_iff]
    intro y hy
    have h1 : e.symm y ∈ K.comap e.toMonoidHom := by
      change e (e.symm y) ∈ K; simpa using hy
    rw [hbot, Subgroup.mem_bot] at h1
    have := congrArg e h1
    simpa using this
  · right
    rw [eq_top_iff]
    intro y _
    have h1 : e.symm y ∈ K.comap e.toMonoidHom := htop ▸ Subgroup.mem_top _
    change e (e.symm y) ∈ K at h1
    simpa using h1

private lemma isSolvable_of_isMulCommutative {A : Type*} [Group A] (h : IsMulCommutative A) :
    Group.IsSolvable A := by
  refine ⟨⟨1, ?_⟩⟩
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero, eq_bot_iff, Subgroup.commutator_le]
  intro x _ y _
  letI : Bracket A A := commutatorElement
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
  exact h.is_comm.comm x y

private lemma isMulCommutative_of_isSimpleGroup_of_isSolvable {H : Type*} [Group H]
    [IsSimpleGroup H] [Group.IsSolvable H] : IsMulCommutative H := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator H) with hab | htop
  · refine ⟨⟨fun x y => ?_⟩⟩
    letI : Bracket H H := commutatorElement
    have hcomm : ⁅x, y⁆ ∈ (⊥ : Subgroup H) :=
      hab ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hcomm
    exact hcomm.eq
  · exfalso
    have hder : ∀ k : ℕ, Subgroup.derivedSeries H k = ⊤ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Subgroup.derivedSeries_succ, ihk]
        exact htop
    obtain ⟨k, hk⟩ := (inferInstance : Group.IsSolvable H).solvable
    have htb : (⊤ : Subgroup H) = ⊥ := (hder k).symm.trans hk
    obtain ⟨a, b, hab⟩ := (inferInstance : Nontrivial H)
    have ha := Subgroup.mem_bot.mp (htb ▸ Subgroup.mem_top a)
    have hb := Subgroup.mem_bot.mp (htb ▸ Subgroup.mem_top b)
    exact hab (ha.trans hb.symm)

private lemma isSolvable_of_injective {A B : Type*} [Group A] [Group B] [Group.IsSolvable B]
    (f : A →* B) (hf : Function.Injective f) : Group.IsSolvable A := by
  haveI : Group.IsSolvable f.range := inferInstance
  let e : A ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  exact solvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

private noncomputable def quotientBotEquiv (A : Type*) [Group A] :
    A ≃* A ⧸ (⊥ : Subgroup A) :=
  MulEquiv.ofBijective (QuotientGroup.mk' ⊥)
    ⟨(MonoidHom.ker_eq_bot_iff _).mp (by rw [QuotientGroup.ker_mk']),
     QuotientGroup.mk'_surjective ⊥⟩

private noncomputable def thirdIsoEquiv {A : Type*} [Group A] (N : Subgroup A) [N.Normal]
    (R : Subgroup (A ⧸ N)) [R.Normal] :
    A ⧸ (R.comap (QuotientGroup.mk' N)) ≃* (A ⧸ N) ⧸ R := by
  let ψ : A →* (A ⧸ N) ⧸ R := (QuotientGroup.mk' R).comp (QuotientGroup.mk' N)
  have hsurj : Function.Surjective ψ := (QuotientGroup.mk'_surjective R).comp (QuotientGroup.mk'_surjective N)
  have hker : ψ.ker = R.comap (QuotientGroup.mk' N) := by
    ext x; simp [ψ, QuotientGroup.eq_one_iff]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)

private lemma orderOf_two_zmod7 : orderOf ((2 : ℕ) : ZMod 7) = 3 := by
  rw [Nat.cast_ofNat, orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, fun m hm hm0 => by interval_cases m <;> decide⟩

private lemma orderOf_three_zmod7 : orderOf ((3 : ℕ) : ZMod 7) = 6 := by
  rw [Nat.cast_ofNat, orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, fun m hm hm0 => by interval_cases m <;> decide⟩

private lemma orderOf_five_zmod7 : orderOf ((5 : ℕ) : ZMod 7) = 6 := by
  rw [Nat.cast_ofNat, orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, fun m hm hm0 => by interval_cases m <;> decide⟩

private lemma alternatingGroup_five_nonabelian :
    ¬ IsMulCommutative (alternatingGroup (Fin 5)) := by
  intro hc
  haveI : Group.IsSolvable (alternatingGroup (Fin 5)) := isSolvable_of_isMulCommutative hc
  have h1 : sunDefect (alternatingGroup (Fin 5)) = 1 := sunDefect_solvable
  rw [sunDefect_alternatingGroup_five] at h1
  norm_num at h1

private lemma sum_image_le_of_nonneg' {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

/-- Every finite group of order `> 1` either has all prime divisors `≤ 3` or has a largest prime
divisor `p ≥ 5`. -/
lemma exists_largest_prime_of_not_le_three {G : Type*} [Group G] [Fintype G]
    (hnot : ¬ ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ 3) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Fintype.card G ∧
      ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ p := by
  push Not at hnot
  rcases hnot with ⟨q₀, hq₀p, hq₀dvd, hq₀gt3⟩
  have hne : (Fintype.card G).primeFactors.Nonempty :=
    ⟨q₀, Nat.mem_primeFactors.mpr ⟨hq₀p, hq₀dvd, Fintype.card_ne_zero⟩⟩
  let p := (Fintype.card G).primeFactors.max' hne
  have hpmem : p ∈ (Fintype.card G).primeFactors := Finset.max'_mem _ hne
  rcases Nat.mem_primeFactors.mp hpmem with ⟨hpp, hpdvd, _⟩
  have hq₀le : q₀ ≤ p := Finset.le_max' _ q₀
    (Nat.mem_primeFactors.mpr ⟨hq₀p, hq₀dvd, Fintype.card_ne_zero⟩)
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp4 : p = 4 := by omega
    rw [hp4] at hpp; norm_num at hpp
  refine ⟨p, hpp, hp5, hpdvd, ?_⟩
  intro q hqp hqdvd
  exact Finset.le_max' _ q (Nat.mem_primeFactors.mpr ⟨hqp, hqdvd, Fintype.card_ne_zero⟩)

/-- Every finite group whose nonabelian simple minimal normal subquotients all have order divisible
by `p`, yet `p ∤ |Q|`, is **solvable**! (3-line proof by strong induction via `minimal_normal_decomposition`.) -/
lemma isSolvable_of_no_nonabelian_factor {Q : Type*} [Group Q] [Fintype Q]
    (hno : ∀ (R : Subgroup Q) [R.Normal] (N : Subgroup (Q ⧸ R)) [N.Normal]
      (T : Subgroup N) [T.Normal], IsSimpleGroup T → ¬ IsMulCommutative T → False) :
    Group.IsSolvable Q := by
  classical
  -- Strong induction on `n = Fintype.card Q`
  suffices h : ∀ n : ℕ, ∀ (A : Type _) [Group A] [Fintype A], Fintype.card A = n →
      (∀ (R : Subgroup A) [R.Normal] (N : Subgroup (A ⧸ R)) [N.Normal]
        (T : Subgroup N) [T.Normal], IsSimpleGroup T → ¬ IsMulCommutative T → False) →
      Group.IsSolvable A from h (Fintype.card Q) Q rfl hno
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ hcard hnoA
    by_cases h1 : Fintype.card A ≤ 1
    · haveI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp h1
      infer_instance
    · -- Pick a minimal nontrivial normal subgroup `N` of `A`!
      letI : Fintype (Subgroup A) := Fintype.ofFinite _
      let S := (Finset.univ : Finset (Subgroup A)).filter (fun K => K.Normal ∧ K ≠ ⊥)
      have hSne : S.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, by
        intro htb
        have : Fintype.card A ≤ 1 := by
          rw [Fintype.card_le_one_iff]
          intro x y
          have hx : x ∈ (⊥ : Subgroup A) := htb ▸ Subgroup.mem_top x
          have hy : y ∈ (⊥ : Subgroup A) := htb ▸ Subgroup.mem_top y
          rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]
        omega⟩⟩
      obtain ⟨N, hNS, hNmin'⟩ := S.exists_min_image (fun K => Nat.card K) hSne
      rcases Finset.mem_filter.mp hNS with ⟨_, hNnorm, hNne⟩
      haveI : N.Normal := hNnorm
      have hNmin : ∀ K : Subgroup A, K.Normal → K ≤ N → K = ⊥ ∨ K = N := by
        intro K hKn hKN
        by_cases hKb : K = ⊥
        · exact Or.inl hKb
        · right
          have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKn, hKb⟩
          have hle := hNmin' K hKS
          by_contra hne
          have hlt := subgroup_card_lt_of_lt (lt_of_le_of_ne hKN hne)
          omega
      rcases minimal_normal_decomposition N hNne hNmin with
        ⟨hNcomm, _⟩ | ⟨T, hTn, hTsimp, hTnonab, _, _, _⟩
      · -- `N` is abelian (hence solvable) and `A ⧸ N` has strictly smaller order!
        haveI : Group.IsSolvable N := isSolvable_of_isMulCommutative hNcomm
        letI : Fintype (A ⧸ N) := Fintype.ofFinite _
        have hNgt1 : 1 < Nat.card N := by
          by_contra hle
          apply hNne
          rw [eq_bot_iff]
          intro x hx
          haveI : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp (by omega)
          have : (⟨x, hx⟩ : N) = 1 := Subsingleton.elim _ _
          exact congrArg Subtype.val this
        have hlt : Fintype.card (A ⧸ N) < n := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at hmul
          have hqpos : 0 < Fintype.card (A ⧸ N) := Fintype.card_pos
          nlinarith
        -- Transfer `hnoA` to `A ⧸ N` via third isomorphism theorem!
        have hnoQ : ∀ (R : Subgroup (A ⧸ N)) [R.Normal] (M : Subgroup ((A ⧸ N) ⧸ R)) [M.Normal]
            (T : Subgroup M) [T.Normal], IsSimpleGroup T → ¬ IsMulCommutative T → False := by
          intro R hRn M hMn T hTn hTs hTna
          haveI := hRn; haveI := hMn; haveI := hTn; haveI := hTs
          let R' : Subgroup A := R.comap (QuotientGroup.mk' N)
          haveI : R'.Normal := normal_comap (QuotientGroup.mk' N) R
          let φ : A ⧸ R' ≃* (A ⧸ N) ⧸ R := thirdIsoEquiv N R
          let M' : Subgroup (A ⧸ R') := M.comap φ.toMonoidHom
          haveI : M'.Normal := normal_comap φ.toMonoidHom M
          let φM : M' ≃* M :=
            { toFun := fun x => ⟨φ x.1, x.2⟩
              invFun := fun y => ⟨φ.symm y.1, by change φ (φ.symm y.1) ∈ M; simpa using y.2⟩
              left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
              map_mul' := fun x y => Subtype.ext (map_mul φ x.1 y.1) }
          let T' : Subgroup M' := T.comap φM.toMonoidHom
          haveI : T'.Normal := normal_comap φM.toMonoidHom T
          let φT : T' ≃* T :=
            { toFun := fun x => ⟨φM x.1, x.2⟩
              invFun := fun y => ⟨φM.symm y.1, by change φM (φM.symm y.1) ∈ T; simpa using y.2⟩
              left_inv := fun x => Subtype.ext (φM.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (φM.apply_symm_apply y.1)
              map_mul' := fun x y => Subtype.ext (map_mul φM x.1 y.1) }
          have hT's : IsSimpleGroup T' := isSimpleGroup_of_mulEquiv φT.symm
          have hT'na : ¬ IsMulCommutative T' := fun hc => hTna ⟨⟨fun a b => by
            have := hc.is_comm.comm (φT.symm a) (φT.symm b)
            simpa using congrArg φT this⟩⟩
          exact hnoA R' M' T' hT's hT'na
        haveI : Group.IsSolvable (A ⧸ N) := ih (Fintype.card (A ⧸ N)) hlt (A ⧸ N) rfl hnoQ
        exact solvable_of_ker_le_range (N.subtype) (QuotientGroup.mk' N)
          (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
      · -- `T ◁ N ◁ A` nonabelian simple — transport to `A ⧸ ⊥`!
        exfalso
        haveI := hTn; haveI := hTsimp
        let eBot : A ≃* A ⧸ (⊥ : Subgroup A) := quotientBotEquiv A
        let N' : Subgroup (A ⧸ (⊥ : Subgroup A)) := N.map eBot.toMonoidHom
        haveI : N'.Normal := normal_map_mulEquiv eBot N
        let eN : N ≃* N' := MulEquiv.subgroupMap eBot N
        let T' : Subgroup N' := T.map eN.toMonoidHom
        haveI : T'.Normal := normal_map_mulEquiv eN T
        let eFinal : T ≃* T' := MulEquiv.subgroupMap eN T
        have hT's : IsSimpleGroup T' := isSimpleGroup_of_mulEquiv eFinal
        have hT'na : ¬ IsMulCommutative T' := fun hc => hTnonab ⟨⟨fun a b => by
          have := hc.is_comm.comm (eFinal a) (eFinal b)
          exact eFinal.injective (by simpa [map_mul] using this)⟩⟩
        exact hnoA ⊥ N' T' hT's hT'na

/-- **All nonabelian composition factors of `G` (via normal subgroups `H ◁ G`) are isomorphic to `S`:**
For every normal subgroup `H ◁ G`, normal `R ◁ H`, normal `N ◁ (H ⧸ R)`, and nonabelian simple
normal subgroup `T ◁ N`, `T ≃* S`. By Jordan–Hölder, any such `T` is a genuine composition factor
of `G` (via the subnormal chain `R ◁ π⁻¹(T) ◁ π⁻¹(N) ◁ H ◁ G`). When `S` is nonabelian simple
(e.g., `A_n` or `PSL₂(q)`), this predicate holds for `S` itself, direct powers `S^k`, solvable
extensions thereof, and wreath products whose top group also has all nonabelian composition
factors isomorphic to `S` (e.g., a solvable top group), without constraining non-subnormal
subgroups. -/
def AllNonabelianCFsIso (G S : Type*) [Group G] [Group S] : Prop :=
  ∀ (H : Subgroup G) [H.Normal] (R : Subgroup H) [R.Normal] (N : Subgroup (H ⧸ R)) [N.Normal]
    (T : Subgroup N) [T.Normal], IsSimpleGroup T → ¬ IsMulCommutative T → Nonempty (T ≃* S)

/-- `AllNonabelianCFsIso G S` descends to every quotient `G ⧸ K`! -/
lemma allNonabelianCFsIso_quotient {G S : Type*} [Group G] [Group S]
    (hG : AllNonabelianCFsIso G S) (K : Subgroup G) [K.Normal] :
    AllNonabelianCFsIso (G ⧸ K) S := by
  intro H hHn R hRn N hMn T hTn hTs hTna
  haveI := hHn; haveI := hRn; haveI := hMn; haveI := hTn; haveI := hTs
  let H' : Subgroup G := H.comap (QuotientGroup.mk' K)
  haveI : H'.Normal := normal_comap (QuotientGroup.mk' K) H
  let πH : H' →* H :=
    { toFun := fun x => ⟨QuotientGroup.mk' K x.1, x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1) }
  have hπH_surj : Function.Surjective πH := by
    rintro ⟨y, hyH⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨⟨x, hyH⟩, rfl⟩
  let R' : Subgroup H' := R.comap πH
  haveI : R'.Normal := normal_comap πH R
  let ψ : H' →* H ⧸ R := (QuotientGroup.mk' R).comp πH
  have hψ_surj : Function.Surjective ψ := (QuotientGroup.mk'_surjective R).comp hπH_surj
  have hψ_ker : ψ.ker = R' := by
    ext x; simp [ψ, R', QuotientGroup.eq_one_iff]
  let eQ : H' ⧸ R' ≃* H ⧸ R :=
    (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  let N' : Subgroup (H' ⧸ R') := N.comap eQ.toMonoidHom
  haveI : N'.Normal := normal_comap eQ.toMonoidHom N
  let eN : N' ≃* N :=
    { toFun := fun x => ⟨eQ x.1, x.2⟩
      invFun := fun y => ⟨eQ.symm y.1, by change eQ (eQ.symm y.1) ∈ N; simpa using y.2⟩
      left_inv := fun x => Subtype.ext (eQ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eQ.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul eQ x.1 y.1) }
  let T' : Subgroup N' := T.comap eN.toMonoidHom
  haveI : T'.Normal := normal_comap eN.toMonoidHom T
  let eT : T' ≃* T :=
    { toFun := fun x => ⟨eN x.1, x.2⟩
      invFun := fun y => ⟨eN.symm y.1, by change eN (eN.symm y.1) ∈ T; simpa using y.2⟩
      left_inv := fun x => Subtype.ext (eN.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eN.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul eN x.1 y.1) }
  have hT's : IsSimpleGroup T' := isSimpleGroup_of_mulEquiv eT.symm
  have hT'na : ¬ IsMulCommutative T' := fun hc => hTna ⟨⟨fun a b => by
    have := hc.is_comm.comm (eT.symm a) (eT.symm b)
    simpa using congrArg eT this⟩⟩
  rcases hG H' R' N' T' hT's hT'na with ⟨eS⟩
  exact ⟨eT.symm.trans eS⟩

/-- If `AllNonabelianCFsIso G S`, `p ∣ |S|`, and `F = O^{p'}(G)`, then **`G ⧸ F` is SOLVABLE**! -/
lemma isSolvable_quotient_opPrime_of_allCFs {G S : Type*} [Group G] [Fintype G] [Group S] [Fintype S]
    {p : ℕ} (hp : p.Prime) (hpS : p ∣ Fintype.card S) (hG : AllNonabelianCFsIso G S) :
    Group.IsSolvable (G ⧸ opPrimeSubgroup G p) := by
  let F := opPrimeSubgroup G p
  letI : Fintype (G ⧸ F) := Fintype.ofFinite _
  have hQF := allNonabelianCFsIso_quotient hG F
  have hndvd : ¬ p ∣ Fintype.card (G ⧸ F) := by
    have hcop := opPrimeSubgroup_index_coprime (G := G) hp
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hcop
    exact hcop
  apply isSolvable_of_no_nonabelian_factor
  intro R hRn N hNn T hTn hTs hTna
  haveI := hRn; haveI := hNn; haveI := hTn; haveI := hTs
  -- Transport `(R, N, T)` from `G ⧸ F` to `(⊤ : Subgroup (G ⧸ F))` via `eTop : G ⧸ F ≃* ⊤`!
  let eTop : G ⧸ F ≃* (⊤ : Subgroup (G ⧸ F)) :=
    { toFun := fun x => ⟨x, Subgroup.mem_top x⟩
      invFun := fun y => y.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let R₁ : Subgroup (⊤ : Subgroup (G ⧸ F)) := R.map eTop.toMonoidHom
  haveI : R₁.Normal := normal_map_mulEquiv eTop R
  let ψTop : (G ⧸ F) →* (⊤ : Subgroup (G ⧸ F)) ⧸ R₁ := (QuotientGroup.mk' R₁).comp eTop.toMonoidHom
  have hψTop_surj : Function.Surjective ψTop := (QuotientGroup.mk'_surjective R₁).comp eTop.surjective
  have hψTop_ker : ψTop.ker = R := by
    ext x
    simp only [ψTop, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, R₁, Subgroup.mem_map]
    exact ⟨fun ⟨y, hy, hye⟩ => (eTop.injective hye) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  let eQ : (G ⧸ F) ⧸ R ≃* (⊤ : Subgroup (G ⧸ F)) ⧸ R₁ :=
    (QuotientGroup.quotientMulEquivOfEq hψTop_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψTop hψTop_surj)
  let N₁ : Subgroup ((⊤ : Subgroup (G ⧸ F)) ⧸ R₁) := N.map eQ.toMonoidHom
  haveI : N₁.Normal := normal_map_mulEquiv eQ N
  let eN : N ≃* N₁ := MulEquiv.subgroupMap eQ N
  let T₁ : Subgroup N₁ := T.map eN.toMonoidHom
  haveI : T₁.Normal := normal_map_mulEquiv eN T
  let eT : T ≃* T₁ := MulEquiv.subgroupMap eN T
  have hT₁s : IsSimpleGroup T₁ := isSimpleGroup_of_mulEquiv eT
  have hT₁na : ¬ IsMulCommutative T₁ := fun hc => hTna ⟨⟨fun a b => by
    have := hc.is_comm.comm (eT a) (eT b)
    exact eT.injective (by simpa [map_mul] using this)⟩⟩
  rcases hQF ⊤ R₁ N₁ T₁ hT₁s hT₁na with ⟨eS⟩
  letI : Fintype ((G ⧸ F) ⧸ R) := Fintype.ofFinite _
  letI : Fintype N := Fintype.ofFinite _
  letI : Fintype T := Fintype.ofFinite _
  have hcardT : Fintype.card T = Fintype.card S := Fintype.card_congr (eT.trans eS).toEquiv
  have hd1 : Fintype.card T ∣ Fintype.card N := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card T
  have hd2 : Fintype.card N ∣ Fintype.card ((G ⧸ F) ⧸ R) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card N
  have hd3 : Fintype.card ((G ⧸ F) ⧸ R) ∣ Fintype.card (G ⧸ F) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup R
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul
    exact ⟨Nat.card R, hmul⟩
  exact hndvd (dvd_trans hpS (hcardT ▸ dvd_trans hd1 (dvd_trans hd2 hd3)))

/-- **15-Line Normal-Intersection Lemma for `HasUniqueNonabelianCF G T`:**
If `G` has unique nonabelian composition factor `T` (nonabelian simple), then:
1. `|T| ∣ |G|`,
2. For EVERY normal subgroup `F ◁ G` and EVERY nonabelian simple `T' ◁ N ◁ (F ⧸ R')`, `T' ≃* T`!
3. If `p ∣ |T|` (`p` prime) and `F = opPrimeSubgroup G p`, then **`G ⧸ F` is SOLVABLE**! -/
lemma uniqueNonabelianCF_props {G T : Type*} [Group G] [Fintype G] [Group T] [Fintype T]
    [IsSimpleGroup T] (hTnonab : ¬ IsMulCommutative T) (hG : HasUniqueNonabelianCF G T) :
    (Fintype.card T ∣ Fintype.card G) ∧
    (∀ (F : Subgroup G) [F.Normal] (R' : Subgroup F) [R'.Normal]
      (N : Subgroup (F ⧸ R')) [N.Normal] (T' : Subgroup N) [T'.Normal],
      IsSimpleGroup T' → ¬ IsMulCommutative T' → Nonempty (T' ≃* T)) ∧
    (∀ {p : ℕ}, p.Prime → p ∣ Fintype.card T → Group.IsSolvable (G ⧸ opPrimeSubgroup G p)) := by
  classical
  rcases hG with ⟨R, M, hRn, hMn, hRM, hRsolv, ⟨eT⟩, hGMsolv⟩
  haveI : R.Normal := hRn
  haveI : M.Normal := hMn
  haveI : Group.IsSolvable R := hRsolv
  haveI : Group.IsSolvable (G ⧸ M) := hGMsolv
  -- 1. `|T| ∣ |G|`
  have hT_dvd_G : Fintype.card T ∣ Fintype.card G := by
    letI : Fintype (M ⧸ R.subgroupOf M) := Fintype.ofFinite _
    have h1 : Fintype.card T = Fintype.card (M ⧸ R.subgroupOf M) := Fintype.card_congr eT.symm.toEquiv
    have h2 : Fintype.card (M ⧸ R.subgroupOf M) ∣ Nat.card M := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (R.subgroupOf M)
      rw [Nat.card_eq_fintype_card (α := M ⧸ R.subgroupOf M)] at hmul
      exact ⟨Nat.card (R.subgroupOf M), hmul⟩
    have h3 : Nat.card M ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card M
    exact h1 ▸ dvd_trans h2 h3
  -- 2. Every nonabelian simple `T' ◁ N ◁ (F ⧸ R')` (with `F ◁ G`) satisfies `T' ≃* T`!
  have hCF_iso : ∀ (F : Subgroup G) [F.Normal] (R' : Subgroup F) [R'.Normal]
      (N : Subgroup (F ⧸ R')) [N.Normal] (T' : Subgroup N) [T'.Normal],
      IsSimpleGroup T' → ¬ IsMulCommutative T' → Nonempty (T' ≃* T) := by
    intro F hFn R' hR'n N hNn T' hT'n hT's hT'na
    haveI := hFn; haveI := hR'n; haveI := hNn; haveI := hT'n; haveI := hT's
    let π := QuotientGroup.mk' R'
    -- Push normal subgroups `R ∩ F ≤ M ∩ F` of `F` down to `Q := F ⧸ R'`
    let RF : Subgroup F := R.subgroupOf F
    let MF : Subgroup F := M.subgroupOf F
    haveI : RF.Normal := normal_subgroupOf R F
    haveI : MF.Normal := normal_subgroupOf M F
    have hRFMF : RF ≤ MF := fun x hx => hRM hx
    let Rbar : Subgroup (F ⧸ R') := RF.map π
    let Mbar : Subgroup (F ⧸ R') := MF.map π
    haveI : Rbar.Normal := map_normal_of_surj π (QuotientGroup.mk'_surjective R') RF inferInstance
    haveI : Mbar.Normal := map_normal_of_surj π (QuotientGroup.mk'_surjective R') MF inferInstance
    have hRMbar : Rbar ≤ Mbar := Subgroup.map_mono hRFMF
    -- `Rbar` is solvable (homomorphic image of `RF ≤ R`)
    haveI hRbar_solv : Group.IsSolvable Rbar := by
      haveI : Group.IsSolvable RF := by
        let iR : RF →* R :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        exact isSolvable_of_injective iR (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : R => x.1) h)))
      exact solvable_of_surjective (f := π.subgroupMap RF) (by
        rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    -- `(F ⧸ R') ⧸ Mbar` is solvable (quotient of `F / MF`, which embeds in `G / M`)!
    haveI hQMbar_solv : Group.IsSolvable ((F ⧸ R') ⧸ Mbar) := by
      haveI : Group.IsSolvable (F ⧸ MF) := by
        let fFM : F ⧸ MF →* G ⧸ M :=
          QuotientGroup.lift MF ((QuotientGroup.mk' M).comp F.subtype) (fun x hx =>
            (QuotientGroup.eq_one_iff x.1).mpr hx)
        have hf_inj : Function.Injective fFM := by
          rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
          intro y hy
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
          have hxM : x.1 ∈ M := (QuotientGroup.eq_one_iff x.1).mp hy
          exact (QuotientGroup.eq_one_iff x).mpr hxM
        exact isSolvable_of_injective fFM hf_inj
      let g : F ⧸ MF →* (F ⧸ R') ⧸ Mbar :=
        QuotientGroup.lift MF ((QuotientGroup.mk' Mbar).comp π) (fun x hx =>
          (QuotientGroup.eq_one_iff (π x)).mpr ⟨x, hx, rfl⟩)
      have hg_surj : Function.Surjective g := by
        intro z
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
        exact ⟨QuotientGroup.mk x, rfl⟩
      exact solvable_of_surjective hg_surj
    -- View `T'` inside `F ⧸ R'` as `T_Q := T'.map N.subtype` (`T_Q ≃* T'`).
    let TQ : Subgroup (F ⧸ R') := T'.map N.subtype
    let eTQ' : T' ≃* TQ :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨⟨y.1, by rcases y.2 with ⟨z, _, hz⟩; exact hz ▸ z.2⟩, by
          rcases y.2 with ⟨z, hz, hy⟩
          have : (⟨y.1, by rcases y.2 with ⟨w, _, hw⟩; exact hw ▸ w.2⟩ : N) = z := Subtype.ext hy.symm
          exact this ▸ hz⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun y => Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    haveI : IsSimpleGroup TQ := isSimpleGroup_of_mulEquiv eTQ'
    have hTQ_na : ¬ IsMulCommutative TQ := fun hc => hT'na ⟨⟨fun a b => by
      have := hc.is_comm.comm (eTQ' a) (eTQ' b)
      exact eTQ'.injective (by simpa [map_mul] using this)⟩⟩
    -- 2a. `TQ ⊓ Rbar = ⊥` (solvable normal subgroup of nonabelian simple `TQ`)
    have hTQ_inf_R : Rbar.subgroupOf TQ = ⊥ := by
      haveI : (Rbar.subgroupOf TQ).Normal := normal_subgroupOf Rbar TQ
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Rbar.subgroupOf TQ) with hbot | htop
      · exact hbot
      · exfalso
        have hle : TQ ≤ Rbar := fun x hx => by
          have : (⟨x, hx⟩ : TQ) ∈ Rbar.subgroupOf TQ := htop ▸ Subgroup.mem_top _
          exact this
        haveI : Group.IsSolvable TQ := by
          let i : TQ →* Rbar := ⟨⟨fun x => ⟨x.1, hle x.2⟩, rfl⟩, fun _ _ => rfl⟩
          exact isSolvable_of_injective i (fun a b h => Subtype.ext (congrArg (fun x : Rbar => x.1) h))
        haveI : IsMulCommutative TQ := isMulCommutative_of_isSimpleGroup_of_isSolvable
        exact hTQ_na inferInstance
    -- 2b. `TQ ≤ Mbar` (otherwise `TQ ⊓ Mbar = ⊥`, so `TQ` injects into solvable `(F⧸R')⧸Mbar`)
    have hTQ_le_M : TQ ≤ Mbar := by
      haveI : (Mbar.subgroupOf TQ).Normal := normal_subgroupOf Mbar TQ
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Mbar.subgroupOf TQ) with hbot | htop
      · exfalso
        let f : TQ →* (F ⧸ R') ⧸ Mbar := (QuotientGroup.mk' Mbar).comp TQ.subtype
        have hf_inj : Function.Injective f := by
          rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
          intro x hx
          have hxM : x.1 ∈ Mbar := (QuotientGroup.eq_one_iff x.1).mp hx
          have : x ∈ Mbar.subgroupOf TQ := hxM
          rw [hbot] at this; exact this
        haveI : Group.IsSolvable TQ := isSolvable_of_injective f hf_inj
        haveI : IsMulCommutative TQ := isMulCommutative_of_isSimpleGroup_of_isSolvable
        exact hTQ_na inferInstance
      · intro x hx
        have : (⟨x, hx⟩ : TQ) ∈ Mbar.subgroupOf TQ := htop ▸ Subgroup.mem_top _
        exact this
    let φMF : MF →* T := eT.toMonoidHom.comp ((QuotientGroup.mk' (R.subgroupOf M)).comp
      ⟨⟨fun x => ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩)
    haveI hφMF_range_normal : φMF.range.Normal := by
      constructor
      intro t ht g
      rcases ht with ⟨⟨⟨x, hxF⟩, hxM⟩, rfl⟩
      obtain ⟨q, rfl⟩ := eT.surjective g
      obtain ⟨⟨m, hmM⟩, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨⟨⟨m * x * m⁻¹, hFn.conj_mem x hxF m⟩, hMn.conj_mem x hxM m⟩, ?_⟩
      simp only [φMF, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk,
        QuotientGroup.mk'_apply, ← map_mul, ← map_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
      rfl
    let RF_MF : Subgroup MF := RF.subgroupOf MF
    haveI : RF_MF.Normal := normal_subgroupOf RF MF
    have hφMF_ker : φMF.ker = RF_MF := by
      ext ⟨⟨x, hxF⟩, hxM⟩
      simp only [φMF, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MonoidHom.coe_mk, OneHom.coe_mk, QuotientGroup.mk'_apply, Subgroup.mem_subgroupOf, RF_MF, RF]
      rw [eT.map_eq_one_iff, QuotientGroup.eq_one_iff]
      rfl
    have hφMF_surj : Function.Surjective φMF := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φMF.range with hbot | htop
      · exfalso
        have hMF_eq_RF : MF = RF := by
          apply le_antisymm _ hRFMF
          intro x hxM
          have h1 : φMF ⟨x, hxM⟩ ∈ (⊥ : Subgroup T) :=
            hbot ▸ (⟨⟨x, hxM⟩, rfl⟩ : φMF ⟨x, hxM⟩ ∈ φMF.range)
          have h2 : (⟨x, hxM⟩ : MF) ∈ φMF.ker := h1
          rw [hφMF_ker] at h2
          exact h2
        have hMbar_eq : Mbar = Rbar := by simp [Mbar, Rbar, hMF_eq_RF]
        have hTQ_le_R : TQ ≤ Rbar := hMbar_eq ▸ hTQ_le_M
        have hTQ_bot : TQ = ⊥ := by
          rw [eq_bot_iff]; intro x hx
          have : (⟨x, hx⟩ : TQ) ∈ Rbar.subgroupOf TQ := hTQ_le_R hx
          rw [hTQ_inf_R] at this
          exact congrArg Subtype.val this
        haveI : Subsingleton TQ := by
          refine ⟨fun a b => ?_⟩
          have ha := Subgroup.mem_bot.mp (show a.1 ∈ (⊥ : Subgroup (F ⧸ R')) from hTQ_bot ▸ a.2)
          have hb := Subgroup.mem_bot.mp (show b.1 ∈ (⊥ : Subgroup (F ⧸ R')) from hTQ_bot ▸ b.2)
          exact Subtype.ext (ha.trans hb.symm)
        exact hTQ_na ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
      · exact MonoidHom.range_eq_top.mp htop
    haveI : (Rbar.subgroupOf Mbar).Normal := normal_subgroupOf Rbar Mbar
    let qMR : MF →* Mbar ⧸ Rbar.subgroupOf Mbar :=
      (QuotientGroup.mk' (Rbar.subgroupOf Mbar)).comp (π.subgroupMap MF)
    have hqMR_surj : Function.Surjective qMR := by
      intro z
      obtain ⟨⟨y, x, hxM, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective z
      exact ⟨⟨x, hxM⟩, rfl⟩
    have hRF_le_ker : RF_MF ≤ qMR.ker := by
      intro x hxR
      show QuotientGroup.mk' (Rbar.subgroupOf Mbar) (π.subgroupMap MF x) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨x.1, hxR, rfl⟩
    let eMFT : MF ⧸ RF_MF ≃* T :=
      (QuotientGroup.quotientMulEquivOfEq hφMF_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φMF hφMF_surj)
    haveI : (qMR.ker.map (QuotientGroup.mk' RF_MF)).Normal :=
      map_normal_of_surj (QuotientGroup.mk' RF_MF) (QuotientGroup.mk'_surjective RF_MF) qMR.ker (MonoidHom.normal_ker qMR)
    let K_T : Subgroup T := (qMR.ker.map (QuotientGroup.mk' RF_MF)).map eMFT.toMonoidHom
    haveI : K_T.Normal := normal_map_mulEquiv eMFT _
    have hqMR_ker_eq : qMR.ker = RF_MF := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K_T with hbot | htop
      · apply le_antisymm _ hRF_le_ker
        intro x hxker
        have hx1 : eMFT (QuotientGroup.mk x) ∈ (⊥ : Subgroup T) :=
          hbot ▸ ⟨QuotientGroup.mk x, ⟨x, hxker, rfl⟩, rfl⟩
        have hq1 : QuotientGroup.mk x = (1 : MF ⧸ RF_MF) := eMFT.injective (by simpa using hx1)
        exact (QuotientGroup.eq_one_iff x).mp hq1
      · exfalso
        have hMbar_le_Rbar : Mbar ≤ Rbar := by
          rintro y ⟨x, hxM, rfl⟩
          have hmem : eMFT (QuotientGroup.mk ⟨x, hxM⟩) ∈ K_T := htop ▸ Subgroup.mem_top _
          rcases hmem with ⟨q, ⟨z, hzker, hzq⟩, hze⟩
          have hqeq : QuotientGroup.mk ⟨x, hxM⟩ = q := eMFT.injective hze.symm
          have hdiff : z⁻¹ * ⟨x, hxM⟩ ∈ RF_MF := (QuotientGroup.eq.mp (hzq.trans hqeq.symm))
          have hxker : ⟨x, hxM⟩ ∈ qMR.ker := by
            have := Subgroup.mul_mem qMR.ker hzker (hRF_le_ker hdiff)
            simpa using this
          exact (QuotientGroup.eq_one_iff (π.subgroupMap MF ⟨x, hxM⟩)).mp hxker
        have hTQ_le_R : TQ ≤ Rbar := le_trans hTQ_le_M hMbar_le_Rbar
        have hTQ_bot : TQ = ⊥ := by
          rw [eq_bot_iff]; intro x hx
          have : (⟨x, hx⟩ : TQ) ∈ Rbar.subgroupOf TQ := hTQ_le_R hx
          rw [hTQ_inf_R] at this
          exact congrArg Subtype.val this
        haveI : Subsingleton TQ := ⟨fun a b => Subtype.ext
          ((Subgroup.mem_bot.mp (show a.1 ∈ (⊥ : Subgroup (F ⧸ R')) from hTQ_bot ▸ a.2)).trans
            (Subgroup.mem_bot.mp (show b.1 ∈ (⊥ : Subgroup (F ⧸ R')) from hTQ_bot ▸ b.2)).symm)⟩
        exact hTQ_na ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
    let eMbarT : Mbar ⧸ Rbar.subgroupOf Mbar ≃* T :=
      (QuotientGroup.quotientKerEquivOfSurjective qMR hqMR_surj).symm.trans
        ((QuotientGroup.quotientMulEquivOfEq hqMR_ker_eq).trans eMFT)
    let fTQ : TQ →* T := eMbarT.toMonoidHom.comp ((QuotientGroup.mk' (Rbar.subgroupOf Mbar)).comp
      ⟨⟨fun x => ⟨x.1, hTQ_le_M x.2⟩, rfl⟩, fun _ _ => rfl⟩)
    have hfTQ_inj : Function.Injective fTQ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      have h1 : (⟨x.1, hTQ_le_M x.2⟩ : Mbar) ∈ Rbar.subgroupOf Mbar :=
        (QuotientGroup.eq_one_iff _).mp (eMbarT.injective (by simpa [fTQ] using hx))
      have h2 : x ∈ Rbar.subgroupOf TQ := h1
      rw [hTQ_inf_R] at h2; exact h2
    let fNM : (N ⊓ Mbar : Subgroup (F ⧸ R')) →* T :=
      eMbarT.toMonoidHom.comp ((QuotientGroup.mk' (Rbar.subgroupOf Mbar)).comp
        ⟨⟨fun x => ⟨x.1, x.2.2⟩, rfl⟩, fun _ _ => rfl⟩)
    haveI hfNM_normal : fNM.range.Normal := by
      constructor
      intro t ht g
      rcases ht with ⟨⟨x, hxN, hxM⟩, rfl⟩
      obtain ⟨q, rfl⟩ := eMbarT.surjective g
      obtain ⟨⟨m, hmM⟩, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨⟨m * x * m⁻¹, hNn.conj_mem x hxN m, Mbar.mul_mem (Mbar.mul_mem hmM hxM) (Mbar.inv_mem hmM)⟩, ?_⟩
      simp only [fNM, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk,
        QuotientGroup.mk'_apply, ← map_mul, ← map_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
      rfl
    have hfTQ_le_fNM : fTQ.range ≤ fNM.range := by
      rintro t ⟨⟨x, hxTQ⟩, rfl⟩
      have hxN : x ∈ N := by rcases hxTQ with ⟨z, _, hz⟩; exact hz ▸ z.2
      exact ⟨⟨x, hxN, hTQ_le_M hxTQ⟩, rfl⟩
    have hfTQ_ne_bot : fTQ.range ≠ ⊥ := by
      intro hbot
      haveI : Subsingleton TQ := ⟨fun a b => hfTQ_inj (by
        have ha := Subgroup.mem_bot.mp (show fTQ a ∈ (⊥ : Subgroup T) from hbot ▸ (⟨a, rfl⟩ : fTQ a ∈ fTQ.range))
        have hb := Subgroup.mem_bot.mp (show fTQ b ∈ (⊥ : Subgroup T) from hbot ▸ (⟨b, rfl⟩ : fTQ b ∈ fTQ.range))
        exact ha.trans hb.symm)⟩
      exact hTQ_na ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
    have hfNM_top : fNM.range = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal fNM.range).resolve_left
        (fun hbot => hfTQ_ne_bot (eq_bot_iff.mpr (hbot ▸ hfTQ_le_fNM)))
    haveI hfTQ_normal : fTQ.range.Normal := by
      constructor
      intro t ht g
      rcases ht with ⟨⟨x, hxTQ⟩, rfl⟩
      have hgmem : g ∈ fNM.range := hfNM_top ▸ Subgroup.mem_top g
      rcases hgmem with ⟨⟨n, hnN, hnM⟩, rfl⟩
      have hconj_TQ : n * x * n⁻¹ ∈ TQ := by
        rcases hxTQ with ⟨z, hzT', hz⟩
        have hz' : (⟨n, hnN⟩ : N) * z * (⟨n, hnN⟩ : N)⁻¹ ∈ T' := hT'n.conj_mem z hzT' ⟨n, hnN⟩
        exact ⟨_, hz', by simp [← hz]⟩
      refine ⟨⟨n * x * n⁻¹, hconj_TQ⟩, ?_⟩
      simp only [fTQ, fNM, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk,
        OneHom.coe_mk, QuotientGroup.mk'_apply, ← map_mul, ← map_inv, ← QuotientGroup.mk_mul,
        ← QuotientGroup.mk_inv]
      rfl
    have hfTQ_surj : Function.Surjective fTQ :=
      MonoidHom.range_eq_top.mp ((IsSimpleGroup.eq_bot_or_eq_top_of_normal fTQ.range).resolve_left hfTQ_ne_bot)
    exact ⟨eTQ'.trans (MulEquiv.ofBijective fTQ ⟨hfTQ_inj, hfTQ_surj⟩)⟩
  -- 3. For prime `p ∣ |T|`, `G ⧸ opPrimeSubgroup G p` is solvable!
  have hQ_solv : ∀ {p : ℕ}, p.Prime → p ∣ Fintype.card T → Group.IsSolvable (G ⧸ opPrimeSubgroup G p) := by
    intro p hp hpT
    let F := opPrimeSubgroup G p
    letI : Fintype (G ⧸ F) := Fintype.ofFinite _
    have hndvd : ¬ p ∣ Fintype.card (G ⧸ F) := by
      have hcop := opPrimeSubgroup_index_coprime (G := G) hp
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hcop
      exact hcop
    let π := QuotientGroup.mk' F
    let Rbar : Subgroup (G ⧸ F) := R.map π
    let Mbar : Subgroup (G ⧸ F) := M.map π
    haveI : Rbar.Normal := map_normal_of_surj π (QuotientGroup.mk'_surjective F) R hRn
    haveI : Mbar.Normal := map_normal_of_surj π (QuotientGroup.mk'_surjective F) M hMn
    haveI hRbar_solv : Group.IsSolvable Rbar :=
      solvable_of_surjective (f := π.subgroupMap R) (by rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    haveI hQMbar_solv : Group.IsSolvable ((G ⧸ F) ⧸ Mbar) := by
      let g : G ⧸ M →* (G ⧸ F) ⧸ Mbar :=
        QuotientGroup.lift M ((QuotientGroup.mk' Mbar).comp π) (fun x hx =>
          (QuotientGroup.eq_one_iff (π x)).mpr ⟨x, hx, rfl⟩)
      have hg_surj : Function.Surjective g := by
        intro z; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
        exact ⟨QuotientGroup.mk x, rfl⟩
      exact solvable_of_surjective hg_surj
    have hMbar_eq : Mbar = Rbar := by
      haveI : (Rbar.subgroupOf Mbar).Normal := normal_subgroupOf Rbar Mbar
      let q : M →* Mbar ⧸ Rbar.subgroupOf Mbar :=
        (QuotientGroup.mk' (Rbar.subgroupOf Mbar)).comp (π.subgroupMap M)
      have hq_surj : Function.Surjective q := by
        intro z; obtain ⟨⟨y, x, hxM, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective z
        exact ⟨⟨x, hxM⟩, rfl⟩
      have hR_le : R.subgroupOf M ≤ q.ker := fun x hxR =>
        (QuotientGroup.eq_one_iff _).mpr ⟨x.1, hxR, rfl⟩
      haveI : (q.ker.map (QuotientGroup.mk' (R.subgroupOf M))).Normal :=
        map_normal_of_surj (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _) q.ker (MonoidHom.normal_ker q)
      let K_T : Subgroup T := (q.ker.map (QuotientGroup.mk' (R.subgroupOf M))).map eT.toMonoidHom
      haveI : K_T.Normal := normal_map_mulEquiv eT _
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K_T with hbot | htop
      · exfalso
        have hker : q.ker = R.subgroupOf M := by
          apply le_antisymm _ hR_le
          intro x hxker
          have hx1 : eT (QuotientGroup.mk x) ∈ (⊥ : Subgroup T) :=
            hbot ▸ ⟨QuotientGroup.mk x, ⟨x, hxker, rfl⟩, rfl⟩
          exact (QuotientGroup.eq_one_iff x).mp (eT.injective (by simpa using hx1))
        let eQ : T ≃* Mbar ⧸ Rbar.subgroupOf Mbar :=
          eT.symm.trans ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective q hq_surj))
        letI : Fintype (Mbar ⧸ Rbar.subgroupOf Mbar) := Fintype.ofFinite _
        have hcard : Fintype.card T = Fintype.card (Mbar ⧸ Rbar.subgroupOf Mbar) :=
          Fintype.card_congr eQ.toEquiv
        have hd1 : Fintype.card (Mbar ⧸ Rbar.subgroupOf Mbar) ∣ Nat.card Mbar := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Rbar.subgroupOf Mbar)
          rw [Nat.card_eq_fintype_card (α := Mbar ⧸ Rbar.subgroupOf Mbar)] at hmul
          exact ⟨Nat.card (Rbar.subgroupOf Mbar), hmul⟩
        have hd2 : Nat.card Mbar ∣ Fintype.card (G ⧸ F) := by
          rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card Mbar
        exact hndvd (dvd_trans hpT (hcard ▸ dvd_trans hd1 hd2))
      · apply le_antisymm _ (Subgroup.map_mono hRM)
        rintro y ⟨x, hxM, rfl⟩
        have hmem : eT (QuotientGroup.mk ⟨x, hxM⟩) ∈ K_T := htop ▸ Subgroup.mem_top _
        rcases hmem with ⟨u, ⟨z, hzker, hzu⟩, hze⟩
        have hueq : QuotientGroup.mk ⟨x, hxM⟩ = u := eT.injective hze.symm
        have hdiff : z⁻¹ * ⟨x, hxM⟩ ∈ R.subgroupOf M := QuotientGroup.eq.mp (hzu.trans hueq.symm)
        have hxker : ⟨x, hxM⟩ ∈ q.ker := by
          have := Subgroup.mul_mem q.ker hzker (hR_le hdiff)
          simpa using this
        exact (QuotientGroup.eq_one_iff (π.subgroupMap M ⟨x, hxM⟩)).mp hxker
    haveI : Group.IsSolvable Mbar := hMbar_eq ▸ hRbar_solv
    exact solvable_of_ker_le_range Mbar.subtype (QuotientGroup.mk' Mbar)
      (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  exact ⟨hT_dvd_G, hCF_iso, hQ_solv⟩

end CompositionFactorHelpers

/-! ### Section 2: Self-Contained Proof of Menon's 2026 Solvable Theorem -/

section SolvableTheorem

/-- **Menon's 2026 Solvable Theorem (Self-Contained Proof via Engines 1 & 2):**
Every finite solvable group satisfies the Herzog–Schönheim Conjecture! -/
theorem solvable_isHS (G : Type*) [Group G] [Fintype G] [Group.IsSolvable G] : IsHS G := by
  classical
  suffices h : ∀ n : ℕ, ∀ (A : Type _) [Group A] [Fintype A] [Group.IsSolvable A],
      Fintype.card A = n → IsHS A from h (Fintype.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ _ hcard
    by_cases hle3 : ∀ q : ℕ, q.Prime → q ∣ Fintype.card A → q ≤ 3
    · exact isHS_of_primes_le_three hle3
    · obtain ⟨p, hp, hp5, hpdvd, hpmax⟩ := exists_largest_prime_of_not_le_three hle3
      intro ι _ h2 P hdist
      let F := opPrimeSubgroup A p
      letI : Fintype F := Fintype.ofFinite _
      letI : Fintype (A ⧸ F) := Fintype.ofFinite _
      have hFnt : F ≠ ⊥ := opPrimeSubgroup_nontrivial hp hpdvd
      haveI : Group.IsSolvable F := inferInstance
      haveI : Group.IsSolvable (A ⧸ F) := inferInstance
      -- Local divisibility for solvable `F`: EVERY `p'`-index proper subgroup `Y < F` has `q^ord_p(q) ∣ Y.index`!
      have hloc_solv : ∀ Y : Subgroup F, Y < ⊤ → ¬ p ∣ Y.index →
          ∃ q : ℕ, q.Prime ∧ q < p ∧ q ^ (orderOf (q : ZMod p)) ∣ Y.index := by
        intro Y hYlt hndvd
        have hFno : ∀ K : Subgroup F, K.Normal → ¬ p ∣ K.index → K = ⊤ :=
          fun K hKn hKnd => by haveI := hKn; exact opPrimeSubgroup_no_pPrime_normal hp K hKnd
        rcases nonSolvable_local_index_div hp hFno hYlt hndvd with
          ⟨q, hqp, hqne, hqdvdF, hpow⟩ | ⟨R, hRn, N, hNn, T, hTn, hTs, hTna, _⟩
        · have hqdvdA : q ∣ Fintype.card A := by
            have hd : Fintype.card F ∣ Fintype.card A := by
              rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
              exact Subgroup.card_subgroup_dvd_card F
            exact dvd_trans hqdvdF hd
          have hqle := hpmax q hqp hqdvdA
          exact ⟨q, hqp, lt_of_le_of_ne hqle hqne, hpow⟩
        · -- Impossible: `F` is solvable, so no subquotient `T` can be nonabelian simple!
          exfalso
          haveI := hRn; haveI := hNn; haveI := hTn; haveI := hTs
          haveI : Group.IsSolvable (F ⧸ R) := inferInstance
          haveI : Group.IsSolvable N := inferInstance
          haveI : Group.IsSolvable T := inferInstance
          haveI : IsMulCommutative T := isMulCommutative_of_isSimpleGroup_of_isSolvable
          exact hTna inferInstance
      -- Prove every part of `P` is universal mod `F` (`∀ i, F ≤ P.sub i`)!
      have huniv : ∀ i : ι, F ≤ P.sub i := by
        by_cases hp7 : p = 7
        · subst hp7
          apply nonSolvable_seven_universal P hdist hpmax (sunDefect_solvable (G := A ⧸ F))
          intro Y hYlt hndvd
          rcases hloc_solv Y hYlt hndvd with ⟨q, hqp, hq7, hpow⟩
          have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := by
            interval_cases q <;> first | (simp; done) | (exfalso; revert hqp; decide)
          rcases hq235 with rfl | rfl | rfl
          · left; rw [orderOf_two_zmod7] at hpow; exact hpow
          · right; left; rw [orderOf_three_zmod7] at hpow; exact hpow
          · right; right; rw [orderOf_five_zmod7] at hpow; exact hpow
        · by_contra hnot
          push Not at hnot
          have hcrit := nonSolvable_menon_criterion P hdist hp hp5 hpmax hnot ∅
            (by simp) (by simp) (fun Y hYlt hnd => Or.inl (hloc_solv Y hYlt hnd))
          rw [sunDefect_solvable (G := A ⧸ F)] at hcrit
          simp only [Rat.cast_one, one_mul, Finset.sum_empty, add_zero] at hcrit
          linarith [menon_numeric_lt_one hp hp5 hp7]
      -- Descend `P` to solvable `A ⧸ F` with strictly smaller order!
      obtain ⟨P', hP'idx⟩ := partition_descend_of_universal F P huniv
      have hP'dist : P'.DistinctIndices := fun i j hij => hdist (by dsimp only at hij ⊢; rwa [hP'idx, hP'idx] at hij)
      have hFgt1 : 1 < Nat.card F := by
        by_contra hle; apply hFnt; rw [eq_bot_iff]; intro x hx
        haveI : Subsingleton F := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : F) 1)
      have hlt : Fintype.card (A ⧸ F) < n := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup F
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at hmul
        have hqpos : 0 < Fintype.card (A ⧸ F) := Fintype.card_pos
        nlinarith
      exact ih (Fintype.card (A ⧸ F)) hlt (A ⧸ F) rfl ι h2 P' hP'dist

end SolvableTheorem

/-! ### Section 3: Breakthrough Theorem A — Unrestricted Solvable-Radical Elimination -/

section BreakthroughTheoremA

/-- **Breakthrough Theorem A (ALL primes `r ≥ 7`, ZERO GAP, ZERO CFSG!):**
Let `r ≥ 7` be ANY prime, and let `T` be ANY finite nonabelian simple group satisfying:
1. `HasDicksonOrders T r` (proper subgroup orders divide `r(r-1)/2, r-1, r+1, 12, 24, 60` and
   `|T| = r(r^2-1)/2`),
2. `∀ p prime, r < p → ¬ p ∣ |MulAut T|` (true for `PSL₂(r)` since `|Aut(PSL₂(r))| = r(r^2-1)`),
3. `r'`-index maximal subgroup divisibility of `T`:
   - for `r = 7`: every `7'`-index maximal subgroup of `T` has index divisible by `8`,
   - for `r ≥ 11`: every `r'`-index maximal subgroup of `T` has index divisible by `r + 1`.
Then EVERY finite group `G` with unique nonabelian composition factor `T` (arbitrary solvable
radical `R(G)` and arbitrary solvable quotient!) satisfies the Herzog–Schönheim Conjecture! -/
theorem theoremA_PSL2_r_all_primes {T : Type*} [Group T] [Fintype T] [IsSimpleGroup T]
    (hTnonab : ¬ IsMulCommutative T) {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hD : HasDicksonOrders T r)
    (hAut : ∀ p : ℕ, p.Prime → r < p → ¬ p ∣ Nat.card (MulAut T))
    (hLoc7 : r = 7 → ∀ M : Subgroup T, IsCoatom M → ¬ 7 ∣ M.index → 8 ∣ M.index)
    (hLoc11 : 11 ≤ r → ∀ M : Subgroup T, IsCoatom M → ¬ r ∣ M.index → (r + 1) ∣ M.index) :
    ∀ (G : Type*) [Group G] [Fintype G], HasUniqueNonabelianCF G T → IsHS G := by
  classical
  -- First note `r ∣ Fintype.card T` directly from `hD.1 : |T| = r * (r^2 - 1) / 2`!
  have hr_dvd_T : r ∣ Fintype.card T := by
    rw [hD.1]
    have h2 : 2 ∣ r ^ 2 - 1 := by
      rcases hr.odd_of_ne_two (by omega) with ⟨k, rfl⟩
      exact ⟨2 * k ^ 2 + 2 * k, by ring_nf; omega⟩
    rw [Nat.mul_div_assoc r h2]
    exact dvd_mul_right r _
  suffices h : ∀ n : ℕ, ∀ (G : Type _) [Group G] [Fintype G],
      Fintype.card G = n → HasUniqueNonabelianCF G T → IsHS G by
    intro G _ _ hG; exact h (Fintype.card G) G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hG
    rcases uniqueNonabelianCF_props hTnonab hG with ⟨hTdvdG, hCFiso, hQsolv⟩
    have hr_dvd_G : r ∣ Fintype.card G := dvd_trans hr_dvd_T hTdvdG
    have hnot3 : ¬ ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ 3 := by
      intro hall; have := hall r hr hr_dvd_G; omega
    obtain ⟨p, hp, hp5, hpdvd, hpmax⟩ := exists_largest_prime_of_not_le_three hnot3
    have hr_le_p : r ≤ p := hpmax r hr hr_dvd_G
    intro ι _ h2 P hdist
    let F := opPrimeSubgroup G p
    letI : Fintype F := Fintype.ofFinite _
    letI : Fintype (G ⧸ F) := Fintype.ofFinite _
    have hFnt : F ≠ ⊥ := opPrimeSubgroup_nontrivial hp hpdvd
    have hFno : ∀ K : Subgroup F, K.Normal → ¬ p ∣ K.index → K = ⊤ :=
      fun K hKn hKnd => by haveI := hKn; exact opPrimeSubgroup_no_pPrime_normal hp K hKnd
    by_cases hpr : p = r
    · -- **Case 1: `p = r`!** Then `G ⧸ F` is SOLVABLE (`sunDefect (G ⧸ F) = 1`)!
      subst p
      haveI : Group.IsSolvable (G ⧸ F) := hQsolv hr hr_dvd_T
      have hdelta1 : sunDefect (G ⧸ F) = 1 := sunDefect_solvable
      -- Prove every part of `P` is universal mod `F`!
      have huniv : ∀ i : ι, F ≤ P.sub i := by
        by_cases hr7eq : r = 7
        · subst hr7eq
          apply nonSolvable_seven_universal P hdist hpmax hdelta1
          intro Y hYlt hndvd
          rcases nonSolvable_local_index_div hp hFno hYlt hndvd with
            ⟨q, hqp, hqne, hqdvdF, hpow⟩ | ⟨R', hR'n, N', hN'n, T', hT'n, hT's, hT'na, M₀, hM₀max, hM₀nd, hM₀dvd⟩
          · have hqdvdG : q ∣ Fintype.card G :=
              dvd_trans hqdvdF (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
                                   exact Subgroup.card_subgroup_dvd_card F)
            have hqlt : q < 7 := lt_of_le_of_ne (hpmax q hqp hqdvdG) hqne
            have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := by
              interval_cases q <;> first | (simp; done) | (exfalso; revert hqp; decide)
            rcases hq235 with rfl | rfl | rfl
            · left; rw [orderOf_two_zmod7] at hpow; exact hpow
            · right; left; rw [orderOf_three_zmod7] at hpow; exact hpow
            · right; right; rw [orderOf_five_zmod7] at hpow; exact hpow
          · haveI := hR'n; haveI := hN'n; haveI := hT'n
            rcases hCFiso F R' N' T' hT's hT'na with ⟨e⟩
            let M₁ : Subgroup T := M₀.map e.toMonoidHom
            have hM₁idx : M₁.index = M₀.index := index_map_mulEquiv e M₀
            have hM₁max : IsCoatom M₁ := by
              refine ⟨fun htop => hM₀max.1 (eq_top_iff.mpr fun x _ => by
                have : e x ∈ M₁ := htop ▸ Subgroup.mem_top _
                rcases this with ⟨y, hy, hyx⟩; exact (e.injective hyx) ▸ hy), ?_⟩
              intro K hM₁K
              have hlt : M₀ < K.comap e.toMonoidHom := by
                refine lt_of_le_of_ne (fun x hx => hM₁K.le ⟨x, hx, rfl⟩) (fun heq => hM₁K.ne' ?_)
                apply le_antisymm _ hM₁K.le
                intro y hyK
                have : e.symm y ∈ M₀ := by rw [heq]; change e (e.symm y) ∈ K; simpa using hyK
                exact ⟨e.symm y, this, e.apply_symm_apply y⟩
              have htop := hM₀max.2 (K.comap e.toMonoidHom) hlt
              rw [eq_top_iff]; intro y _
              have : e.symm y ∈ K.comap e.toMonoidHom := htop ▸ Subgroup.mem_top _
              change e (e.symm y) ∈ K at this; simpa using this
            left
            exact dvd_trans (hLoc7 rfl M₁ hM₁max (hM₁idx.symm ▸ hM₀nd)) (hM₁idx ▸ hM₀dvd)
        · -- `r ≥ 11`! Apply `nonSolvable_menon_criterion` with `D_nonab = {r + 1}` + `theoremA_case1_all_primes`!
          have hr11 : 11 ≤ r := by
            rcases (show r = 8 ∨ r = 9 ∨ r = 10 ∨ 11 ≤ r by omega) with h | h | h | h
            · rw [h] at hr; exact absurd hr (by decide)
            · rw [h] at hr; exact absurd hr (by decide)
            · rw [h] at hr; exact absurd hr (by decide)
            · exact h
          by_contra hnot
          push Not at hnot
          -- Note `r + 1` is `(Finset.range (r + 1)).filter Nat.Prime`-smooth because every prime factor of
          -- `r + 1` (even ≥ 12) is `≤ (r + 1) / 2 < r`!
          have hrp1_smooth : (r + 1).primeFactors ⊆ (Finset.range (r + 1)).filter Nat.Prime := by
            intro q hq
            rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqdvd, _⟩
            have h2dvd : 2 ∣ r + 1 := by
              rcases hr.odd_of_ne_two (by omega) with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
            have hqne : q ≠ r + 1 := by
              intro heq; subst heq
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h2dvd
              omega
            have hqle : q ≤ r + 1 := Nat.le_of_dvd (by omega) hqdvd
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp⟩
          have hcrit := nonSolvable_menon_criterion P hdist hr hp5 hpmax hnot {r + 1}
            (by simp) (by simpa using hrp1_smooth) (by
              intro Y hYlt hndvd
              rcases nonSolvable_local_index_div hr hFno hYlt hndvd with
                ⟨q, hqp, hqne, hqdvdF, hpow⟩ | ⟨R', hR'n, N', hN'n, T', hT'n, hT's, hT'na, M₀, hM₀max, hM₀nd, hM₀dvd⟩
              · left
                have hqdvdG : q ∣ Fintype.card G :=
                  dvd_trans hqdvdF (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
                                       exact Subgroup.card_subgroup_dvd_card F)
                exact ⟨q, hqp, lt_of_le_of_ne (hpmax q hqp hqdvdG) hqne, hpow⟩
              · right
                haveI := hR'n; haveI := hN'n; haveI := hT'n
                rcases hCFiso F R' N' T' hT's hT'na with ⟨e⟩
                let M₁ : Subgroup T := M₀.map e.toMonoidHom
                have hM₁idx : M₁.index = M₀.index := index_map_mulEquiv e M₀
                have hM₁max : IsCoatom M₁ := by
                  refine ⟨fun htop => hM₀max.1 (eq_top_iff.mpr fun x _ => by
                    have : e x ∈ M₁ := htop ▸ Subgroup.mem_top _
                    rcases this with ⟨y, hy, hyx⟩; exact (e.injective hyx) ▸ hy), ?_⟩
                  intro K hM₁K
                  have hlt : M₀ < K.comap e.toMonoidHom := by
                    refine lt_of_le_of_ne (fun x hx => hM₁K.le ⟨x, hx, rfl⟩) (fun heq => hM₁K.ne' ?_)
                    apply le_antisymm _ hM₁K.le
                    intro y hyK
                    have : e.symm y ∈ M₀ := by rw [heq]; change e (e.symm y) ∈ K; simpa using hyK
                    exact ⟨e.symm y, this, e.apply_symm_apply y⟩
                  have htop := hM₀max.2 (K.comap e.toMonoidHom) hlt
                  rw [eq_top_iff]; intro y _
                  have : e.symm y ∈ K.comap e.toMonoidHom := htop ▸ Subgroup.mem_top _
                  change e (e.symm y) ∈ K at this; simpa using this
                exact ⟨r + 1, Finset.mem_singleton_self _,
                  dvd_trans (hLoc11 hr11 M₁ hM₁max (hM₁idx.symm ▸ hM₀nd)) (hM₁idx ▸ hM₀dvd)⟩)
          rw [hdelta1] at hcrit
          simp only [Rat.cast_one, one_mul, Finset.sum_singleton, Nat.cast_add, Nat.cast_one, ← one_div] at hcrit
          linarith [theoremA_case1_all_primes hr hr11]
      -- Descend `P` to solvable `G ⧸ F` → contradicts `solvable_isHS`!
      obtain ⟨P', hP'idx⟩ := partition_descend_of_universal F P huniv
      have hP'dist : P'.DistinctIndices := fun i j hij => hdist (by dsimp only at hij ⊢; rwa [hP'idx, hP'idx] at hij)
      exact solvable_isHS (G ⧸ F) ι h2 P' hP'dist
    · -- **Case 2: `p > r`!** Apply our 5-line Automorphism Lemma + `theoremA_case2_all_primes`!
      have hrp : r < p := lt_of_le_of_ne hr_le_p (Ne.symm hpr)
      have hpaut : ¬ p ∣ Nat.card (MulAut T) := hAut p hp hrp
      rcases automorphism_solvable_O_p_prime hTnonab hG hp hpaut with ⟨hFsolv, hdelta_le, hQF_uniq⟩
      haveI : Group.IsSolvable F := hFsolv
      -- Prove every part of `P` is universal mod `F`!
      have huniv : ∀ i : ι, F ≤ P.sub i := by
        by_contra hnot
        push Not at hnot
        have hcrit := nonSolvable_menon_criterion P hdist hp hp5 hpmax hnot ∅
          (by simp) (by simp) (by
            intro Y hYlt hndvd
            left
            rcases nonSolvable_local_index_div hp hFno hYlt hndvd with
              ⟨q, hqp, hqne, hqdvdF, hpow⟩ | ⟨R', hR'n, N', hN'n, T', hT'n, hT's, hT'na, _⟩
            · have hqdvdG : q ∣ Fintype.card G :=
                dvd_trans hqdvdF (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
                                     exact Subgroup.card_subgroup_dvd_card F)
              exact ⟨q, hqp, lt_of_le_of_ne (hpmax q hqp hqdvdG) hqne, hpow⟩
            · exfalso
              haveI := hR'n; haveI := hN'n; haveI := hT'n; haveI := hT's
              haveI : Group.IsSolvable (F ⧸ R') := inferInstance
              haveI : Group.IsSolvable N' := inferInstance
              haveI : Group.IsSolvable T' := inferInstance
              haveI : IsMulCommutative T' := isMulCommutative_of_isSimpleGroup_of_isSolvable
              exact hT'na inferInstance)
        simp only [Finset.sum_empty, add_zero] at hcrit
        have hPiS_nn : 0 ≤ Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) := by
          have hPi : 0 ≤ Pi_p p := by
            unfold Pi_p eulerProd
            exact Finset.prod_nonneg (fun q hq => by
              have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
              have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
              positivity)
          have hS : 0 ≤ S_p p := Finset.sum_nonneg (fun _ _ => by positivity)
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
            linarith
          positivity
        have hdeltaR : (sunDefect (G ⧸ F) : ℝ) ≤ (sunDefect T : ℝ) := (Rat.cast_le (K := ℝ)).mpr hdelta_le
        have hbound : (sunDefect (G ⧸ F) : ℝ) * Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) ≤
            (sunDefect T : ℝ) * Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) := by
          have h1 := mul_le_mul_of_nonneg_right hdeltaR hPiS_nn
          rwa [← mul_assoc, ← mul_assoc] at h1
        linarith [theoremA_case2_all_primes hr hr7 hp hrp hD]
      -- Descend `P` to `G ⧸ F` (which STILL satisfies `HasUniqueNonabelianCF (G ⧸ F) T`!) → contradicts IH!
      obtain ⟨P', hP'idx⟩ := partition_descend_of_universal F P huniv
      have hP'dist : P'.DistinctIndices := fun i j hij => hdist (by dsimp only at hij ⊢; rwa [hP'idx, hP'idx] at hij)
      have hFgt1 : 1 < Nat.card F := by
        by_contra hle; apply hFnt; rw [eq_bot_iff]; intro x hx
        haveI : Subsingleton F := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : F) 1)
      have hlt : Fintype.card (G ⧸ F) < n := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup F
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at hmul
        have hqpos : 0 < Fintype.card (G ⧸ F) := Fintype.card_pos
        nlinarith
      exact ih (Fintype.card (G ⧸ F)) hlt (G ⧸ F) rfl hQF_uniq ι h2 P' hP'dist

/-- **100% Unconditional Breakthrough Theorem A at `r = 7` (`PSL₂(7)`):**
Every finite group `G` whose unique nonabelian composition factor is `PSL2_7` — with ARBITRARY
solvable radical and ARBITRARY solvable quotient — satisfies the Herzog–Schönheim Conjecture!
(Zero external group-theoretic assumptions: simplicity, subgroup orders, indices, and `|Aut|` of
`PSL2_7` are all proved from first principles in `MonoidAndQuasisimple.lean`!) -/
theorem theoremA_PSL2_7_unconditional (G : Type*) [Group G] [Fintype G]
    (hG : HasUniqueNonabelianCF G PSL2_7) : IsHS G := by
  haveI : IsSimpleGroup PSL2_7 := isSimpleGroup_PSL2_7
  have hD7 : HasDicksonOrders PSL2_7 7 := by
    refine ⟨by rw [card_PSL2_7]; norm_num, ?_⟩
    intro H hH
    have hmem := PSL2_7_proper_orders H hH
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hLoc7 : ∀ M : Subgroup PSL2_7, IsCoatom M → ¬ 7 ∣ M.index → 8 ∣ M.index := by
    intro M hMmax hnd7
    rcases (PSL2_7_proper_index_div M hMmax.1).2 with h7 | h8
    · exact absurd h7 hnd7
    · exact h8
  exact theoremA_PSL2_r_all_primes (T := PSL2_7) PSL2_7_nonabelian (by norm_num) (le_refl 7)
    hD7 (fun p hp hp7 => prime_gt_seven_not_dvd_aut_PSL2_7 hp hp7)
    (fun _ => hLoc7) (fun h => by omega) G hG

/-- **Unconditional `A₅` Elimination for `P^+(|G|) ≥ 11` (Exact `δ(A₅) = 8/7`!):**
For ANY finite group `G` with unique nonabelian composition factor `A₅` and `p = P^+(|G|) ≥ 11`,
EVERY part of any distinct-index coset partition of `G` is universal modulo `O^{p'}(G)`! -/
theorem theoremA_A5_no_nonuniversal_ge_11 {G : Type*} [Group G] [Fintype G]
    (hG : HasUniqueNonabelianCF G (alternatingGroup (Fin 5)))
    {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hpmax : ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ p)
    {ι : Type*} [Fintype ι] (P : CosetPartition G ι) (hdist : P.DistinctIndices) :
    ∀ i : ι, opPrimeSubgroup G p ≤ P.sub i := by
  classical
  haveI : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have hA5_na : ¬ IsMulCommutative (alternatingGroup (Fin 5)) := alternatingGroup_five_nonabelian
  have hpaut := prime_ge_seven_not_dvd_aut_A5 hp (by omega)
  let F := opPrimeSubgroup G p
  letI : Fintype F := Fintype.ofFinite _
  letI : Fintype (G ⧸ F) := Fintype.ofFinite _
  rcases automorphism_solvable_O_p_prime hA5_na hG hp hpaut with ⟨hFsolv, hdelta_le, _⟩
  haveI : Group.IsSolvable F := hFsolv
  by_contra hnot
  push Not at hnot
  have hFno : ∀ K : Subgroup F, K.Normal → ¬ p ∣ K.index → K = ⊤ :=
    fun K hKn hKnd => by haveI := hKn; exact opPrimeSubgroup_no_pPrime_normal hp K hKnd
  have hcrit := nonSolvable_menon_criterion P hdist hp (by omega) hpmax hnot ∅
    (by simp) (by simp) (by
      intro Y hYlt hndvd
      left
      rcases nonSolvable_local_index_div hp hFno hYlt hndvd with
        ⟨q, hqp, hqne, hqdvdF, hpow⟩ | ⟨R', hR'n, N', hN'n, T', hT'n, hT's, hT'na, _⟩
      · have hqdvdG : q ∣ Fintype.card G :=
          dvd_trans hqdvdF (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
                               exact Subgroup.card_subgroup_dvd_card F)
        exact ⟨q, hqp, lt_of_le_of_ne (hpmax q hqp hqdvdG) hqne, hpow⟩
      · exfalso
        haveI := hR'n; haveI := hN'n; haveI := hT'n; haveI := hT's
        haveI : Group.IsSolvable (F ⧸ R') := inferInstance
        haveI : Group.IsSolvable N' := inferInstance
        haveI : Group.IsSolvable T' := inferInstance
        haveI : IsMulCommutative T' := isMulCommutative_of_isSimpleGroup_of_isSolvable
        exact hT'na inferInstance)
  simp only [Finset.sum_empty, add_zero] at hcrit
  rw [mul_assoc] at hcrit
  have hdelta_A5 : (sunDefect (G ⧸ F) : ℝ) ≤ 8 / 7 := by
    have hQ : sunDefect (G ⧸ F) ≤ 8 / 7 := sunDefect_alternatingGroup_five ▸ hdelta_le
    have h' := (Rat.cast_le (K := ℝ)).mpr hQ; push_cast at h'; exact h'
  have hPiS_nn : 0 ≤ Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) := by
    have hPi : 0 ≤ Pi_p p := by
      unfold Pi_p eulerProd
      exact Finset.prod_nonneg (fun q hq => by
        have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
        have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        positivity)
    have hS : 0 ≤ S_p p := Finset.sum_nonneg (fun _ _ => by positivity)
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
      linarith
    positivity
  have hlt := menon_numeric_lt_seven_eighths hp hp11
  have h1 : (sunDefect (G ⧸ F) : ℝ) * (Pi_p p * (S_p p + 1 / ((p : ℝ) - 1))) ≤
      (8 / 7 : ℝ) * (Pi_p p * (S_p p + 1 / ((p : ℝ) - 1))) :=
    mul_le_mul_of_nonneg_right hdelta_A5 hPiS_nn
  linarith

/-- **Honest & Complete `A₅` Solvable-Radical Reduction Theorem:**
Every finite group `G` with unique nonabelian composition factor `A₅` whose `{2, 3, 5, 7}`-quotients
are HS (for instance, arbitrary `{2, 3, 5, 7}'`-solvable extensions of `A₅`, `S₅`, or `SL₂(5)`) is HS! -/
theorem theoremA_A5_extensions_isHS (G : Type*) [Group G] [Fintype G]
    (hG : HasUniqueNonabelianCF G (alternatingGroup (Fin 5)))
    (hBase : ∀ (N : Subgroup G) [N.Normal],
      letI : Fintype (G ⧸ N) := Fintype.ofFinite _
      (∀ q : ℕ, q.Prime → q ∣ Fintype.card (G ⧸ N) → q ≤ 7) → IsHS (G ⧸ N)) :
    IsHS G := by
  classical
  haveI : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have hA5_na : ¬ IsMulCommutative (alternatingGroup (Fin 5)) := alternatingGroup_five_nonabelian
  suffices h : ∀ n : ℕ, ∀ (A : Type _) [Group A] [Fintype A],
      Fintype.card A = n → HasUniqueNonabelianCF A (alternatingGroup (Fin 5)) →
      (∀ (N : Subgroup A) [N.Normal],
        letI : Fintype (A ⧸ N) := Fintype.ofFinite _
        (∀ q : ℕ, q.Prime → q ∣ Fintype.card (A ⧸ N) → q ≤ 7) → IsHS (A ⧸ N)) →
      IsHS A from h (Fintype.card G) G rfl hG hBase
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ hcard hA hAbase
    by_cases hle7 : ∀ q : ℕ, q.Prime → q ∣ Fintype.card A → q ≤ 7
    · -- Base case: `P^+(|A|) ≤ 7`, apply `hAbase ⊥` via `A ≃* A ⧸ ⊥`!
      let eBot : A ≃* A ⧸ (⊥ : Subgroup A) := quotientBotEquiv A
      rw [isHS_congr eBot]
      letI : Fintype (A ⧸ (⊥ : Subgroup A)) := Fintype.ofFinite _
      apply hAbase ⊥
      intro q hqp hqdvd
      have hceq : Fintype.card (A ⧸ (⊥ : Subgroup A)) = Fintype.card A :=
        Fintype.card_congr eBot.symm.toEquiv
      exact hle7 q hqp (hceq ▸ hqdvd)
    · -- `P^+(|A|) ≥ 11`! Descend by `O^{p'}(A)` using `theoremA_A5_no_nonuniversal_ge_11`!
      push Not at hle7
      rcases hle7 with ⟨q₀, hq₀p, hq₀dvd, hq₀gt7⟩
      have hnot3 : ¬ ∀ q : ℕ, q.Prime → q ∣ Fintype.card A → q ≤ 3 := fun hall => by
        have := hall q₀ hq₀p hq₀dvd; omega
      obtain ⟨p, hp, _, hpdvd, hpmax⟩ := exists_largest_prime_of_not_le_three hnot3
      have hp11 : 11 ≤ p := by
        have hq₀le := hpmax q₀ hq₀p hq₀dvd
        by_contra hlt
        have hlo : 8 ≤ p := by omega
        have hhi : p ≤ 10 := by omega
        interval_cases p <;> (revert hp; decide)
      intro ι _ h2 P hdist
      let F := opPrimeSubgroup A p
      letI : Fintype F := Fintype.ofFinite _
      letI : Fintype (A ⧸ F) := Fintype.ofFinite _
      have huniv := theoremA_A5_no_nonuniversal_ge_11 hA hp hp11 hpmax P hdist
      obtain ⟨P', hP'idx⟩ := partition_descend_of_universal F P huniv
      have hP'dist : P'.DistinctIndices := fun i j hij => hdist (by dsimp only at hij ⊢; rwa [hP'idx, hP'idx] at hij)
      have hQF := (automorphism_solvable_O_p_prime hA5_na hA hp
        (prime_ge_seven_not_dvd_aut_A5 hp (by omega))).2.2
      have hFnt : F ≠ ⊥ := opPrimeSubgroup_nontrivial hp hpdvd
      have hFgt1 : 1 < Nat.card F := by
        by_contra hle; apply hFnt; rw [eq_bot_iff]; intro x hx
        haveI : Subsingleton F := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : F) 1)
      have hlt : Fintype.card (A ⧸ F) < n := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup F
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at hmul
        have hqpos : 0 < Fintype.card (A ⧸ F) := Fintype.card_pos
        nlinarith
      -- Transfer `hAbase` to quotients of `A ⧸ F` via third isomorphism theorem!
      have hQbase : ∀ (N : Subgroup (A ⧸ F)) [N.Normal],
          letI : Fintype ((A ⧸ F) ⧸ N) := Fintype.ofFinite _
          (∀ q : ℕ, q.Prime → q ∣ Fintype.card ((A ⧸ F) ⧸ N) → q ≤ 7) → IsHS ((A ⧸ F) ⧸ N) := by
        intro N hNn hqle7
        haveI := hNn
        let N' : Subgroup A := N.comap (QuotientGroup.mk' F)
        haveI : N'.Normal := normal_comap (QuotientGroup.mk' F) N
        let eQ : (A ⧸ F) ⧸ N ≃* A ⧸ N' := (thirdIsoEquiv F N).symm
        rw [isHS_congr eQ]
        letI : Fintype (A ⧸ N') := Fintype.ofFinite _
        apply hAbase N'
        intro q hqp hqdvd
        have hceq : Nat.card (A ⧸ N') = Nat.card ((A ⧸ F) ⧸ N) :=
          Nat.card_congr eQ.symm.toEquiv
        rw [← @Nat.card_eq_fintype_card (A ⧸ N') (Fintype.ofFinite _)] at hqdvd
        apply hqle7 q hqp
        rw [← @Nat.card_eq_fintype_card ((A ⧸ F) ⧸ N) (Fintype.ofFinite _), ← hceq]
        exact hqdvd
      exact ih (Fintype.card (A ⧸ F)) hlt (A ⧸ F) rfl hQF hQbase ι h2 P' hP'dist

end BreakthroughTheoremA

/-! ### Section 4: Breakthrough Theorems B1 & B2 — Arbitrary-Fold Homogeneous Powers -/

section BreakthroughTheoremB

/-- **Unconditional Arbitrary-Multiplicity `PSL₂(7)` Homogeneous-Power Theorem:**
Every finite group `G` with `P^+(|G|) ≤ 7` whose nonabelian composition factors are all isomorphic
to `PSL2_7` (arbitrary multiplicity + arbitrary `{2, 3, 5, 7}`-solvable factors!) satisfies `IsHS G`! -/
theorem theoremB_PSL2_7_homogeneous_powers (G : Type*) [Group G] [Fintype G]
    (hG : AllNonabelianCFsIso G PSL2_7)
    (hpmax : ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ 7) :
    IsHS G := by
  classical
  have h7_dvd : 7 ∣ Fintype.card PSL2_7 := by rw [card_PSL2_7]; norm_num
  let F := opPrimeSubgroup G 7
  letI : Fintype F := Fintype.ofFinite _
  letI : Fintype (G ⧸ F) := Fintype.ofFinite _
  haveI : Group.IsSolvable (G ⧸ F) := isSolvable_quotient_opPrime_of_allCFs (by norm_num) h7_dvd hG
  intro ι _ h2 P hdist
  have hFno : ∀ K : Subgroup F, K.Normal → ¬ 7 ∣ K.index → K = ⊤ :=
    fun K hKn hKnd => by haveI := hKn; exact opPrimeSubgroup_no_pPrime_normal (by norm_num) K hKnd
  have huniv : ∀ i : ι, F ≤ P.sub i := by
    apply nonSolvable_seven_universal P hdist hpmax (sunDefect_solvable (G := G ⧸ F))
    intro Y hYlt hndvd
    rcases nonSolvable_local_index_div (by norm_num : Nat.Prime 7) hFno hYlt hndvd with
      ⟨q, hqp, hqne, hqdvdF, hpow⟩ | ⟨R', hR'n, N', hN'n, T', hT'n, hT's, hT'na, M₀, hM₀max, hM₀nd, hM₀dvd⟩
    · have hqdvdG : q ∣ Fintype.card G :=
        dvd_trans hqdvdF (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
                             exact Subgroup.card_subgroup_dvd_card F)
      have hqlt : q < 7 := lt_of_le_of_ne (hpmax q hqp hqdvdG) hqne
      have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := by
        interval_cases q <;> first | (simp; done) | (exfalso; revert hqp; decide)
      rcases hq235 with rfl | rfl | rfl
      · left; rw [orderOf_two_zmod7] at hpow; exact hpow
      · right; left; rw [orderOf_three_zmod7] at hpow; exact hpow
      · right; right; rw [orderOf_five_zmod7] at hpow; exact hpow
    · haveI := hR'n; haveI := hN'n; haveI := hT'n
      rcases hG F R' N' T' hT's hT'na with ⟨e⟩
      let M₁ : Subgroup PSL2_7 := M₀.map e.toMonoidHom
      have hM₁idx : M₁.index = M₀.index := index_map_mulEquiv e M₀
      have hM₁ne : M₁ ≠ ⊤ := fun htop => hM₀max.1 (eq_top_iff.mpr fun x _ => by
        have : e x ∈ M₁ := htop ▸ Subgroup.mem_top _
        rcases this with ⟨y, hy, hyx⟩; exact (e.injective hyx) ▸ hy)
      rcases (PSL2_7_proper_index_div M₁ hM₁ne).2 with h7 | h8
      · exact absurd (hM₁idx ▸ h7) hM₀nd
      · exact Or.inl (dvd_trans (hM₁idx ▸ h8) hM₀dvd)
  obtain ⟨P', hP'idx⟩ := partition_descend_of_universal F P huniv
  have hP'dist : P'.DistinctIndices := fun i j hij => hdist (by dsimp only at hij ⊢; rwa [hP'idx, hP'idx] at hij)
  exact solvable_isHS (G ⧸ F) ι h2 P' hP'dist

/-- **Breakthrough Theorem B1 (Arbitrary-Fold Homogeneous Powers of `A_n`, `n ≥ 11`, ZERO CFSG!):**
Let `n ≥ 11`, let `p` be the largest prime `≤ n`, and let `S` be a finite nonabelian simple group
with `p ∣ |S|` whose `p'`-index maximal subgroup indices are contained in
`{C(n, k) | 1 ≤ k ≤ n - p} ∪ D_prim` satisfying the Jordan (1873) / Bochert (1889) / classical `n ≤ 15`
bounds (zero CFSG!). Then EVERY finite group `G` with `P^+(|G|) ≤ n` whose nonabelian composition
factors are all isomorphic to `S` (arbitrary multiplicity + arbitrary `n`-smooth solvable factors!)
satisfies the Herzog–Schönheim Conjecture! -/
theorem theoremB1_An_homogeneous_powers {S : Type*} [Group S] [Fintype S]
    {n p : ℕ} (hn11 : 11 ≤ n) (hp : p.Prime) (hpn : p ≤ n)
    (hpmax_n : ∀ q : ℕ, q.Prime → q ≤ n → q ≤ p)
    (hpS : p ∣ Fintype.card S)
    (D_prim : Finset ℕ)
    (hDp_pos : ∀ m ∈ D_prim, 0 < m)
    (hDp_smooth : ∀ m ∈ D_prim, m.primeFactors ⊆ (Finset.range (p + 1)).filter Nat.Prime)
    (hS_max : ∀ M : Subgroup S, IsCoatom M → ¬ p ∣ M.index →
      (∃ k ∈ Finset.Icc 1 (n - p), Nat.choose n k ∣ M.index) ∨ (∃ m ∈ D_prim, m ∣ M.index))
    (hJord : p + 3 ≤ n → D_prim = ∅)
    (h11 : n = 11 → ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ 1 / 2520 + 1 / 362880)
    (h12 : n = 12 → ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ 1 / 2520)
    (h13 : n = 13 → ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ 1 / 554400 + 1 / 39916800)
    (h14 : n = 14 → ∑ m ∈ D_prim, ((m : ℝ)⁻¹) ≤ 1 / 39916800)
    (h15 : n = 15 → D_prim = ∅)
    (hBochert_dvd : 17 ≤ n → ∀ m ∈ D_prim, m ∣ n.factorial / 2)
    (hBochert_ge : 17 ≤ n → ∀ m ∈ D_prim, ((n + 1) / 2).factorial / 2 ≤ m) :
    ∀ (G : Type*) [Group G] [Fintype G],
      AllNonabelianCFsIso G S → (∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ n) → IsHS G := by
  classical
  intro G _ _ hG hGmax_n
  have hGmax_p : ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ p :=
    fun q hqp hqdvd => hpmax_n q hqp (hGmax_n q hqp hqdvd)
  have hp11 : 11 ≤ p := hpmax_n 11 (by norm_num) hn11
  let F := opPrimeSubgroup G p
  letI : Fintype F := Fintype.ofFinite _
  letI : Fintype (G ⧸ F) := Fintype.ofFinite _
  haveI : Group.IsSolvable (G ⧸ F) := isSolvable_quotient_opPrime_of_allCFs hp hpS hG
  intro ι _ h2 P hdist
  have hFno : ∀ K : Subgroup F, K.Normal → ¬ p ∣ K.index → K = ⊤ :=
    fun K hKn hKnd => by haveI := hKn; exact opPrimeSubgroup_no_pPrime_normal hp K hKnd
  let D_int : Finset ℕ := (Finset.Icc 1 (n - p)).image (fun k => Nat.choose n k)
  let D_all : Finset ℕ := D_int ∪ D_prim
  have hD_pos : ∀ m ∈ D_all, 0 < m := by
    intro m hm
    rcases Finset.mem_union.mp hm with hint | hpr
    · rcases Finset.mem_image.mp hint with ⟨k, hk, rfl⟩
      exact Nat.choose_pos (by have := (Finset.mem_Icc.mp hk).2; omega)
    · exact hDp_pos m hpr
  have hD_smooth : ∀ m ∈ D_all, m.primeFactors ⊆ (Finset.range (p + 1)).filter Nat.Prime := by
    intro m hm
    rcases Finset.mem_union.mp hm with hint | hpr
    · rcases Finset.mem_image.mp hint with ⟨k, hk, rfl⟩
      intro q hq
      rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqdvd, _⟩
      have hkn : k ≤ n := by have := (Finset.mem_Icc.mp hk).2; omega
      have hqfac : q ∣ n.factorial := dvd_trans hqdvd (by
        have h := Nat.choose_mul_factorial_mul_factorial hkn
        exact ⟨k.factorial * (n - k).factorial, by linarith⟩)
      have hqn : q ≤ n := hqp.dvd_factorial.mp hqfac
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hpmax_n q hqp hqn)), hqp⟩
    · exact hDp_smooth m hpr
  have huniv : ∀ i : ι, F ≤ P.sub i := by
    by_contra hnot
    push Not at hnot
    have hcrit := nonSolvable_menon_criterion P hdist hp (by omega) hGmax_p hnot D_all hD_pos hD_smooth (by
      intro Y hYlt hndvd
      rcases nonSolvable_local_index_div hp hFno hYlt hndvd with
        ⟨q, hqp, hqne, hqdvdF, hpow⟩ | ⟨R', hR'n, N', hN'n, T', hT'n, hT's, hT'na, M₀, hM₀max, hM₀nd, hM₀dvd⟩
      · left
        have hqdvdG : q ∣ Fintype.card G :=
          dvd_trans hqdvdF (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
                               exact Subgroup.card_subgroup_dvd_card F)
        exact ⟨q, hqp, lt_of_le_of_ne (hGmax_p q hqp hqdvdG) hqne, hpow⟩
      · right
        haveI := hR'n; haveI := hN'n; haveI := hT'n
        rcases hG F R' N' T' hT's hT'na with ⟨e⟩
        let M₁ : Subgroup S := M₀.map e.toMonoidHom
        have hM₁idx : M₁.index = M₀.index := index_map_mulEquiv e M₀
        have hM₁max : IsCoatom M₁ := by
          refine ⟨fun htop => hM₀max.1 (eq_top_iff.mpr fun x _ => by
            have : e x ∈ M₁ := htop ▸ Subgroup.mem_top _
            rcases this with ⟨y, hy, hyx⟩; exact (e.injective hyx) ▸ hy), ?_⟩
          intro K hM₁K
          have hlt : M₀ < K.comap e.toMonoidHom := by
            refine lt_of_le_of_ne (fun x hx => hM₁K.le ⟨x, hx, rfl⟩) (fun heq => hM₁K.ne' ?_)
            apply le_antisymm _ hM₁K.le
            intro y hyK
            have : e.symm y ∈ M₀ := by rw [heq]; change e (e.symm y) ∈ K; simpa using hyK
            exact ⟨e.symm y, this, e.apply_symm_apply y⟩
          have htop := hM₀max.2 (K.comap e.toMonoidHom) hlt
          rw [eq_top_iff]; intro y _
          have : e.symm y ∈ K.comap e.toMonoidHom := htop ▸ Subgroup.mem_top _
          change e (e.symm y) ∈ K at this; simpa using this
        rcases hS_max M₁ hM₁max (hM₁idx.symm ▸ hM₀nd) with ⟨k, hk, hkdvd⟩ | ⟨m, hm, hmdvd⟩
        · exact ⟨Nat.choose n k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk),
            dvd_trans hkdvd (hM₁idx ▸ hM₀dvd)⟩
        · exact ⟨m, Finset.mem_union_right _ hm, dvd_trans hmdvd (hM₁idx ▸ hM₀dvd)⟩)
    rw [sunDefect_solvable (G := G ⧸ F)] at hcrit
    simp only [Rat.cast_one, one_mul] at hcrit
    have hD_sum : ∑ m ∈ D_all, ((m : ℝ)⁻¹) ≤
        (∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹)) + (∑ m ∈ D_prim, ((m : ℝ)⁻¹)) := by
      have hiu := Finset.sum_union_inter (s₁ := D_int) (s₂ := D_prim) (f := fun m => ((m : ℝ)⁻¹))
      have hinter_nn : 0 ≤ ∑ m ∈ D_int ∩ D_prim, ((m : ℝ)⁻¹) := Finset.sum_nonneg (fun _ _ => by positivity)
      have himg : ∑ m ∈ D_int, ((m : ℝ)⁻¹) ≤ ∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹) :=
        sum_image_le_of_nonneg' (Finset.Icc 1 (n - p)) (fun k => Nat.choose n k) (fun m => ((m : ℝ)⁻¹))
          (fun _ => by positivity)
      linarith
    have hPi_nn : 0 ≤ Pi_p p := by
      unfold Pi_p eulerProd
      exact Finset.prod_nonneg (fun q hq => by
        have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
        have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        positivity)
    have hlt := theoremB1_all_n hn11 hp hpn hpmax_n hJord h11 h12 h13 h14 h15 hBochert_dvd hBochert_ge
    have hmul := mul_le_mul_of_nonneg_left (show S_p p + (∑ m ∈ D_all, ((m : ℝ)⁻¹)) + 1 / ((p : ℝ) - 1) ≤
      S_p p + (∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹)) +
      (∑ m ∈ D_prim, ((m : ℝ)⁻¹)) + 1 / ((p : ℝ) - 1) by linarith) hPi_nn
    linarith
  obtain ⟨P', hP'idx⟩ := partition_descend_of_universal F P huniv
  have hP'dist : P'.DistinctIndices := fun i j hij => hdist (by dsimp only at hij ⊢; rwa [hP'idx, hP'idx] at hij)
  exact solvable_isHS (G ⧸ F) ι h2 P' hP'dist

/-- **Breakthrough Theorem B2 (Arbitrary-Fold Homogeneous Powers of `PSL₂(q)`, ZERO CFSG!):**
Let `p ≥ 11` be prime and `q ≥ p - 1` be a prime power (`q ≠ 10, 12, 14`), and let `S` be a finite
nonabelian simple group with `p ∣ |S|` whose `p'`-index maximal subgroup indices `D_nonab` satisfy
Dickson's reciprocal bound (Borel + dihedral + subfield, zero CFSG!). Then EVERY finite group `G`
with `P^+(|G|) ≤ p` whose nonabelian composition factors are all isomorphic to `S` (arbitrary
multiplicity + arbitrary `p`-smooth solvable factors!) satisfies the Herzog–Schönheim Conjecture! -/
theorem theoremB2_PSL2q_homogeneous_powers {S : Type*} [Group S] [Fintype S]
    {p q : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hqp : p - 1 ≤ q)
    (hpS : p ∣ Fintype.card S)
    (D_nonab : Finset ℕ)
    (hD_pos : ∀ m ∈ D_nonab, 0 < m)
    (hD_smooth : ∀ m ∈ D_nonab, m.primeFactors ⊆ (Finset.range (p + 1)).filter Nat.Prime)
    (hS_max : ∀ M : Subgroup S, IsCoatom M → ¬ p ∣ M.index → ∃ m ∈ D_nonab, m ∣ M.index)
    (hcase :
      (q = p ∧ ∑ m ∈ D_nonab, ((m : ℝ)⁻¹) ≤ 1 / ((p : ℝ) + 1)) ∨
      (17 ≤ p ∧ q = p - 1 ∧
        ∑ m ∈ D_nonab, ((m : ℝ)⁻¹) ≤
          2 / ((q : ℝ) * ((q : ℝ) - 1)) + 2 / ((q : ℝ) * Real.sqrt (q : ℝ)) +
          ((Nat.log 2 q : ℝ)) / ((q : ℝ) ^ 2)) ∨
      ((if p ≤ 13 then 25 else p + 1) ≤ q ∧
        ∑ m ∈ D_nonab, ((m : ℝ)⁻¹) ≤
          1 / ((q : ℝ) + 1) + 2 / ((q : ℝ) * ((q : ℝ) - 1)) + 2 / ((q : ℝ) * Real.sqrt (q : ℝ)) +
          ((Nat.log 2 q : ℝ)) / ((q : ℝ) ^ 2))) :
    ∀ (G : Type*) [Group G] [Fintype G],
      AllNonabelianCFsIso G S → (∀ r : ℕ, r.Prime → r ∣ Fintype.card G → r ≤ p) → IsHS G := by
  classical
  intro G _ _ hG hGmax_p
  let F := opPrimeSubgroup G p
  letI : Fintype F := Fintype.ofFinite _
  letI : Fintype (G ⧸ F) := Fintype.ofFinite _
  haveI : Group.IsSolvable (G ⧸ F) := isSolvable_quotient_opPrime_of_allCFs hp hpS hG
  intro ι _ h2 P hdist
  have hFno : ∀ K : Subgroup F, K.Normal → ¬ p ∣ K.index → K = ⊤ :=
    fun K hKn hKnd => by haveI := hKn; exact opPrimeSubgroup_no_pPrime_normal hp K hKnd
  have huniv : ∀ i : ι, F ≤ P.sub i := by
    by_contra hnot
    push Not at hnot
    have hcrit := nonSolvable_menon_criterion P hdist hp (by omega) hGmax_p hnot D_nonab hD_pos hD_smooth (by
      intro Y hYlt hndvd
      rcases nonSolvable_local_index_div hp hFno hYlt hndvd with
        ⟨r, hrp, hrne, hrdvdF, hpow⟩ | ⟨R', hR'n, N', hN'n, T', hT'n, hT's, hT'na, M₀, hM₀max, hM₀nd, hM₀dvd⟩
      · left
        have hrdvdG : r ∣ Fintype.card G :=
          dvd_trans hrdvdF (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
                               exact Subgroup.card_subgroup_dvd_card F)
        exact ⟨r, hrp, lt_of_le_of_ne (hGmax_p r hrp hrdvdG) hrne, hpow⟩
      · right
        haveI := hR'n; haveI := hN'n; haveI := hT'n
        rcases hG F R' N' T' hT's hT'na with ⟨e⟩
        let M₁ : Subgroup S := M₀.map e.toMonoidHom
        have hM₁idx : M₁.index = M₀.index := index_map_mulEquiv e M₀
        have hM₁max : IsCoatom M₁ := by
          refine ⟨fun htop => hM₀max.1 (eq_top_iff.mpr fun x _ => by
            have : e x ∈ M₁ := htop ▸ Subgroup.mem_top _
            rcases this with ⟨y, hy, hyx⟩; exact (e.injective hyx) ▸ hy), ?_⟩
          intro K hM₁K
          have hlt : M₀ < K.comap e.toMonoidHom := by
            refine lt_of_le_of_ne (fun x hx => hM₁K.le ⟨x, hx, rfl⟩) (fun heq => hM₁K.ne' ?_)
            apply le_antisymm _ hM₁K.le
            intro y hyK
            have : e.symm y ∈ M₀ := by rw [heq]; change e (e.symm y) ∈ K; simpa using hyK
            exact ⟨e.symm y, this, e.apply_symm_apply y⟩
          have htop := hM₀max.2 (K.comap e.toMonoidHom) hlt
          rw [eq_top_iff]; intro y _
          have : e.symm y ∈ K.comap e.toMonoidHom := htop ▸ Subgroup.mem_top _
          change e (e.symm y) ∈ K at this; simpa using this
        rcases hS_max M₁ hM₁max (hM₁idx.symm ▸ hM₀nd) with ⟨m, hm, hmdvd⟩
        exact ⟨m, hm, dvd_trans hmdvd (hM₁idx ▸ hM₀dvd)⟩)
    rw [sunDefect_solvable (G := G ⧸ F)] at hcrit
    simp only [Rat.cast_one, one_mul] at hcrit
    linarith [theoremB2_all_q hp hp11 hqp hcase]
  obtain ⟨P', hP'idx⟩ := partition_descend_of_universal F P huniv
  have hP'dist : P'.DistinctIndices := fun i j hij => hdist (by dsimp only at hij ⊢; rwa [hP'idx, hP'idx] at hij)
  exact solvable_isHS (G ⧸ F) ι h2 P' hP'dist

end BreakthroughTheoremB

end HerzogSchonheim
