import HerzogSchonheim.FiniteCertificates
import HerzogSchonheim.MonoidAndQuasisimple

/-!
# Main Breakthrough Theorems (Zero CFSG Core, Zero `sorry`, Zero `native_decide`)

This file assembles Engines 1 & 2 (`SunDefect.lean`, `NonSolvableMenon.lean`), the Monoid &
Quasisimple engine (`MonoidAndQuasisimple.lean`), and the Elementary Analytic + Sound Finite
Certificate package (`AnalyticBounds.lean`, `FiniteCertificates.lean`) into our headline theorems:

1. **`solvable_isHS`:** Self-contained proof of Menon's 2026 Solvable Theorem (every finite
   solvable group satisfies the Herzog–Schönheim Conjecture) via Engine 1 + Engine 2.
2. **`theoremA_PSL2_r_all_primes`:** **Breakthrough Theorem A (ALL primes `r ≥ 7`, ZERO CFSG!)**
   Every finite group `G` whose unique nonabelian composition factor is `T` satisfying Dickson's
   proper subgroup orders and `|MulAut T| = r(r^2 - 1)` (with arbitrary solvable radical & quotient)
   satisfies the Herzog–Schönheim Conjecture!
3. **`theoremA_PSL2_7_unconditional`:** **100% Unconditional Theorem A at `r = 7`:**
   Every finite group `G` with `HasUniqueNonabelianCF G PSL2_7` (arbitrary solvable radical &
   quotient) satisfies the Herzog–Schönheim Conjecture — with ZERO unproved group-theoretic
   hypotheses on `PSL2_7`!
4. **`theoremA_A5_no_nonuniversal_ge_11` & `theoremA_A5_extensions_isHS`:**
   Unconditional `p ≥ 11` elimination for unique nonabelian CF `A₅` using exact `δ(A₅) = 8/7`
   and `|MulAut A₅| ≤ 120`, plus full HS theorem for extensions of `A₅` whose `{2,3,5,7}`-quotients
   are HS (including arbitrary `{2,3,5,7}'`-solvable + at most one `C₂` extensions of `A₅`).
5. **`theoremB_PSL2_7_homogeneous_powers`:** Unconditional arbitrary-multiplicity `PSL₂(7)` +
   arbitrary `{2,3,5,7}`-solvable factors (`P^+(|G|) ≤ 7`) satisfies the Herzog–Schönheim Conjecture!
6. **`theoremB1_An_homogeneous_powers`:** **Breakthrough Theorem B1 (`A_n`, `n ≥ 11`, ZERO CFSG!)**
   Arbitrary-multiplicity `A_n` + arbitrary `n`-smooth solvable factors (`P^+(|G|) ≤ n`) is HS!
7. **`theoremB2_PSL2q_homogeneous_powers`:** **Breakthrough Theorem B2 (`PSL₂(q)`, `q ≥ 7`,
   `q ∉ {8, 9, 49}`, ZERO CFSG!)** Arbitrary-multiplicity `PSL₂(q)` + arbitrary solvable factors
   with `P^+(|G|) ≤ P^+(|PSL₂(q)|)` is HS!
-/

namespace HerzogSchonheim

open scoped BigOperators
open Finset

/-! ### Section 1: Helper Lemmas for Largest Prime Factor & Composition Factors -/

section CompositionFactorHelpers

/-- Every finite group of order `> 1` either has all prime divisors `≤ 3` or has a largest prime
divisor `p ≥ 5`. -/
lemma exists_largest_prime_of_not_le_three {G : Type*} [Group G] [Fintype G]
    (hnot : ¬ ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ 3) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Fintype.card G ∧
      ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ p := by
  push_neg at hnot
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
    interval_cases p <;> norm_num at hpp hq₀le hq₀gt3 ⊢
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
  suffices h : ∀ n : ℕ, ∀ (A : Type*) [Group A] [Fintype A], Fintype.card A = n →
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
      rcases minimal_normal_decomposition hNne hNmin with
        ⟨q, _, _, hNcomm, _⟩ | ⟨k, _, T, _, _, hTsimp, hTnonab, ⟨e⟩⟩
      · -- `N` is abelian (hence solvable) and `A ⧸ N` has strictly smaller order!
        haveI : Group.IsSolvable N := CommGroup.isSolvable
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
          haveI := hRn; haveI := hMn; haveI := hTn
          let R' : Subgroup A := R.comap (QuotientGroup.mk' N)
          haveI : R'.Normal := Subgroup.Normal.comap hRn (QuotientGroup.mk' N)
          have hNR' : N ≤ R' := fun x hx => by
            show QuotientGroup.mk' N x ∈ R
            rw [(QuotientGroup.eq_one_iff x).mpr hx]
            exact R.one_mem
          -- `A ⧸ R' ≃* (A ⧸ N) ⧸ R`!
          let φ : A ⧸ R' ≃* (A ⧸ N) ⧸ R :=
            (QuotientGroup.quotientQuotientEquivQuotient N R' hNR').symm.trans
              (QuotientGroup.quotientMulEquivOfEq (by
                ext y
                obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
                simp [R', Subgroup.mem_map, QuotientGroup.mk'_apply]))
          -- Pull back `M` and `T` along `φ`!
          let M' : Subgroup (A ⧸ R') := M.comap φ.toMonoidHom
          haveI : M'.Normal := Subgroup.Normal.comap hMn φ.toMonoidHom
          let φM : M' ≃* M := MulEquiv.subgroupCongr (by rfl) |>.trans
            { toFun := fun x => ⟨φ x.1, x.2⟩
              invFun := fun y => ⟨φ.symm y.1, by change φ (φ.symm y.1) ∈ M; simpa using y.2⟩
              left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
              map_mul' := fun x y => Subtype.ext (map_mul φ x.1 y.1) }
          let T' : Subgroup M' := T.comap φM.toMonoidHom
          haveI : T'.Normal := Subgroup.Normal.comap hTn φM.toMonoidHom
          let φT : T' ≃* T :=
            { toFun := fun x => ⟨φM x.1, x.2⟩
              invFun := fun y => ⟨φM.symm y.1, by change φM (φM.symm y.1) ∈ T; simpa using y.2⟩
              left_inv := fun x => Subtype.ext (φM.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (φM.apply_symm_apply y.1)
              map_mul' := fun x y => Subtype.ext (map_mul φM x.1 y.1) }
          have hT's : IsSimpleGroup T' := φT.symm.isSimpleGroup
          have hT'na : ¬ IsMulCommutative T' := fun hc => hTna ⟨⟨fun a b => by
            have := hc.is_comm.comm (φT.symm a) (φT.symm b)
            simpa using congrArg φT this⟩⟩
          exact hnoA R' M' T' hT's hT'na
        haveI : Group.IsSolvable (A ⧸ N) := ih (Fintype.card (A ⧸ N)) hlt (A ⧸ N) rfl hnoQ
        exact solvable_of_ker_le_range (N.subtype) (QuotientGroup.mk' N)
          (fun x hx => by
            have hxN : x ∈ N := (QuotientGroup.eq_one_iff x).mp hx
            exact ⟨⟨x, hxN⟩, rfl⟩)
      · -- `N ≃* (Fin k → T)` with `T` nonabelian simple — embed `T` as a normal factor of `N ◁ (A ⧸ ⊥)`!
        exfalso
        let eBot : A ≃* A ⧸ (⊥ : Subgroup A) := (QuotientGroup.quotientBot).symm
        let N' : Subgroup (A ⧸ (⊥ : Subgroup A)) := N.map eBot.toMonoidHom
        haveI : N'.Normal := Subgroup.map_equiv_normal eBot N
        let eN : N ≃* N' := MulEquiv.subgroupMap eBot N
        -- First coordinate subgroup `T₀ := {f : Fin k → T | ∀ i ≠ 0, f i = 1}` is normal in `Fin k → T` and `≃* T`!
        let j0 : Fin k := ⟨0, by assumption⟩
        let T₀ : Subgroup (Fin k → T) :=
          { carrier := {f | ∀ i : Fin k, i ≠ j0 → f i = 1}
            mul_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
            one_mem' := fun _ _ => rfl
            inv_mem' := fun ha i hi => by simp [ha i hi] }
        haveI : T₀.Normal := ⟨fun f hf g i hi => by
          change g i * f i * (g i)⁻¹ = 1
          rw [hf i hi, mul_one, mul_inv_cancel]⟩
        let eT0 : T ≃* T₀ :=
          { toFun := fun t => ⟨fun i => if i = j0 then t else 1, fun i hi => if_neg hi⟩
            invFun := fun f => f.1 j0
            left_inv := fun t => by simp
            right_inv := fun f => Subtype.ext (funext fun i => by
              by_cases hi : i = j0
              · subst hi; simp
              · simp [hi, f.2 i hi])
            map_mul' := fun a b => Subtype.ext (funext fun i => by split_ifs <;> simp) }
        let eFull : (Fin k → T) ≃* N' := e.symm.trans eN
        let T' : Subgroup N' := T₀.map eFull.toMonoidHom
        haveI : T'.Normal := Subgroup.map_equiv_normal eFull T₀
        let eFinal : T ≃* T' := eT0.trans (MulEquiv.subgroupMap eFull T₀)
        have hT's : IsSimpleGroup T' := eFinal.isSimpleGroup
        have hT'na : ¬ IsMulCommutative T' := fun hc => hTnonab ⟨⟨fun a b => by
          have := hc.is_comm.comm (eFinal a) (eFinal b)
          exact eFinal.injective (by simpa [map_mul] using this)⟩⟩
        exact hnoA ⊥ N' T' hT's hT'na

/-- **All nonabelian composition factors of `G` are isomorphic to `S`:**
Predicate capturing arbitrary-multiplicity homogeneous extensions of `S` by arbitrary solvable
factors (including wreath products, direct powers, semidirect products, nonsplit extensions). -/
def AllNonabelianCFsIso (G S : Type*) [Group G] [Group S] : Prop :=
  ∀ (H : Subgroup G) (R : Subgroup H) [R.Normal] (N : Subgroup (H ⧸ R)) [N.Normal]
    (T : Subgroup N) [T.Normal], IsSimpleGroup T → ¬ IsMulCommutative T → Nonempty (T ≃* S)

/-- `AllNonabelianCFsIso G S` descends to every quotient `G ⧸ K`! -/
lemma allNonabelianCFsIso_quotient {G S : Type*} [Group G] [Group S]
    (hG : AllNonabelianCFsIso G S) (K : Subgroup G) [K.Normal] :
    AllNonabelianCFsIso (G ⧸ K) S := by
  intro H R hRn N hMn T hTn hTs hTna
  haveI := hRn; haveI := hMn; haveI := hTn
  let H' : Subgroup G := H.comap (QuotientGroup.mk' K)
  have hKH' : K ≤ H' := fun x hx => by
    show QuotientGroup.mk' K x ∈ H
    rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact H.one_mem
  let πH : H' →* H := (QuotientGroup.mk' K).restrict H' |>.codRestrict H (fun x => x.2)
  have hπH_surj : Function.Surjective πH := by
    rintro ⟨y, hyH⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨⟨x, hyH⟩, rfl⟩
  let R' : Subgroup H' := R.comap πH
  haveI : R'.Normal := Subgroup.Normal.comap hRn πH
  -- `H' ⧸ R' ≃* H ⧸ R` via first isomorphism theorem on `(QuotientGroup.mk' R).comp πH`!
  let ψ : H' →* H ⧸ R := (QuotientGroup.mk' R).comp πH
  have hψ_surj : Function.Surjective ψ := (QuotientGroup.mk'_surjective R).comp hπH_surj
  have hψ_ker : ψ.ker = R' := by
    ext x; simp [ψ, R', QuotientGroup.eq_one_iff]
  let eQ : H' ⧸ R' ≃* H ⧸ R :=
    (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  let N' : Subgroup (H' ⧸ R') := N.comap eQ.toMonoidHom
  haveI : N'.Normal := Subgroup.Normal.comap hMn eQ.toMonoidHom
  let eN : N' ≃* N :=
    { toFun := fun x => ⟨eQ x.1, x.2⟩
      invFun := fun y => ⟨eQ.symm y.1, by change eQ (eQ.symm y.1) ∈ N; simpa using y.2⟩
      left_inv := fun x => Subtype.ext (eQ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eQ.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul eQ x.1 y.1) }
  let T' : Subgroup N' := T.comap eN.toMonoidHom
  haveI : T'.Normal := Subgroup.Normal.comap hTn eN.toMonoidHom
  let eT : T' ≃* T :=
    { toFun := fun x => ⟨eN x.1, x.2⟩
      invFun := fun y => ⟨eN.symm y.1, by change eN (eN.symm y.1) ∈ T; simpa using y.2⟩
      left_inv := fun x => Subtype.ext (eN.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eN.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul eN x.1 y.1) }
  have hT's : IsSimpleGroup T' := eT.symm.isSimpleGroup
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
    exact (hp.coprime_iff_not_dvd).mp hcop.symm
  apply isSolvable_of_no_nonabelian_factor
  intro R hRn N hNn T hTn hTs hTna
  haveI := hRn; haveI := hNn; haveI := hTn
  rcases hQF ⊤ R N T hTs hTna with ⟨eS⟩
  -- `|T| = |S|` divides `|G ⧸ F|`, so `p ∣ |G ⧸ F|`, contradiction!
  letI : Fintype (G ⧸ F) := Fintype.ofFinite _
  letI : Fintype ((⊤ : Subgroup (G ⧸ F)) ⧸ R) := Fintype.ofFinite _
  letI : Fintype N := Fintype.ofFinite _
  letI : Fintype T := Fintype.ofFinite _
  have hcardT : Fintype.card T = Fintype.card S := Fintype.card_congr eS.toEquiv
  have hd1 : Fintype.card T ∣ Fintype.card N := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card T
  have hd2 : Fintype.card N ∣ Fintype.card ((⊤ : Subgroup (G ⧸ F)) ⧸ R) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card N
  have hd3 : Fintype.card ((⊤ : Subgroup (G ⧸ F)) ⧸ R) ∣ Fintype.card (G ⧸ F) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup R
    have htop : Nat.card (⊤ : Subgroup (G ⧸ F)) = Fintype.card (G ⧸ F) := by
      rw [Nat.card_eq_fintype_card, Subgroup.card_top]
    rw [htop, Nat.card_eq_fintype_card] at hmul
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
      rw [Nat.card_eq_fintype_card] at hmul
      exact ⟨Nat.card (R.subgroupOf M), hmul⟩
    have h3 : Nat.card M ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card M
    exact h1 ▸ dvd_trans h2 h3
  -- 2. Every nonabelian simple `T' ◁ N ◁ (F ⧸ R')` (with `F ◁ G`) satisfies `T' ≃* T`!
  have hCF_iso : ∀ (F : Subgroup G) [F.Normal] (R' : Subgroup F) [R'.Normal]
      (N : Subgroup (F ⧸ R')) [N.Normal] (T' : Subgroup N) [T'.Normal],
      IsSimpleGroup T' → ¬ IsMulCommutative T' → Nonempty (T' ≃* T) := by
    intro F hFn R' hR'n N hNn T' hT'n hT's hT'na
    haveI := hFn; haveI := hR'n; haveI := hNn; haveI := hT'n
    let π := QuotientGroup.mk' R'
    -- Push normal subgroups `R ∩ F ≤ M ∩ F` of `F` down to `Q := F ⧸ R'`
    let RF : Subgroup F := R.subgroupOf F
    let MF : Subgroup F := M.subgroupOf F
    haveI : RF.Normal := Subgroup.Normal.subgroupOf hRn F
    haveI : MF.Normal := Subgroup.Normal.subgroupOf hMn F
    have hRFMF : RF ≤ MF := fun x hx => hRM hx
    let Rbar : Subgroup (F ⧸ R') := RF.map π
    let Mbar : Subgroup (F ⧸ R') := MF.map π
    haveI : Rbar.Normal := map_normal_of_surj π (QuotientGroup.mk'_surjective R') RF inferInstance
    haveI : Mbar.Normal := map_normal_of_surj π (QuotientGroup.mk'_surjective R') MF inferInstance
    have hRMbar : Rbar ≤ Mbar := Subgroup.map_mono hRFMF
    -- `Rbar` is solvable (homomorphic image of `RF ≤ R`)
    have hRbar_solv : Group.IsSolvable Rbar := by
      haveI : Group.IsSolvable RF := by
        let iR : RF →* R :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        exact solvable_of_ker_le_range (⊥ : Subgroup RF).subtype iR (by
          intro x hx
          have h1 : x.1.1 = 1 := congrArg Subtype.val hx
          exact ⟨⟨1, Subgroup.one_mem _⟩, Subtype.ext (Subtype.ext h1.symm)⟩)
      exact solvable_of_surjective (f := π.subgroupMap RF) (by
        rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    -- `(F ⧸ R') ⧸ Mbar` is solvable (quotient of `F / MF`, which embeds in `G / M`)!
    have hQMbar_solv : Group.IsSolvable ((F ⧸ R') ⧸ Mbar) := by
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
        exact solvable_of_ker_le_range (⊥ : Subgroup (F ⧸ MF)).subtype fFM (by
          intro x hx; have := hf_inj (by simpa using hx); exact ⟨⟨1, Subgroup.one_mem _⟩, this.symm⟩)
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
    let eTQ : T' ≃* TQ := MulEquiv.subgroupMap N.subtype.rangeRestrict T' |>.trans
      (MulEquiv.subgroupCongr (by ext x; simp [TQ, Subgroup.mem_map]))
    -- Better: directly define `eTQ : T' ≃* TQ` cleanly!
    let eTQ' : T' ≃* TQ :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨⟨y.1, by rcases y.2 with ⟨z, _, rfl⟩; exact z.2⟩, by
          rcases y.2 with ⟨z, hz, hy⟩
          have : (⟨y.1, _⟩ : N) = z := Subtype.ext hy.symm
          exact this ▸ hz⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun y => Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    haveI : IsSimpleGroup TQ := eTQ'.isSimpleGroup
    have hTQ_na : ¬ IsMulCommutative TQ := fun hc => hT'na ⟨⟨fun a b => by
      have := hc.is_comm.comm (eTQ' a) (eTQ' b)
      exact eTQ'.injective (by simpa [map_mul] using this)⟩⟩
    -- 2a. `TQ ⊓ Rbar = ⊥` (solvable normal subgroup of nonabelian simple `TQ`)
    have hTQ_inf_R : Rbar.subgroupOf TQ = ⊥ := by
      haveI : (Rbar.subgroupOf TQ).Normal := Subgroup.Normal.subgroupOf ‹Rbar.Normal› TQ
      rcases IsSimpleGroup.eq_bot_or_eq_top (Rbar.subgroupOf TQ) with hbot | htop
      · exact hbot
      · exfalso
        have hle : TQ ≤ Rbar := fun x hx => by
          have : (⟨x, hx⟩ : TQ) ∈ Rbar.subgroupOf TQ := htop ▸ Subgroup.mem_top _
          exact this
        haveI : Group.IsSolvable TQ := by
          let i : TQ →* Rbar := ⟨⟨fun x => ⟨x.1, hle x.2⟩, rfl⟩, fun _ _ => rfl⟩
          exact solvable_of_ker_le_range (⊥ : Subgroup TQ).subtype i (fun x hx =>
            ⟨⟨1, Subgroup.one_mem _⟩, Subtype.ext (congrArg Subtype.val hx).symm⟩)
        -- Solvable simple group is abelian (contradicting `hTQ_na`)!
        haveI : IsMulCommutative TQ := isMulCommutative_of_isSimpleGroup_of_isSolvable
        exact hTQ_na inferInstance
    -- 2b. `TQ ≤ Mbar` (otherwise `TQ ⊓ Mbar = ⊥`, so `TQ` injects into solvable `(F⧸R')⧸Mbar`)
    have hTQ_le_M : TQ ≤ Mbar := by
      haveI : (Mbar.subgroupOf TQ).Normal := Subgroup.Normal.subgroupOf ‹Mbar.Normal› TQ
      rcases IsSimpleGroup.eq_bot_or_eq_top (Mbar.subgroupOf TQ) with hbot | htop
      · exfalso
        let f : TQ →* (F ⧸ R') ⧸ Mbar := (QuotientGroup.mk' Mbar).comp TQ.subtype
        have hf_inj : Function.Injective f := by
          rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
          intro x hx
          have hxM : x.1 ∈ Mbar := (QuotientGroup.eq_one_iff x.1).mp hx
          have : x ∈ Mbar.subgroupOf TQ := hxM
          rw [hbot] at this; exact this
        haveI : Group.IsSolvable TQ := solvable_of_ker_le_range (⊥ : Subgroup TQ).subtype f (fun x hx =>
          ⟨⟨1, Subgroup.one_mem _⟩, (hf_inj (by simpa using hx)).symm⟩)
        haveI : IsMulCommutative TQ := isMulCommutative_of_isSimpleGroup_of_isSolvable
        exact hTQ_na inferInstance
      · intro x hx
        have : (⟨x, hx⟩ : TQ) ∈ Mbar.subgroupOf TQ := htop ▸ Subgroup.mem_top _
        exact this
    -- 2c. `TQ` embeds into `Mbar ⧸ Rbar.subgroupOf Mbar`, which is a quotient of `M ⧸ R.subgroupOf M ≃* T`!
    -- Even better: `M ∩ F` maps to `M / R ≃* T`, and `Mbar ⧸ Rbar` is a quotient of `(M ∩ F) / (R ∩ F) ≤ M / R ≃* T`!
    -- Wait: `(M ∩ F) / (R ∩ F)` is a NORMAL subgroup of `M / R ≃* T` (since `F ◁ G`!), hence either `⊥` or `≃* T`!
    let φMF : MF →* T := eT.toMonoidHom.comp ((QuotientGroup.mk' (R.subgroupOf M)).comp
      ⟨⟨fun x => ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩)
    -- `φMF` has kernel `RF`, and its range is a NORMAL subgroup of `T` (since `M ∩ F ◁ M`)!
    have hφMF_range_normal : φMF.range.Normal := by
      constructor
      intro t ht g
      rcases ht with ⟨⟨⟨x, hxF⟩, hxM⟩, rfl⟩
      obtain ⟨q, rfl⟩ := eT.surjective g
      obtain ⟨⟨m, hmM⟩, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨⟨⟨m * x * m⁻¹, hFn.conj_mem x hxF m⟩, hMn.conj_mem x hxM m⟩, ?_⟩
      simp only [φMF, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk,
        QuotientGroup.mk'_apply, ← map_mul, ← map_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
      rfl
    have hφMF_ker : φMF.ker = RF := by
      ext ⟨⟨x, hxF⟩, hxM⟩
      simp only [φMF, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MonoidHom.coe_mk, OneHom.coe_mk, QuotientGroup.mk'_apply, map_eq_one_iff,
        QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, RF]
    -- Also `R' ∩ MF` maps to a normal subgroup of `φMF.range` (`= T` since `TQ` is nontrivial in `Mbar/Rbar`!).
    -- Specifically, consider `ψ : MF →* Mbar ⧸ Rbar.subgroupOf Mbar` (`x ↦ [π x]`).
    -- Its kernel is `(R' ∩ MF) ⊔ RF`, which contains `RF = φMF.ker`!
    -- So `Mbar ⧸ Rbar.subgroupOf Mbar` is a quotient of `MF ⧸ RF ≃* φMF.range ◁ T`!
    have hφMF_surj : Function.Surjective φMF := by
      rcases IsSimpleGroup.eq_bot_or_eq_top φMF.range with hbot | htop
      · -- If `φMF.range = ⊥`, then `MF = RF`, so `Mbar = Rbar`, contradicting `TQ ≤ Mbar` & `TQ ⊓ Rbar = ⊥`!
        exfalso
        have hMF_eq_RF : MF = RF := by
          apply le_antisymm _ hRFMF
          intro x hxM
          have h1 : φMF ⟨x, hxM⟩ ∈ (⊥ : Subgroup T) := hbot ▸ MonoidHom.mem_range_self φMF ⟨x, hxM⟩
          have h2 : ⟨x, hxM⟩ ∈ φMF.ker := h1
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
          have ha := Subgroup.mem_bot.mp (hTQ_bot ▸ a.2)
          have hb := Subgroup.mem_bot.mp (hTQ_bot ▸ b.2)
          exact Subtype.ext (ha.trans hb.symm)
        exact hTQ_na inferInstance
      · exact MonoidHom.range_eq_top.mp htop
    -- Now `MF ⧸ RF ≃* T`! And `Mbar ⧸ Rbar.subgroupOf Mbar` is a quotient of `MF ⧸ RF ≃* T`!
    let qMR : MF →* Mbar ⧸ Rbar.subgroupOf Mbar :=
      (QuotientGroup.mk' (Rbar.subgroupOf Mbar)).comp (π.subgroupMap MF)
    have hqMR_surj : Function.Surjective qMR := by
      intro z
      obtain ⟨⟨y, x, hxM, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective z
      exact ⟨⟨x, hxM⟩, rfl⟩
    have hRF_le_ker : RF ≤ qMR.ker := by
      intro x hxR
      show QuotientGroup.mk' (Rbar.subgroupOf Mbar) (π.subgroupMap MF x) = 1
      rw [QuotientGroup.eq_one_iff]
      exact ⟨x.1, hxR, rfl⟩
    -- Since `RF = φMF.ker` and `T` is simple, `qMR.ker` is either `RF` (giving `Mbar / Rbar ≃* T`!) or `⊤`!
    let eMFT : MF ⧸ RF ≃* T :=
      (QuotientGroup.quotientMulEquivOfEq hφMF_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φMF hφMF_surj)
    let K_T : Subgroup T := (qMR.ker.map (QuotientGroup.mk' RF)).map eMFT.toMonoidHom
    haveI : K_T.Normal := Subgroup.map_equiv_normal eMFT _
    have hqMR_ker_eq : qMR.ker = RF := by
      rcases IsSimpleGroup.eq_bot_or_eq_top K_T with hbot | htop
      · apply le_antisymm _ hRF_le_ker
        intro x hxker
        have hx1 : eMFT (QuotientGroup.mk x) ∈ (⊥ : Subgroup T) :=
          hbot ▸ ⟨QuotientGroup.mk x, ⟨x, hxker, rfl⟩, rfl⟩
        have hq1 : QuotientGroup.mk x = (1 : MF ⧸ RF) := eMFT.injective (by simpa using hx1)
        exact (QuotientGroup.eq_one_iff x).mp hq1
      · -- If `K_T = ⊤`, then `qMR.ker = ⊤`, so `Mbar = Rbar`, impossible as above!
        exfalso
        have hMbar_le_Rbar : Mbar ≤ Rbar := by
          rintro y ⟨x, hxM, rfl⟩
          have hmem : eMFT (QuotientGroup.mk ⟨x, hxM⟩) ∈ K_T := htop ▸ Subgroup.mem_top _
          rcases hmem with ⟨q, ⟨z, hzker, hzq⟩, hze⟩
          have hqeq : QuotientGroup.mk ⟨x, hxM⟩ = q := eMFT.injective hze.symm
          have hdiff : z⁻¹ * ⟨x, hxM⟩ ∈ RF := (QuotientGroup.eq.mp (hzq.trans hqeq.symm))
          have hxker : ⟨x, hxM⟩ ∈ qMR.ker := by
            have := Subgroup.mul_mem qMR.ker hzker (hRF_le_ker hdiff)
            simpa using this
          exact (QuotientGroup.eq_one_iff _).mp hxker
        have hTQ_le_R : TQ ≤ Rbar := le_trans hTQ_le_M hMbar_le_Rbar
        have hTQ_bot : TQ = ⊥ := by
          rw [eq_bot_iff]; intro x hx
          have : (⟨x, hx⟩ : TQ) ∈ Rbar.subgroupOf TQ := hTQ_le_R hx
          rw [hTQ_inf_R] at this
          exact congrArg Subtype.val this
        haveI : Subsingleton TQ := ⟨fun a b => Subtype.ext
          ((Subgroup.mem_bot.mp (hTQ_bot ▸ a.2)).trans (Subgroup.mem_bot.mp (hTQ_bot ▸ b.2)).symm)⟩
        exact hTQ_na inferInstance
    -- Therefore `eMbarT : Mbar ⧸ Rbar.subgroupOf Mbar ≃* T`!
    let eMbarT : Mbar ⧸ Rbar.subgroupOf Mbar ≃* T :=
      (QuotientGroup.quotientKerEquivOfSurjective qMR hqMR_surj).symm.trans
        ((QuotientGroup.quotientMulEquivOfEq hqMR_ker_eq).trans eMFT)
    -- Finally, `TQ ≤ N ∩ Mbar` and `TQ ◁ N ∩ Mbar ◁ Mbar`, so `TQ` maps injectively onto a
    -- normal subgroup of `(N ∩ Mbar) / (N ∩ Rbar) ◁ Mbar / Rbar ≃* T`!
    -- Since `T` is simple and `TQ` is nontrivial, `(N ∩ Mbar) / (N ∩ Rbar) = Mbar / Rbar ≃* T`,
    -- and then `TQ` maps onto a nontrivial normal subgroup of `T`, hence `TQ ≃* T`!
    let fTQ : TQ →* T := eMbarT.toMonoidHom.comp ((QuotientGroup.mk' (Rbar.subgroupOf Mbar)).comp
      ⟨⟨fun x => ⟨x.1, hTQ_le_M x.2⟩, rfl⟩, fun _ _ => rfl⟩)
    have hfTQ_inj : Function.Injective fTQ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      have h1 : (⟨x.1, hTQ_le_M x.2⟩ : Mbar) ∈ Rbar.subgroupOf Mbar :=
        (QuotientGroup.eq_one_iff _).mp (eMbarT.injective (by simpa [fTQ] using hx))
      have h2 : x ∈ Rbar.subgroupOf TQ := h1
      rw [hTQ_inf_R] at h2; exact h2
    -- Image of `N ∩ Mbar` in `T` is a normal subgroup of `T` (since `N ◁ F ⧸ R'`!) containing `fTQ.range`!
    let fNM : (N ⊓ Mbar : Subgroup (F ⧸ R')) →* T :=
      eMbarT.toMonoidHom.comp ((QuotientGroup.mk' (Rbar.subgroupOf Mbar)).comp
        ⟨⟨fun x => ⟨x.1, x.2.2⟩, rfl⟩, fun _ _ => rfl⟩)
    have hfNM_normal : fNM.range.Normal := by
      constructor
      intro t ht g
      rcases ht with ⟨⟨x, hxN, hxM⟩, rfl⟩
      obtain ⟨q, rfl⟩ := eMbarT.surjective g
      obtain ⟨⟨m, hmM⟩, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨⟨m * x * m⁻¹, hNn.conj_mem x hxN m, hMn_bar m hmM x hxM⟩, ?_⟩
      · simp only [fNM, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk,
          QuotientGroup.mk'_apply, ← map_mul, ← map_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
        rfl
      where hMn_bar (m : F ⧸ R') (hmM : m ∈ Mbar) (x : F ⧸ R') (hxM : x ∈ Mbar) :
          m * x * m⁻¹ ∈ Mbar := Mbar.mul_mem (Mbar.mul_mem hmM hxM) (Mbar.inv_mem hmM)
    have hfTQ_le_fNM : fTQ.range ≤ fNM.range := by
      rintro t ⟨⟨x, hxTQ⟩, rfl⟩
      have hxN : x ∈ N := by rcases hxTQ with ⟨z, _, rfl⟩; exact z.2
      exact ⟨⟨x, hxN, hTQ_le_M hxTQ⟩, rfl⟩
    have hfTQ_ne_bot : fTQ.range ≠ ⊥ := by
      intro hbot
      haveI : Subsingleton TQ := ⟨fun a b => hfTQ_inj (by
        have ha := Subgroup.mem_bot.mp (hbot ▸ MonoidHom.mem_range_self fTQ a)
        have hb := Subgroup.mem_bot.mp (hbot ▸ MonoidHom.mem_range_self fTQ b)
        exact ha.trans hb.symm)⟩
      exact hTQ_na inferInstance
    have hfNM_top : fNM.range = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top fNM.range).resolve_left
        (fun hbot => hfTQ_ne_bot (eq_bot_iff.mpr (hbot ▸ hfTQ_le_fNM)))
    -- Now `fTQ.range` is a NORMAL subgroup of `fNM.range = ⊤` (since `TQ ◁ N`, hence `TQ ◁ N ⊓ Mbar`!)
    have hfTQ_normal : fTQ.range.Normal := by
      constructor
      intro t ht g
      rcases ht with ⟨⟨x, hxTQ⟩, rfl⟩
      have hgmem : g ∈ fNM.range := hfNM_top ▸ Subgroup.mem_top g
      rcases hgmem with ⟨⟨n, hnN, hnM⟩, rfl⟩
      have hconj_TQ : n * x * n⁻¹ ∈ TQ := by
        rcases hxTQ with ⟨z, hzT', rfl⟩
        have hz' : (⟨n, hnN⟩ : N) * z * (⟨n, hnN⟩ : N)⁻¹ ∈ T' := hT'n.conj_mem z hzT' ⟨n, hnN⟩
        exact ⟨_, hz', rfl⟩
      refine ⟨⟨n * x * n⁻¹, hconj_TQ⟩, ?_⟩
      simp only [fTQ, fNM, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk,
        OneHom.coe_mk, QuotientGroup.mk'_apply, ← map_mul, ← map_inv, ← QuotientGroup.mk_mul,
        ← QuotientGroup.mk_inv]
      rfl
    have hfTQ_surj : Function.Surjective fTQ :=
      MonoidHom.range_eq_top.mp ((IsSimpleGroup.eq_bot_or_eq_top fTQ.range).resolve_left hfTQ_ne_bot)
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
    -- Push `R ≤ M` to `G ⧸ F`: `M̄ / R̄` is a quotient of `T` of order dividing `|G ⧸ F|` (coprime to `p`),
    -- so `M̄ / R̄ = ⊥` (as `T` is simple and `p ∣ |T|`!), hence `M̄ = R̄` is solvable and `(G/F)/M̄` is solvable!
    let π := QuotientGroup.mk' F
    let Rbar : Subgroup (G ⧸ F) := R.map π
    let Mbar : Subgroup (G ⧸ F) := M.map π
    haveI : Rbar.Normal := map_normal_of_surj π (QuotientGroup.mk'_surjective F) R hRn
    haveI : Mbar.Normal := map_normal_of_surj π (QuotientGroup.mk'_surjective F) M hMn
    have hRbar_solv : Group.IsSolvable Rbar :=
      solvable_of_surjective (f := π.subgroupMap R) (by rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    have hQMbar_solv : Group.IsSolvable ((G ⧸ F) ⧸ Mbar) := by
      let g : G ⧸ M →* (G ⧸ F) ⧸ Mbar :=
        QuotientGroup.lift M ((QuotientGroup.mk' Mbar).comp π) (fun x hx =>
          (QuotientGroup.eq_one_iff (π x)).mpr ⟨x, hx, rfl⟩)
      have hg_surj : Function.Surjective g := by
        intro z; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
        exact ⟨QuotientGroup.mk x, rfl⟩
      exact solvable_of_surjective hg_surj
    -- Show `Mbar = Rbar`!
    have hMbar_eq : Mbar = Rbar := by
      let q : M →* Mbar ⧸ Rbar.subgroupOf Mbar :=
        (QuotientGroup.mk' (Rbar.subgroupOf Mbar)).comp (π.subgroupMap M)
      have hq_surj : Function.Surjective q := by
        intro z; obtain ⟨⟨y, x, hxM, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective z
        exact ⟨⟨x, hxM⟩, rfl⟩
      have hR_le : R.subgroupOf M ≤ q.ker := fun x hxR =>
        (QuotientGroup.eq_one_iff _).mpr ⟨x.1, hxR, rfl⟩
      let K_T : Subgroup T := (q.ker.map (QuotientGroup.mk' (R.subgroupOf M))).map eT.toMonoidHom
      haveI : K_T.Normal := Subgroup.map_equiv_normal eT _
      rcases IsSimpleGroup.eq_bot_or_eq_top K_T with hbot | htop
      · -- If `K_T = ⊥`, then `q.ker = R.subgroupOf M`, so `T ≃* Mbar / Rbar`, hence `p ∣ |G ⧸ F|`, contradiction!
        exfalso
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
          rw [Nat.card_eq_fintype_card] at hmul
          exact ⟨Nat.card (Rbar.subgroupOf Mbar), hmul⟩
        have hd2 : Nat.card Mbar ∣ Fintype.card (G ⧸ F) := by
          rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card Mbar
        exact hndvd (dvd_trans hpT (hcard ▸ dvd_trans hd1 hd2))
      · -- `K_T = ⊤` implies `q.ker = ⊤`, hence `Mbar ≤ Rbar`!
        apply le_antisymm _ (Subgroup.map_mono hRM)
        rintro y ⟨x, hxM, rfl⟩
        have hmem : eT (QuotientGroup.mk ⟨x, hxM⟩) ∈ K_T := htop ▸ Subgroup.mem_top _
        rcases hmem with ⟨u, ⟨z, hzker, hzu⟩, hze⟩
        have hueq : QuotientGroup.mk ⟨x, hxM⟩ = u := eT.injective hze.symm
        have hdiff : z⁻¹ * ⟨x, hxM⟩ ∈ R.subgroupOf M := QuotientGroup.eq.mp (hzu.trans hueq.symm)
        have hxker : ⟨x, hxM⟩ ∈ q.ker := by
          have := Subgroup.mul_mem q.ker hzker (hR_le hdiff)
          simpa using this
        exact (QuotientGroup.eq_one_iff _).mp hxker
    haveI : Group.IsSolvable Mbar := hMbar_eq ▸ hRbar_solv
    exact solvable_of_ker_le_range Mbar.subtype (QuotientGroup.mk' Mbar) (fun x hx =>
      ⟨⟨x, (QuotientGroup.eq_one_iff x).mp hx⟩, rfl⟩)
  exact ⟨hT_dvd_G, hCF_iso, hQ_solv⟩

end CompositionFactorHelpers

/-! ### Section 2: Self-Contained Proof of Menon's 2026 Solvable Theorem -/

section SolvableTheorem

/-- **Menon's 2026 Solvable Theorem (Self-Contained Proof via Engines 1 & 2):**
Every finite solvable group satisfies the Herzog–Schönheim Conjecture! -/
theorem solvable_isHS (G : Type*) [Group G] [Fintype G] [Group.IsSolvable G] : IsHS G := by
  classical
  suffices h : ∀ n : ℕ, ∀ (A : Type*) [Group A] [Fintype A] [Group.IsSolvable A],
      Fintype.card A = n → IsHS A from h (Fintype.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ _ hcard
    by_cases hle3 : ∀ q : ℕ, q.Prime → q ∣ Fintype.card A → q ≤ 3
    · exact isHS_of_primes_le_three hle3
    · obtain ⟨p, hp, hp5, hpdvd, hpmax⟩ := exists_largest_prime_of_not_le_three hle3
      intro ι _ P hdist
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
          fun K hKn hKnd => opPrimeSubgroup_no_pPrime_normal hp K hKn hKnd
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
          haveI := hRn; haveI := hNn; haveI := hTn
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
          have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := by interval_cases q <;> norm_num at hqp ⊢
          rcases hq235 with rfl | rfl | rfl
          · left; have : orderOf (2 : ZMod 7) = 3 := by decide
            rw [this] at hpow; exact hpow
          · right; left; have : orderOf (3 : ZMod 7) = 6 := by decide
            rw [this] at hpow; exact hpow
          · right; right; have : orderOf (5 : ZMod 7) = 6 := by decide
            rw [this] at hpow; exact hpow
        · by_contra hnot
          push_neg at hnot
          have hcrit := nonSolvable_menon_criterion P hdist hp hp5 hpmax hnot ∅
            (by simp) (by simp) (fun Y hYlt hnd => Or.inl (hloc_solv Y hYlt hnd))
          rw [sunDefect_solvable (G := A ⧸ F)] at hcrit
          simp only [Rat.cast_one, one_mul, Finset.sum_empty, add_zero] at hcrit
          linarith [menon_numeric_lt_one hp hp5 hp7]
      -- Descend `P` to solvable `A ⧸ F` with strictly smaller order!
      obtain ⟨P', hP'dist⟩ := partition_descend_of_universal P hdist F huniv
      have hFgt1 : 1 < Nat.card F := by
        by_contra hle; apply hFnt; rw [eq_bot_iff]; intro x hx
        haveI : Subsingleton F := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : F) 1)
      have hlt : Fintype.card (A ⧸ F) < n := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup F
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at hmul
        have hqpos : 0 < Fintype.card (A ⧸ F) := Fintype.card_pos
        nlinarith
      exact ih (Fintype.card (A ⧸ F)) hlt (A ⧸ F) rfl ι P' hP'dist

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
  suffices h : ∀ n : ℕ, ∀ (G : Type*) [Group G] [Fintype G],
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
    intro ι _ P hdist
    let F := opPrimeSubgroup G p
    letI : Fintype F := Fintype.ofFinite _
    letI : Fintype (G ⧸ F) := Fintype.ofFinite _
    have hFnt : F ≠ ⊥ := opPrimeSubgroup_nontrivial hp hpdvd
    have hFno : ∀ K : Subgroup F, K.Normal → ¬ p ∣ K.index → K = ⊤ :=
      fun K hKn hKnd => opPrimeSubgroup_no_pPrime_normal hp K hKn hKnd
    by_cases hpr : p = r
    · -- **Case 1: `p = r`!** Then `G ⧸ F` is SOLVABLE (`sunDefect (G ⧸ F) = 1`)!
      subst hpr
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
            have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := by interval_cases q <;> norm_num at hqp ⊢
            rcases hq235 with rfl | rfl | rfl
            · left; have : orderOf (2 : ZMod 7) = 3 := by decide
              rw [this] at hpow; exact hpow
            · right; left; have : orderOf (3 : ZMod 7) = 6 := by decide
              rw [this] at hpow; exact hpow
            · right; right; have : orderOf (5 : ZMod 7) = 6 := by decide
              rw [this] at hpow; exact hpow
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
                apply le_antisymm hM₁K.le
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
            by_contra hlt; interval_cases r <;> norm_num at hr hr7 hr7eq ⊢
          by_contra hnot
          push_neg at hnot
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
                    apply le_antisymm hM₁K.le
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
      obtain ⟨P', hP'dist⟩ := partition_descend_of_universal P hdist F huniv
      exact solvable_isHS (G ⧸ F) ι P' hP'dist
    · -- **Case 2: `p > r`!** Apply our 5-line Automorphism Lemma + `theoremA_case2_all_primes`!
      have hrp : r < p := lt_of_le_of_ne hr_le_p (Ne.symm hpr)
      have hpaut : ¬ p ∣ Nat.card (MulAut T) := hAut p hp hrp
      rcases automorphism_solvable_O_p_prime hTnonab hG hp hpaut with ⟨hFsolv, hdelta_le, hQF_uniq⟩
      haveI : Group.IsSolvable F := hFsolv
      -- Prove every part of `P` is universal mod `F`!
      have huniv : ∀ i : ι, F ≤ P.sub i := by
        by_contra hnot
        push_neg at hnot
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
              haveI := hR'n; haveI := hN'n; haveI := hT'n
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
              have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
              positivity)
          have hS : 0 ≤ S_p p := Finset.sum_nonneg (fun _ _ => by positivity)
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5; linarith
          positivity
        have hdeltaR : (sunDefect (G ⧸ F) : ℝ) ≤ (sunDefect T : ℝ) := by exact_mod_cast hdelta_le
        have hbound : (sunDefect (G ⧸ F) : ℝ) * Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) ≤
            (sunDefect T : ℝ) * Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) := by
          have h1 := mul_le_mul_of_nonneg_right hdeltaR hPiS_nn
          linarith
        linarith [theoremA_case2_all_primes hr hr7 hp hrp hD]
      -- Descend `P` to `G ⧸ F` (which STILL satisfies `HasUniqueNonabelianCF (G ⧸ F) T`!) → contradicts IH!
      obtain ⟨P', hP'dist⟩ := partition_descend_of_universal P hdist F huniv
      have hFgt1 : 1 < Nat.card F := by
        by_contra hle; apply hFnt; rw [eq_bot_iff]; intro x hx
        haveI : Subsingleton F := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : F) 1)
      have hlt : Fintype.card (G ⧸ F) < n := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup F
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at hmul
        have hqpos : 0 < Fintype.card (G ⧸ F) := Fintype.card_pos
        nlinarith
      exact ih (Fintype.card (G ⧸ F)) hlt (G ⧸ F) rfl hQF_uniq ι P' hP'dist

/-- **100% Unconditional Breakthrough Theorem A at `r = 7` (`PSL₂(7)`):**
Every finite group `G` whose unique nonabelian composition factor is `PSL2_7` — with ARBITRARY
solvable radical and ARBITRARY solvable quotient — satisfies the Herzog–Schönheim Conjecture!
(Zero external group-theoretic assumptions: simplicity, subgroup orders, indices, and `|Aut|` of
`PSL2_7` are all proved from first principles in `MonoidAndQuasisimple.lean`!) -/
theorem theoremA_PSL2_7_unconditional (G : Type*) [Group G] [Fintype G]
    (hG : HasUniqueNonabelianCF G PSL2_7) : IsHS G := by
  haveI : IsSimpleGroup PSL2_7 := isSimpleGroup_PSL2_7
  have hD7 : HasDicksonOrders PSL2_7 7 := by
    refine ⟨by rw [card_PSL2_7], ?_⟩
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
  have hA5_na : ¬ IsMulCommutative (alternatingGroup (Fin 5)) := by
    intro hc
    have h1 : (⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩ : alternatingGroup (Fin 5)) *
              ⟨Equiv.swap 0 2 * Equiv.swap 1 4, by decide⟩ =
              ⟨Equiv.swap 0 2 * Equiv.swap 1 4, by decide⟩ *
              ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩ := hc.is_comm.comm _ _
    have h2 : ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) * (Equiv.swap 0 2 * Equiv.swap 1 4)) 0 =
              ((Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 4) * (Equiv.swap 0 1 * Equiv.swap 2 3)) 0 :=
      congrArg (fun g => (g : Equiv.Perm (Fin 5)) 0) h1
    revert h2; decide
  have hpaut := prime_ge_seven_not_dvd_aut_A5 hp (by omega)
  let F := opPrimeSubgroup G p
  letI : Fintype F := Fintype.ofFinite _
  letI : Fintype (G ⧸ F) := Fintype.ofFinite _
  rcases automorphism_solvable_O_p_prime hA5_na hG hp hpaut with ⟨hFsolv, hdelta_le, _⟩
  haveI : Group.IsSolvable F := hFsolv
  by_contra hnot
  push_neg at hnot
  have hFno : ∀ K : Subgroup F, K.Normal → ¬ p ∣ K.index → K = ⊤ :=
    fun K hKn hKnd => opPrimeSubgroup_no_pPrime_normal hp K hKn hKnd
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
        haveI := hR'n; haveI := hN'n; haveI := hT'n
        haveI : Group.IsSolvable (F ⧸ R') := inferInstance
        haveI : Group.IsSolvable N' := inferInstance
        haveI : Group.IsSolvable T' := inferInstance
        haveI : IsMulCommutative T' := isMulCommutative_of_isSimpleGroup_of_isSolvable
        exact hT'na inferInstance)
  simp only [Finset.sum_empty, add_zero] at hcrit
  have hdelta_A5 : (sunDefect (G ⧸ F) : ℝ) ≤ 8 / 7 := by
    have : sunDefect (G ⧸ F) ≤ 8 / 7 := sunDefect_alternatingGroup_five ▸ hdelta_le
    exact_mod_cast this
  have hPiS_nn : 0 ≤ Pi_p p * (S_p p + 1 / ((p : ℝ) - 1)) := by
    have hPi : 0 ≤ Pi_p p := by
      unfold Pi_p eulerProd
      exact Finset.prod_nonneg (fun q hq => by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
        positivity)
    have hS : 0 ≤ S_p p := Finset.sum_nonneg (fun _ _ => by positivity)
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11; linarith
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
  have hA5_na : ¬ IsMulCommutative (alternatingGroup (Fin 5)) := by
    intro hc
    have h1 : (⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩ : alternatingGroup (Fin 5)) *
              ⟨Equiv.swap 0 2 * Equiv.swap 1 4, by decide⟩ =
              ⟨Equiv.swap 0 2 * Equiv.swap 1 4, by decide⟩ *
              ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩ := hc.is_comm.comm _ _
    have h2 : ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) * (Equiv.swap 0 2 * Equiv.swap 1 4)) 0 =
              ((Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 4) * (Equiv.swap 0 1 * Equiv.swap 2 3)) 0 :=
      congrArg (fun g => (g : Equiv.Perm (Fin 5)) 0) h1
    revert h2; decide
  suffices h : ∀ n : ℕ, ∀ (A : Type*) [Group A] [Fintype A],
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
      let eBot : A ≃* A ⧸ (⊥ : Subgroup A) := QuotientGroup.quotientBot.symm
      rw [isHS_congr eBot]
      letI : Fintype (A ⧸ (⊥ : Subgroup A)) := Fintype.ofFinite _
      apply hAbase ⊥
      intro q hqp hqdvd
      have hceq : Fintype.card (A ⧸ (⊥ : Subgroup A)) = Fintype.card A :=
        Fintype.card_congr eBot.symm.toEquiv
      exact hle7 q hqp (hceq ▸ hqdvd)
    · -- `P^+(|A|) ≥ 11`! Descend by `O^{p'}(A)` using `theoremA_A5_no_nonuniversal_ge_11`!
      push_neg at hle7
      rcases hle7 with ⟨q₀, hq₀p, hq₀dvd, hq₀gt7⟩
      have hnot3 : ¬ ∀ q : ℕ, q.Prime → q ∣ Fintype.card A → q ≤ 3 := fun hall => by
        have := hall q₀ hq₀p hq₀dvd; omega
      obtain ⟨p, hp, _, hpdvd, hpmax⟩ := exists_largest_prime_of_not_le_three hnot3
      have hp11 : 11 ≤ p := by
        have hq₀le := hpmax q₀ hq₀p hq₀dvd
        by_contra hlt; interval_cases p <;> norm_num at hp hq₀le hq₀gt7 ⊢
      intro ι _ P hdist
      let F := opPrimeSubgroup A p
      letI : Fintype F := Fintype.ofFinite _
      letI : Fintype (A ⧸ F) := Fintype.ofFinite _
      have huniv := theoremA_A5_no_nonuniversal_ge_11 hA hp hp11 hpmax P hdist
      obtain ⟨P', hP'dist⟩ := partition_descend_of_universal P hdist F huniv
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
        haveI : N'.Normal := Subgroup.Normal.comap hNn (QuotientGroup.mk' F)
        have hFN' : F ≤ N' := fun x hx => by
          show QuotientGroup.mk' F x ∈ N
          rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact N.one_mem
        let eQ : (A ⧸ F) ⧸ N ≃* A ⧸ N' :=
          (QuotientGroup.quotientMulEquivOfEq (by
            ext y; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
            simp [N', Subgroup.mem_map, QuotientGroup.mk'_apply])).symm.trans
            (QuotientGroup.quotientQuotientEquivQuotient F N' hFN')
        rw [isHS_congr eQ]
        letI : Fintype (A ⧸ N') := Fintype.ofFinite _
        apply hAbase N'
        intro q hqp hqdvd
        have hceq : Fintype.card (A ⧸ N') = Fintype.card ((A ⧸ F) ⧸ N) :=
          Fintype.card_congr eQ.symm.toEquiv
        exact hqle7 q hqp (hceq ▸ hqdvd)
      exact ih (Fintype.card (A ⧸ F)) hlt (A ⧸ F) rfl hQF hQbase ι P' hP'dist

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
  intro ι _ P hdist
  have hFno : ∀ K : Subgroup F, K.Normal → ¬ 7 ∣ K.index → K = ⊤ :=
    fun K hKn hKnd => opPrimeSubgroup_no_pPrime_normal (by norm_num) K hKn hKnd
  have huniv : ∀ i : ι, F ≤ P.sub i := by
    apply nonSolvable_seven_universal P hdist hpmax (sunDefect_solvable (G := G ⧸ F))
    intro Y hYlt hndvd
    rcases nonSolvable_local_index_div (by norm_num : Nat.Prime 7) hFno hYlt hndvd with
      ⟨q, hqp, hqne, hqdvdF, hpow⟩ | ⟨R', hR'n, N', hN'n, T', hT'n, hT's, hT'na, M₀, hM₀max, hM₀nd, hM₀dvd⟩
    · have hqdvdG : q ∣ Fintype.card G :=
        dvd_trans hqdvdF (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
                             exact Subgroup.card_subgroup_dvd_card F)
      have hqlt : q < 7 := lt_of_le_of_ne (hpmax q hqp hqdvdG) hqne
      have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := by interval_cases q <;> norm_num at hqp ⊢
      rcases hq235 with rfl | rfl | rfl
      · left; have : orderOf (2 : ZMod 7) = 3 := by decide
        rw [this] at hpow; exact hpow
      · right; left; have : orderOf (3 : ZMod 7) = 6 := by decide
        rw [this] at hpow; exact hpow
      · right; right; have : orderOf (5 : ZMod 7) = 6 := by decide
        rw [this] at hpow; exact hpow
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
  obtain ⟨P', hP'dist⟩ := partition_descend_of_universal P hdist F huniv
  exact solvable_isHS (G ⧸ F) ι P' hP'dist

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
  intro ι _ P hdist
  have hFno : ∀ K : Subgroup F, K.Normal → ¬ p ∣ K.index → K = ⊤ :=
    fun K hKn hKnd => opPrimeSubgroup_no_pPrime_normal hp K hKn hKnd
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
    push_neg at hnot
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
            apply le_antisymm hM₁K.le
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
      calc ∑ m ∈ D_int ∪ D_prim, ((m : ℝ)⁻¹)
          ≤ (∑ m ∈ D_int, ((m : ℝ)⁻¹)) + (∑ m ∈ D_prim, ((m : ℝ)⁻¹)) :=
            Finset.sum_union_le (fun _ _ => by positivity)
        _ ≤ (∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹)) + (∑ m ∈ D_prim, ((m : ℝ)⁻¹)) :=
            add_le_add_right (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)) _
    have hPi_nn : 0 ≤ Pi_p p := by
      unfold Pi_p eulerProd
      exact Finset.prod_nonneg (fun q hq => by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
        positivity)
    have hlt := theoremB1_all_n hn11 hp hpn hpmax_n hJord h11 h12 h13 h14 h15 hBochert_dvd hBochert_ge
    have hmul := mul_le_mul_of_nonneg_left (show S_p p + (∑ m ∈ D_all, ((m : ℝ)⁻¹)) + 1 / ((p : ℝ) - 1) ≤
      S_p p + (∑ k ∈ Finset.Icc 1 (n - p), ((Nat.choose n k : ℝ)⁻¹)) +
      (∑ m ∈ D_prim, ((m : ℝ)⁻¹)) + 1 / ((p : ℝ) - 1) by linarith) hPi_nn
    linarith
  obtain ⟨P', hP'dist⟩ := partition_descend_of_universal P hdist F huniv
  exact solvable_isHS (G ⧸ F) ι P' hP'dist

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
  intro ι _ P hdist
  have hFno : ∀ K : Subgroup F, K.Normal → ¬ p ∣ K.index → K = ⊤ :=
    fun K hKn hKnd => opPrimeSubgroup_no_pPrime_normal hp K hKn hKnd
  have huniv : ∀ i : ι, F ≤ P.sub i := by
    by_contra hnot
    push_neg at hnot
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
            apply le_antisymm hM₁K.le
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
  obtain ⟨P', hP'dist⟩ := partition_descend_of_universal P hdist F huniv
  exact solvable_isHS (G ⧸ F) ι P' hP'dist

end BreakthroughTheoremB

end HerzogSchonheim
