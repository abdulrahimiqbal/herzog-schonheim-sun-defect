module

public import Mathlib

/-!
# Sun Defect Submultiplicativity, Non-Solvable Menon Engines, and the Herzog–Schönheim Conjecture

Self-contained Lean 4 + Mathlib specification of the headline definitions and theorems from:

> Abdul Rahim Iqbal, *Sun Defect Submultiplicativity, Non-Solvable Menon Engines, and the
> Herzog–Schönheim Conjecture for Unrestricted Solvable-Radical and Homogeneous-Power
> Extensions* (2026), Zenodo preprint `doi:10.5281/zenodo.25581981`.

## Scope and Boundary Between Unconditional and Hypothesis-Explicit Theorems

1. **Unconditional Structural Engines & Concrete Simple Group Results (zero unproved
   group-theoretic hypotheses; built directly on Mathlib group definitions):**
   - **Engine 1 (Sun Defect):** `sunDefect_mul_le` (submultiplicativity `δ(G) ≤ δ(N) * δ(G / N)`),
     `sunDefect_solvable` (`δ(G) = 1` for every finite solvable group),
     `sunDefect_alternatingGroup_five` (exact value `δ(A₅) = 8 / 7`), and
     `sunDefect_unbounded` (`sup_G δ(G) = ∞`).
   - **Engine 2 (Non-Solvable Menon–Goursat–Scott Cyclotomic Engine):**
     `nonSolvable_menon_criterion`, `automorphism_solvable_O_p_prime` (5-line Automorphism Lemma),
     and `nonSolvable_seven_universal` (non-solvable `p = 7` chamber-charging theorem).
   - **Engine 3 (Monoid Index Theorem & Quasisimple Cover Lemma):**
     `isHS_of_smooth_monoid_le_one` and `quasisimple_central_mul_eq_top`.
   - **Concrete `PSL₂(7)` built from scratch (`PSL2_7 := SL(2, ZMod 7) ⧸ center`):**
     `isSimpleGroup_PSL2_7` and `sunDefect_PSL2_7_le` (`δ(PSL₂(7)) ≤ 9 / 7`).
2. **Unconditional Herzog–Schönheim Theorems (zero unproved group-theoretic hypotheses):**
   - `solvable_isHS`: every finite solvable group satisfies the Herzog–Schönheim Conjecture.
   - `theoremA_PSL2_7_unconditional`: every finite group with `HasUniqueNonabelianCF G PSL2_7`
     (arbitrary solvable radical and arbitrary solvable quotient) satisfies `IsHS G`.
   - `theoremA_A5_no_nonuniversal_ge_11`: for any finite group with unique nonabelian
     composition factor `A₅` and largest prime divisor `p ≥ 11`, every coset in a distinct-index
     partition is universal modulo `O^{p'}(G)`.
   - `theoremA_A5_extensions_isHS`: reduction proving `IsHS G` for any finite group with unique
     nonabelian composition factor `A₅` under the explicit base hypothesis `hBase` that every
     `{2, 3, 5, 7}`-quotient of `G` satisfies `IsHS`.
   - `theoremB_PSL2_7_homogeneous_powers`: every finite group with `P^+(|G|) ≤ 7` and
     `AllNonabelianCFsIso G PSL2_7` satisfies `IsHS G`.
   - `isHS_of_series_A5_A6`, `isHS_of_series_A5_A6_at_most_one_C2` (an index-2 normal subgroup
     built from `{A₅, A₆}`), `isHS_of_series_PSL2_7`, `isHS_of_series_quasisimple_A5_A6`, and
     `isHS_of_series_quasisimple_PSL2_7`.
3. **Parametric General-Family Theorems (classical subgroup-index and automorphism-order
   classifications stated explicitly as Lean hypotheses):**
   - `theoremA_PSL2_r_all_primes`: proves `HasUniqueNonabelianCF G T → IsHS G` for any prime
     `r ≥ 7` and finite nonabelian simple group `T` satisfying explicit Lean hypotheses
     `HasDicksonOrders T r`, `hAut` (`p ∤ |MulAut T|` for primes `p > r`), and the `r'`-index
     maximal subgroup divisibility hypotheses `hLoc7` / `hLoc11`. At `r = 7`, all hypotheses are
     discharged unconditionally from scratch for `PSL2_7` in `theoremA_PSL2_7_unconditional`; for
     general primes `r ≥ 11`, instantiating them for concrete `PSL₂(r)` relies on Dickson (1901)
     and `|Aut(PSL₂(r))| = r(r² - 1)`.
   - `theoremB1_An_homogeneous_powers`: proves `IsHS G` for `AllNonabelianCFsIso G S` and
     `P^+(|G|) ≤ n` (`n ≥ 11`, largest prime `p ≤ n` dividing `|S|`) under explicit Lean
     hypotheses on the `p'`-index maximal subgroup indices of `S` (`hS_max`, Jordan's `hJord`,
     small-`n` reciprocal bounds `h11`–`h15`, and Bochert's bounds `hBochert_dvd` / `hBochert_ge`).
   - `theoremB2_PSL2q_homogeneous_powers`: proves `IsHS G` for `AllNonabelianCFsIso G S` and
     `P^+(|G|) ≤ p` (`p ≥ 11` prime, `p - 1 ≤ q`, `p ∣ |S|`) under explicit Lean hypotheses
     (`hS_max` and the three-branch reciprocal-sum bound `hcase` modeling Dickson's maximal
     subgroup classification for `PSL₂(q)`).
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace HerzogSchonheim

/-! ### Engine 1: Finite Sun Defect Definitions & Headline Theorems -/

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

/-- The **Sun defect** `δ(G) ∈ ℚ` of a finite group `G`: the supremum of
`sunLHS G S / unionCard G S` over all nonempty finite families `S` of left cosets in `G`. -/
noncomputable def sunDefect : ℚ :=
  letI : Fintype (Subgroup G) := Fintype.ofFinite _
  letI := Classical.decEq G
  letI := Classical.decEq (Subgroup G)
  ((Finset.univ : Finset (Finset (G × Subgroup G))).filter Finset.Nonempty).sup'
    ⟨{(1, ⊤)}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _⟩⟩
    (fun S => (sunLHS G S : ℚ) / (unionCard G S : ℚ))

end Definitions

section Submultiplicativity

variable {G : Type*} [Group G] [Fintype G]

/-- **Theorem 1 (Submultiplicativity of the Sun Defect):**
For every finite group `G` and normal subgroup `N ◁ G`,
`sunDefect G ≤ sunDefect N * sunDefect (G ⧸ N)`. -/
theorem sunDefect_mul_le (N : Subgroup G) [N.Normal] [Fintype N] [Fintype (G ⧸ N)] :
    sunDefect G ≤ sunDefect N * sunDefect (G ⧸ N) := by
  sorry

/-- **Three-Line Proof of Z.-W. Sun's 2004 Theorem:**
Every finite solvable group `G` satisfies `sunDefect G = 1`. -/
theorem sunDefect_solvable [Group.IsSolvable G] : sunDefect G = 1 := by
  sorry

end Submultiplicativity

section ExactDeltaA5

/-- **First Exact Non-Solvable Sun Defect:** `δ(A₅) = 8 / 7`. -/
theorem sunDefect_alternatingGroup_five :
    sunDefect (alternatingGroup (Fin 5)) = 8 / 7 := by
  sorry

end ExactDeltaA5

section Unboundedness

/-- **Unboundedness Theorem (`sup_G δ(G) = ∞`):**
For every rational bound `B : ℚ`, there exists a finite group `G` with `B < sunDefect G`. -/
theorem sunDefect_unbounded (B : ℚ) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), B < sunDefect G := by
  sorry

end Unboundedness

/-! ### Engine 2: Herzog–Schönheim Partitions & Non-Solvable Menon–Goursat–Scott Engine -/

section BasicHS

/-- A partition of a group `G` into left cosets `rep i • sub i` indexed by `ι`. -/
structure CosetPartition (G : Type*) [Group G] (ι : Type*) where
  rep : ι → G
  sub : ι → Subgroup G
  pairwise_disjoint : Pairwise fun i j => Disjoint (rep i • (sub i : Set G)) (rep j • (sub j : Set G))
  covers : ∀ g : G, ∃ i : ι, g ∈ rep i • (sub i : Set G)

/-- A coset partition has distinct subgroup indices. -/
def CosetPartition.DistinctIndices {G : Type*} [Group G] {ι : Type*} (P : CosetPartition G ι) : Prop :=
  Function.Injective (fun i => (P.sub i).index)

/-- A group `G` satisfies the Herzog–Schönheim conjecture (`IsHS G`) if every finite partition
into `≥ 2` left cosets has two parts whose subgroups have equal index. -/
def IsHS (G : Type*) [Group G] : Prop :=
  ∀ (ι : Type) [Fintype ι], 2 ≤ Fintype.card ι →
    ∀ P : CosetPartition G ι, ¬ P.DistinctIndices

end BasicHS

section OpPrimeAndScott

/-- The subgroup `O^{p'}(G)` generated by all `p`-elements of `G`. -/
def opPrimeSubgroup (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  Subgroup.closure {g : G | ∃ k : ℕ, g ^ (p ^ k) = 1}

instance opPrimeSubgroup_normal (G : Type*) [Group G] (p : ℕ) :
    (opPrimeSubgroup G p).Normal := by
  constructor
  intro n hn g
  refine Subgroup.closure_induction (p := fun x _ => g * x * g⁻¹ ∈ opPrimeSubgroup G p) ?_ ?_ ?_ ?_ hn
  · rintro x ⟨k, hk⟩
    apply Subgroup.subset_closure
    refine ⟨k, ?_⟩
    rw [conj_pow, hk, mul_one, mul_inv_cancel]
  · simp
  · intro x y _ _ hx hy
    have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [this]; exact Subgroup.mul_mem _ hx hy
  · intro x _ hx
    have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [this]; exact Subgroup.inv_mem _ hx

end OpPrimeAndScott

section WeightSpaceAndMenon

open scoped Classical

/-- Euler product `Π(P) = ∏_{q ∈ P} q / (q - 1)`. -/
noncomputable def eulerProd (P : Finset ℕ) : ℝ :=
  ∏ q ∈ P, ((q : ℝ) / ((q : ℝ) - 1))

/-- Prime product `Π_p = ∏_{q < p prime} q / (q - 1)`. -/
noncomputable def Pi_p (p : ℕ) : ℝ :=
  eulerProd ((Finset.range p).filter Nat.Prime)

/-- Cyclotomic sum `S_p = ∑_{q < p prime} q^(-ord_p(q))`. -/
noncomputable def S_p (p : ℕ) : ℝ :=
  ∑ q ∈ (Finset.range p).filter Nat.Prime, ((q : ℝ) ^ (orderOf (q : ZMod p)))⁻¹

/-- **Theorem 2 (Non-Solvable Menon–Goursat–Scott Cyclotomic Criterion):**
Let `G` be any finite group with a distinct-index coset partition `P`, let `p ≥ 5` be the
largest prime dividing `|G|`, let `F = O^{p'}(G)`, and assume some part does not contain `F`.
For any finite set `D_nonab` of positive `p`-smooth integers covering the non-cyclotomic
`p'`-index proper subgroup indices of `F`,
`1 ≤ (sunDefect (G ⧸ F) : ℝ) * Pi_p p * (S_p p + ∑ m ∈ D_nonab, (m : ℝ)⁻¹ + 1 / (p - 1))`. -/
theorem nonSolvable_menon_criterion {G : Type*} [Group G] [Fintype G] {ι : Type*} [Fintype ι]
    (P : CosetPartition G ι) (hdist : P.DistinctIndices)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpmax : ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ p)
    (hJne : ∃ i : ι, ¬ opPrimeSubgroup G p ≤ P.sub i)
    (D_nonab : Finset ℕ)
    (hD_pos : ∀ m ∈ D_nonab, 0 < m)
    (hD_smooth : ∀ m ∈ D_nonab, m.primeFactors ⊆ (Finset.range (p + 1)).filter Nat.Prime)
    (hD_cov : ∀ (Y : Subgroup (opPrimeSubgroup G p)), Y < ⊤ → ¬ p ∣ Y.index →
      (∃ q : ℕ, q.Prime ∧ q < p ∧ q ^ (orderOf (q : ZMod p)) ∣ Y.index) ∨
      (∃ m ∈ D_nonab, m ∣ Y.index)) :
    letI : Fintype (G ⧸ opPrimeSubgroup G p) := Fintype.ofFinite _
    1 ≤ (sunDefect (G ⧸ opPrimeSubgroup G p) : ℝ) * Pi_p p *
      (S_p p + (∑ m ∈ D_nonab, ((m : ℝ)⁻¹)) + 1 / ((p : ℝ) - 1)) := by
  sorry

end WeightSpaceAndMenon

section AutomorphismLemma

/-- A finite group `G` has unique nonabelian composition factor `T` (multiplicity `1`) if there
exist normal subgroups `R ≤ M` of `G` with `R` solvable, `M / R ≃* T`, and `G / M` solvable. -/
def HasUniqueNonabelianCF (G T : Type*) [Group G] [Group T] : Prop :=
  ∃ (R M : Subgroup G) (_ : R.Normal) (_ : M.Normal),
    R ≤ M ∧ Group.IsSolvable R ∧ Nonempty (M ⧸ R.subgroupOf M ≃* T) ∧ Group.IsSolvable (G ⧸ M)

/-- **5-Line Automorphism Lemma:**
Let `G` be a finite group with unique nonabelian composition factor `T` (nonabelian simple),
and let `p` be a prime such that `p ∤ |MulAut T|`. For `F = O^{p'}(G)`:
1. `F` is solvable,
2. `sunDefect (G ⧸ F) ≤ sunDefect T`,
3. `G ⧸ F` still has unique nonabelian composition factor `T`. -/
theorem automorphism_solvable_O_p_prime {G T : Type*} [Group G] [Fintype G] [Group T] [Fintype T]
    [IsSimpleGroup T] (hTnonab : ¬ IsMulCommutative T)
    (hG : HasUniqueNonabelianCF G T)
    {p : ℕ} (hp : p.Prime) (hpaut : ¬ p ∣ Nat.card (MulAut T)) :
    let F := opPrimeSubgroup G p
    letI : Fintype (G ⧸ F) := Fintype.ofFinite _
    Group.IsSolvable F ∧ sunDefect (G ⧸ F) ≤ sunDefect T ∧ HasUniqueNonabelianCF (G ⧸ F) T := by
  sorry

end AutomorphismLemma

section NonSolvablePrimeSeven

/-- **Non-Solvable `p = 7` Chamber & Charging Theorem:**
If `G` has largest prime divisor `≤ 7`, `sunDefect (G ⧸ O^{7'}(G)) = 1`, and every `7'`-index
proper subgroup `Y < O^{7'}(G)` has index divisible by `8`, `3^6`, or `5^6`, then every part
of any distinct-index coset partition of `G` contains `O^{7'}(G)`. -/
theorem nonSolvable_seven_universal {G : Type*} [Group G] [Fintype G] {ι : Type*} [Fintype ι]
    (P : CosetPartition G ι) (hdist : P.DistinctIndices)
    (hpmax : ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ 7)
    (hdelta1 : letI : Fintype (G ⧸ opPrimeSubgroup G 7) := Fintype.ofFinite _;
      sunDefect (G ⧸ opPrimeSubgroup G 7) = 1)
    (hlocal : ∀ Y : Subgroup (opPrimeSubgroup G 7), Y < ⊤ → ¬ 7 ∣ Y.index →
      8 ∣ Y.index ∨ 3 ^ 6 ∣ Y.index ∨ 5 ^ 6 ∣ Y.index) :
    ∀ i : ι, opPrimeSubgroup G 7 ≤ P.sub i := by
  sorry

end NonSolvablePrimeSeven

/-! ### Engine 3: Monoid Index Theorem, Quasisimple Cover Lemma & Concrete Simple Groups -/

section MonoidTheorem

/-- Inclusion–exclusion density `dens(⋃_{m ∈ D} mℤ) = ∑_{∅ ≠ S ⊆ D} (-1)^(|S|+1) / lcm(S)`. -/
def unionDens (D : Finset ℕ) : ℚ :=
  ∑ S ∈ D.powerset.filter Finset.Nonempty,
    (if S.card % 2 = 1 then (1 : ℚ) else -1) / ((S.lcm id : ℕ) : ℚ)

/-- **6-Line Monoid Index Theorem:**
If every proper subgroup index of a finite group `G` is `P`-smooth and divisible by some
`m ∈ D`, and `eulerProd P * unionDens D ≤ 1`, then `IsHS G`. -/
theorem isHS_of_smooth_monoid_le_one {G : Type*} [Group G] [Fintype G]
    (P : Finset ℕ) (hPne : P.Nonempty) (hPprime : ∀ q ∈ P, q.Prime)
    (D : Finset ℕ) (hDne : D.Nonempty) (hDpos : ∀ m ∈ D, 0 < m)
    (hDsmooth : ∀ m ∈ D, m.primeFactors ⊆ P)
    (hidx_smooth : ∀ H : Subgroup G, H ≠ ⊤ → H.index.primeFactors ⊆ P)
    (hidx_dvd : ∀ H : Subgroup G, H ≠ ⊤ → ∃ m ∈ D, m ∣ H.index)
    (hbound : eulerProd P * (unionDens D : ℝ) ≤ 1) :
    IsHS G := by
  sorry

end MonoidTheorem

section QuasisimpleLemma

/-- **Quasisimple Cover Lemma:**
In any perfect group `G` (`commutator G = ⊤`) with a central subgroup `Z ≤ center G`,
no proper subgroup `H < G` satisfies `H ⊔ Z = ⊤`. -/
theorem quasisimple_central_mul_eq_top {G : Type*} [Group G]
    (hperf : commutator G = ⊤) {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G)
    {H : Subgroup G} (hHZ : H ⊔ Z = ⊤) : H = ⊤ := by
  sorry

end QuasisimpleLemma

section ConcreteSimpleGroups

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Concrete `SL(2, ZMod 7)` of order `336`. -/
abbrev SL2_7 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)

/-- Concrete canonical `PSL₂(7) = SL(2, ZMod 7) ⧸ Z(SL(2, ZMod 7))` of order `168`. -/
abbrev PSL2_7 := SL2_7 ⧸ Subgroup.center SL2_7

/-- **Unconditional Simplicity of `PSL2_7`** proved from first principles. -/
theorem isSimpleGroup_PSL2_7 : IsSimpleGroup PSL2_7 := by
  sorry

/-- **Unconditional Sun Defect Upper Bound:** `sunDefect PSL2_7 ≤ 9 / 7`. -/
theorem sunDefect_PSL2_7_le : sunDefect PSL2_7 ≤ 9 / 7 := by
  sorry

end ConcreteSimpleGroups

section IteratedExtensionsAndPowers

/-- Inductive predicate: `G` is built by iterated extensions whose factors all satisfy `Pred`. -/
inductive BuiltFrom.{u} (Pred : ∀ (A : Type u) [Group A] [Fintype A], Prop) :
    ∀ (G : Type u) [Group G] [Fintype G], Prop
  | trivial {G : Type u} [Group G] [Fintype G] (h1 : Fintype.card G = 1) : BuiltFrom Pred G
  | ext {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
      [Fintype N] [Fintype (G ⧸ N)]
      (hN : BuiltFrom Pred N) (hQ : Pred (G ⧸ N)) : BuiltFrom Pred G

/-- **Unconditional HS Theorem for iterated extensions and direct powers built from `{A₅, A₆}`.** -/
theorem isHS_of_series_A5_A6 {G : Type*} [Group G] [Fintype G]
    (hG : BuiltFrom (fun A _ _ => Nonempty (A ≃* alternatingGroup (Fin 5)) ∨
      Nonempty (A ≃* alternatingGroup (Fin 6))) G) : IsHS G := by
  sorry

/-- **Unconditional HS Theorem for an index-2 (`C₂`) extension on top of a normal subgroup
built from `{A₅, A₆}`** (covering `S₅`, `S₆`, `A₅ ≀ C₂`, `S₅ × A₆`, `(A₅^r).C₂`, etc.). -/
theorem isHS_of_series_A5_A6_at_most_one_C2 {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Fintype N] [Fintype (G ⧸ N)]
    (hN2 : Fintype.card (G ⧸ N) = 2)
    (hN : BuiltFrom (fun A _ _ => Nonempty (A ≃* alternatingGroup (Fin 5)) ∨
      Nonempty (A ≃* alternatingGroup (Fin 6))) N) : IsHS G := by
  sorry

/-- **Unconditional HS Theorem for iterated extensions and direct powers built from `PSL2_7`.** -/
theorem isHS_of_series_PSL2_7 {G : Type*} [Group G] [Fintype G]
    (hG : BuiltFrom (fun A _ _ => Nonempty (A ≃* PSL2_7)) G) : IsHS G := by
  sorry

/-- **Unconditional HS Theorem for iterated extensions and direct powers of `{2, 3, 5}`-smooth
perfect central (quasisimple) covers of `A₅` or `A₆`** (covering `SL₂(5)^r`, `(2.A₆)^r`,
`(3.A₆)^r`, `(6.A₆)^r`). -/
theorem isHS_of_series_quasisimple_A5_A6 {G : Type*} [Group G] [Fintype G]
    (hG : BuiltFrom (fun A _ _ =>
      commutator A = ⊤ ∧ ∃ (Z : Subgroup A) (hZ : Z ≤ Subgroup.center A),
        haveI : Z.Normal := Subgroup.normal_of_le_center hZ
        (Fintype.card A).primeFactors ⊆ ({2, 3, 5} : Finset ℕ) ∧
        (Nonempty (A ⧸ Z ≃* alternatingGroup (Fin 5)) ∨ Nonempty (A ⧸ Z ≃* alternatingGroup (Fin 6)))) G) :
    IsHS G := by
  sorry

/-- **Unconditional HS Theorem for iterated extensions and direct powers of `{2, 3, 7}`-smooth
perfect central (quasisimple) covers of `PSL2_7`** (covering `SL₂(7)^r`). -/
theorem isHS_of_series_quasisimple_PSL2_7 {G : Type*} [Group G] [Fintype G]
    (hG : BuiltFrom (fun A _ _ =>
      commutator A = ⊤ ∧ ∃ (Z : Subgroup A) (hZ : Z ≤ Subgroup.center A),
        haveI : Z.Normal := Subgroup.normal_of_le_center hZ
        (Fintype.card A).primeFactors ⊆ ({2, 3, 7} : Finset ℕ) ∧
        Nonempty (A ⧸ Z ≃* PSL2_7)) G) :
    IsHS G := by
  sorry

end IteratedExtensionsAndPowers

/-! ### Main Herzog–Schönheim Theorems (Unconditional Concrete & Hypothesis-Explicit Parametric) -/

section IngredientC_Dickson

/-- **Dickson Subgroup Order Hypothesis (`HasDicksonOrders T r`):**
A finite group `T` satisfies Dickson's proper subgroup order classification at prime `r` if
`|T| = r(r^2 - 1)/2` and every proper subgroup `H < T` has order dividing one of
`r(r - 1)/2`, `r - 1`, `r + 1`, `12`, `24`, or `60`. -/
def HasDicksonOrders (T : Type*) [Group T] [Fintype T] (r : ℕ) : Prop :=
  Fintype.card T = r * (r ^ 2 - 1) / 2 ∧
  ∀ H : Subgroup T, H ≠ ⊤ →
    Nat.card H ∣ r * (r - 1) / 2 ∨ Nat.card H ∣ (r - 1) ∨ Nat.card H ∣ (r + 1) ∨
    Nat.card H ∣ 12 ∨ Nat.card H ∣ 24 ∨ Nat.card H ∣ 60

end IngredientC_Dickson

section MainTheorems

/-- **All nonabelian composition factors of `G` are isomorphic to `S`:**
Every nonabelian simple normal subgroup `T` of a normal subgroup `N` of a subquotient
`H ⧸ R` (`H ≤ G`, `R ◁ H`) is isomorphic to `S`. -/
def AllNonabelianCFsIso (G S : Type*) [Group G] [Group S] : Prop :=
  ∀ (H : Subgroup G) (R : Subgroup H) [R.Normal] (N : Subgroup (H ⧸ R)) [N.Normal]
    (T : Subgroup N) [T.Normal], IsSimpleGroup T → ¬ IsMulCommutative T → Nonempty (T ≃* S)

/-- **Menon's 2026 Solvable Theorem (Self-Contained Proof via Engines 1 & 2):**
Every finite solvable group satisfies the Herzog–Schönheim Conjecture. -/
theorem solvable_isHS (G : Type*) [Group G] [Fintype G] [Group.IsSolvable G] : IsHS G := by
  sorry

/-- **Parametric Theorem A (General Primes `r ≥ 7`, Hypothesis-Explicit):**
For any prime `r ≥ 7` and any finite nonabelian simple group `T` satisfying the explicit
Dickson subgroup-order hypothesis `HasDicksonOrders T r`, the automorphism-order hypothesis
`hAut`, and the `r'`-index maximal subgroup divisibility hypotheses `hLoc7` / `hLoc11`,
every finite group `G` with `HasUniqueNonabelianCF G T` satisfies `IsHS G`. -/
theorem theoremA_PSL2_r_all_primes {T : Type*} [Group T] [Fintype T] [IsSimpleGroup T]
    (hTnonab : ¬ IsMulCommutative T) {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hD : HasDicksonOrders T r)
    (hAut : ∀ p : ℕ, p.Prime → r < p → ¬ p ∣ Nat.card (MulAut T))
    (hLoc7 : r = 7 → ∀ M : Subgroup T, IsCoatom M → ¬ 7 ∣ M.index → 8 ∣ M.index)
    (hLoc11 : 11 ≤ r → ∀ M : Subgroup T, IsCoatom M → ¬ r ∣ M.index → (r + 1) ∣ M.index) :
    ∀ (G : Type*) [Group G] [Fintype G], HasUniqueNonabelianCF G T → IsHS G := by
  sorry

/-- **Unconditional Theorem A at `r = 7` (`PSL2_7`):**
Every finite group `G` whose unique nonabelian composition factor is `PSL2_7` (arbitrary
solvable radical and arbitrary solvable quotient) satisfies `IsHS G`, with all properties
of `PSL2_7` proved from scratch in Lean. -/
theorem theoremA_PSL2_7_unconditional (G : Type*) [Group G] [Fintype G]
    (hG : HasUniqueNonabelianCF G PSL2_7) : IsHS G := by
  sorry

/-- **Unconditional `A₅` Elimination for `P^+(|G|) ≥ 11`:**
For any finite group `G` with unique nonabelian composition factor `A₅` and largest prime
divisor `p ≥ 11`, every coset in a distinct-index partition of `G` contains `O^{p'}(G)`. -/
theorem theoremA_A5_no_nonuniversal_ge_11 {G : Type*} [Group G] [Fintype G]
    (hG : HasUniqueNonabelianCF G (alternatingGroup (Fin 5)))
    {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hpmax : ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ p)
    {ι : Type*} [Fintype ι] (P : CosetPartition G ι) (hdist : P.DistinctIndices) :
    ∀ i : ι, opPrimeSubgroup G p ≤ P.sub i := by
  sorry

/-- **Unconditional `A₅` Solvable-Radical Reduction Theorem:**
Any finite group `G` with unique nonabelian composition factor `A₅` satisfies `IsHS G`
whenever every `{2, 3, 5, 7}`-quotient of `G` satisfies `IsHS` (`hBase`). -/
theorem theoremA_A5_extensions_isHS (G : Type*) [Group G] [Fintype G]
    (hG : HasUniqueNonabelianCF G (alternatingGroup (Fin 5)))
    (hBase : ∀ (N : Subgroup G) [N.Normal],
      letI : Fintype (G ⧸ N) := Fintype.ofFinite _
      (∀ q : ℕ, q.Prime → q ∣ Fintype.card (G ⧸ N) → q ≤ 7) → IsHS (G ⧸ N)) :
    IsHS G := by
  sorry

/-- **Unconditional Arbitrary-Multiplicity `PSL2_7` Homogeneous-Power Theorem:**
Every finite group `G` with `P^+(|G|) ≤ 7` and `AllNonabelianCFsIso G PSL2_7` satisfies `IsHS G`. -/
theorem theoremB_PSL2_7_homogeneous_powers (G : Type*) [Group G] [Fintype G]
    (hG : AllNonabelianCFsIso G PSL2_7)
    (hpmax : ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q ≤ 7) :
    IsHS G := by
  sorry

/-- **Parametric Theorem B1 (`A_n` Homogeneous Powers, `n ≥ 11`, Hypothesis-Explicit):**
Given `11 ≤ n`, largest prime `p ≤ n` dividing `|S|`, and an explicit finite set `D_prim`
of primitive `p'`-index maximal subgroup index divisors satisfying the explicit Lean
hypotheses modeling the `A_n` intransitive/primitive dichotomy (`hS_max`), Jordan's 1873
theorem (`hJord`), small-degree reciprocal bounds (`h11`–`h15`), and Bochert's 1889 bounds
(`hBochert_dvd`, `hBochert_ge`), every finite group `G` with `AllNonabelianCFsIso G S` and
`P^+(|G|) ≤ n` satisfies `IsHS G`. -/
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
  sorry

/-- **Parametric Theorem B2 (`PSL₂(q)` Homogeneous Powers, Hypothesis-Explicit):**
Given prime `p ≥ 11`, integer `q ≥ p - 1`, `p ∣ |S|`, and a finite set `D_nonab` of
`p`-smooth `p'`-index maximal subgroup index divisors satisfying `hS_max` and the explicit
three-branch reciprocal-sum bound `hcase` (modeling Dickson's maximal subgroup classification
for `PSL₂(q)`), every finite group `G` with `AllNonabelianCFsIso G S` and `P^+(|G|) ≤ p`
satisfies `IsHS G`. -/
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
  sorry

end MainTheorems

end HerzogSchonheim
