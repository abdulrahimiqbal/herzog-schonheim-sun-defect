# Sun Defect Submultiplicativity, Non-Solvable Menon Engines, and the Herzog–Schönheim Conjecture

Formal Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) proof library and manuscript for:

> **Sun Defect Submultiplicativity, Non-Solvable Menon Engines, and the Herzog–Schönheim Conjecture for Unrestricted Solvable-Radical and Homogeneous-Power Extensions**  
> Abdul Rahim Iqbal (December 23, 2026) — Zenodo preprint [`doi:10.5281/zenodo.25581981`](https://zenodo.org/records/25581981)

## Main Results (Zero `sorry`, Zero `native_decide`, Zero CFSG Core, Standard Axioms Only)

### Unconditional Structural Engines & Concrete Group-Theoretic Theorems (from bare Mathlib definitions)

1. **Engine 1 — Submultiplicativity of the Sun Defect (`HerzogSchonheim/SunDefect.lean`):**
   - Finite Sun defect $\delta(G) \ge 1$ defined via exact `ZMod |G|` divisibility counts and the finite truncated geometric product space (zero measure theory).
   - **Theorem 1 (`sunDefect_mul_le`):** $\delta(G) \le \delta(N)\cdot\delta(G/N)$ for every finite group $G$ and normal subgroup $N \trianglelefteq G$.
   - **3-Line New Proof of Sun's 2004 Theorem (`sunDefect_solvable`):** $\delta(G) = 1$ for every finite solvable group $G$.
   - **Exact Non-Solvable Sun Defect (`sunDefect_alternatingGroup_five`):** $\delta(A_5) = 8/7$ (first exact non-solvable value), plus $\delta(\mathrm{PSL}_2(7)) \le 9/7$ (`sunDefect_PSL2_7_le`).
   - **Unboundedness Theorem (`sunDefect_unbounded`):** $\sup_G \delta(G) = \infty$ via consecutive-odd-prime-triple cycle stitching in $\prod_j A_{N_j}$ and a self-contained proof of Euler's $\sum 1/p = \infty$.
2. **Engine 2 — Non-Solvable Menon–Goursat–Scott Cyclotomic Engine (`HerzogSchonheim/NonSolvableMenon.lean`):**
   - Scott's subdirect/projection-kernel lemma (`exists_maximal_index_dvd_pi`) and minimal normal decomposition (`minimal_normal_decomposition`).
   - **Theorem 2 (`nonSolvable_menon_criterion`):** Non-solvable cyclotomic obstruction criterion incorporating $\delta(G/F)$ and nonabelian $p'$-index maximal subgroup reciprocals.
   - **5-Line Automorphism Lemma (`automorphism_solvable_O_p_prime`):** $p \nmid |\operatorname{Aut}(T)| \implies O^{p'}(G)$ is solvable, $\delta(G/O^{p'}(G)) \le \delta(T)$, and $G/O^{p'}(G)$ retains unique nonabelian CF $T$.
   - **Non-Solvable $p = 7$ Chamber & Charging Theorem (`nonSolvable_seven_universal`).**
3. **Engine 3 & Concrete Simple Groups (`HerzogSchonheim/MonoidAndQuasisimple.lean`, `HerzogSchonheim/MainTheorems.lean`):**
   - **Menon's Solvable Theorem (`solvable_isHS`):** Self-contained proof that every finite solvable group is HS.
   - **Concrete `PSL₂(7)` built from scratch (`PSL2_7 := SL(2, ZMod 7) ⧸ center`):** `isSimpleGroup_PSL2_7`, `sunDefect_PSL2_7_le`, **`theoremA_PSL2_7_unconditional`** (arbitrary solvable radical & quotient), and **`theoremB_PSL2_7_homogeneous_powers`** (arbitrary-multiplicity `PSL₂(7)` + `{2,3,5,7}`-solvable factors, $P^+(|G|) \le 7$).
   - **Concrete `A₅` Elimination:** **`theoremA_A5_no_nonuniversal_ge_11`** (unconditional $P^+(|G|) \ge 11$ elimination via exact $\delta(A_5) = 8/7$) and **`theoremA_A5_extensions_isHS`** (reduction to `{2,3,5,7}`-quotients under the explicit base hypothesis `hBase`).
   - **6-Line Monoid Theorem (`isHS_of_smooth_monoid_le_one`) & Quasisimple Cover Lemma (`quasisimple_central_mul_eq_top`):** Unconditional HS theorems for iterated extensions, direct powers, top-$C_2$ extensions (`isHS_of_series_A5_A6_at_most_one_C2`, taking an index-2 normal subgroup built from $\{A_5, A_6\}$), and quasisimple covers of $A_5$, $A_6$, and $\mathrm{PSL}_2(7)$ (`isHS_of_series_A5_A6`, `isHS_of_series_PSL2_7`, `isHS_of_series_quasisimple_A5_A6`, `isHS_of_series_quasisimple_PSL2_7`), plus internal pure-kernel verification (`monoid_table_all_17_7smooth_verified`) of the 17 rational density inequalities in Table 1 of the preprint (concrete subgroup-index classifications are proved from scratch in Lean for $A_5$, $A_6$, and $\mathrm{PSL}_2(7)$).

### Parametric General-Family Theorems (Explicit Classical Subgroup-Index & Automorphism Hypotheses)

4. **`theoremA_PSL2_r_all_primes`:** General primes $r \ge 7$ via elementary Ingredients A ($k = 5$ cyclotomic), B (discrete Abel–Mertens $\Pi_p \le 2.45 \ln p$), C (odd-part $h$-function bound $\delta_{\mathrm{Dickson}}(r) \le 32/15 + 3((r+1)/2)^{1/4}$), and pure-kernel sound certificates for $7 \le r < p < 2100$. In Lean, this theorem quantifies over an abstract finite nonabelian simple group $T$ and takes Dickson's subgroup-order list (`HasDicksonOrders T r`), automorphism-order coprimality (`hAut`), and $r'$-index maximal subgroup divisibility (`hLoc7`, `hLoc11`) as explicit hypotheses (discharged unconditionally at $r = 7$ in `theoremA_PSL2_7_unconditional`).
5. **`theoremB1_An_homogeneous_powers` & `theoremB2_PSL2q_homogeneous_powers`:** Complete analytic, cyclotomic, and pure-kernel finite-certificate reductions proving `IsHS G` for `AllNonabelianCFsIso G S` while explicitly stating the classical Jordan (1873), Bochert (1889), small-$n$ primitive ($11 \le n \le 15$), and Dickson (1901) subgroup-index bounds on $S$ as Lean hypotheses.

## Verification & Palomar Registry Package

- **Palomar Submission Interface:** `Challenge.lean` (imports only `Mathlib`), `Solution.lean` (imports `Mathlib` and `HerzogSchonheim`), `comparator.json` (17 headline definitions, 25 theorems: 24 headline theorems + `opPrimeSubgroup_normal`), `formalization.yaml` (`v0.4`), `CITATION.cff`, and `.github/workflows/palomar-preflight.yml`.
- **Lean 4 Build & Axiom Audit (CI):** `lake build HerzogSchonheim Challenge Solution && lake env lean CheckAxioms.lean` verifies all 40 audited theorems depend solely on `[propext, Classical.choice, Quot.sound]`.
- **Independent Python Audit:** `python3 scripts/verify_all.py`.
