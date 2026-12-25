# Sun Defect Submultiplicativity, Non-Solvable Menon Engines, and the Herzog–Schönheim Conjecture

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000146.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000146)

Formal Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) proof library and manuscript for:

> **Sun Defect Submultiplicativity, Non-Solvable Menon Engines, and the Herzog–Schönheim Conjecture for Unrestricted Solvable-Radical and Homogeneous-Power Extensions**  
> Abdul Rahim Iqbal (December 23, 2026) — Zenodo preprint [`doi:10.5281/zenodo.25581981`](https://zenodo.org/records/25581981)

## Main Results (Zero `sorry`, Zero `native_decide`, Zero CFSG Core, Standard Axioms Only)

### Unconditional Structural Engines & Concrete Group-Theoretic Theorems (from bare Mathlib definitions)

1. **Engine 1 — Submultiplicativity of the Sun Defect (`HerzogSchonheim/SunDefect.lean`):**
   - Finite Sun defect $\delta(G) \ge 1$ defined via exact `ZMod |G|` divisibility counts and the finite truncated geometric product space (zero measure theory).
   - **Theorem 1 (`sunDefect_mul_le`):** $\delta(G) \le \delta(N)\cdot\delta(G/N)$ for every finite group $G$ and normal subgroup $N \trianglelefteq G$.
   - **3-Line Proof of Sun's 2004 Theorem (`sunDefect_solvable`):** $\delta(G) = 1$ for every finite solvable group $G$.
   - **Exact Non-Solvable Sun Defect (`sunDefect_alternatingGroup_five`):** $\delta(A_5) = 8/7$, plus $\delta(\mathrm{PSL}_2(7)) \le 9/7$ (`sunDefect_PSL2_7_le`).
   - **Unboundedness Theorem (`sunDefect_unbounded`):** $\sup_G \delta(G) = \infty$ over finite groups $G$ (the compared statement guarantees an unrestricted finite group $G$ with $B < \delta(G)$ for every $B \in \mathbb{Q}$; the proof constructs $G$ as a finite direct product $\prod_j A_{N_j}$ via consecutive-odd-prime-triple cycle stitching and a self-contained proof of Euler's $\sum 1/p = \infty$).
2. **Engine 2 — Non-Solvable Menon–Goursat–Scott Cyclotomic Engine (`HerzogSchonheim/NonSolvableMenon.lean`):**
   - Scott's subdirect/projection-kernel lemma (`exists_maximal_index_dvd_pi`), minimal normal decomposition (`minimal_normal_decomposition`), and **Local Index Divisibility (`nonSolvable_local_index_div`)**: for any finite $F$ with no proper $p'$-index normal subgroup and any proper $p'$-index $Y < F$, either $q^{\operatorname{ord}_p(q)} \mid [F:Y]$ for some prime $q \ne p$ dividing $|F|$ or $M_0.\text{index} \mid [F:Y]$ for some $p'$-index maximal subgroup $M_0$ of a nonabelian simple normal factor $T \trianglelefteq N \trianglelefteq F/R$.
   - **Theorem 2 (`nonSolvable_menon_criterion`):** Non-solvable cyclotomic obstruction criterion incorporating $\delta(G/F)$ and nonabelian $p'$-index divisor set $D_{\mathrm{nonab}}$, explicitly taking the subgroup-index covering hypothesis `hD_cov` on all proper $p'$-index subgroups $Y < O^{p'}(G)$ (discharged from composition-factor maximal subgroup hypotheses via `nonSolvable_local_index_div`).
   - **5-Line Automorphism Lemma (`automorphism_solvable_O_p_prime`):** $p \nmid |\operatorname{Aut}(T)| \implies O^{p'}(G)$ is solvable, $\delta(G/O^{p'}(G)) \le \delta(T)$, and $G/O^{p'}(G)$ retains unique nonabelian CF $T$.
   - **Non-Solvable $p = 7$ Chamber & Charging Theorem (`nonSolvable_seven_universal`).**
3. **Engine 3 & Concrete Simple Groups (`HerzogSchonheim/MonoidAndQuasisimple.lean`, `HerzogSchonheim/MainTheorems.lean`):**
   - **Menon's Solvable Theorem (`solvable_isHS`):** Self-contained proof that every finite solvable group is HS.
   - **Concrete `PSL₂(7)` built from scratch (`PSL2_7 := SL(2, ZMod 7) ⧸ center`):** `isSimpleGroup_PSL2_7`, `sunDefect_PSL2_7_le`, **`theoremA_PSL2_7_unconditional`** (arbitrary solvable radical & quotient), and the separate concrete homogeneous-power theorem **`theoremB_PSL2_7_homogeneous_powers`** (assuming `AllNonabelianCFsIso G PSL2_7` and $P^+(|G|) \le 7$).
   - **Concrete `A₅` Elimination & Base Reduction:** **`theoremA_A5_no_nonuniversal_ge_11`** (unconditional $P^+(|G|) \ge 11$ proof that every subgroup `P.sub i` defining a part of a distinct-index partition contains $O^{p'}(G)$, via exact $\delta(A_5) = 8/7$) and **`theoremA_A5_extensions_isHS`** (reduction to the explicit base hypothesis `hBase` that every $\{2,3,5,7\}$-quotient of $G$ — including $G$ itself when $P^+(|G|) \le 7$ — is HS).
   - **6-Line Monoid Theorem (`isHS_of_smooth_monoid_le_one`) & Quasisimple Cover Lemma (`quasisimple_central_mul_eq_top`):** Given a nonempty finite set $P$ of primes, a nonempty finite set $D$ of positive $P$-smooth integers, every proper subgroup $H < G$ having $P$-smooth index divisible by some $m \in D$, and $\Pi(P)\cdot \mu(D) \le 1$, concludes `IsHS G`. Proves unconditional concrete HS theorems for iterated extensions, direct powers, index-2-normal-subgroup $C_2$ extensions (`isHS_of_series_A5_A6_at_most_one_C2`, taking a normal subgroup $N \trianglelefteq G$ of index $2$ built from $\{A_5, A_6\}$), and quasisimple covers of $A_5$, $A_6$, and $\mathrm{PSL}_2(7)$ (`isHS_of_series_A5_A6`, `isHS_of_series_PSL2_7`, `isHS_of_series_quasisimple_A5_A6`, `isHS_of_series_quasisimple_PSL2_7`). For the other $15$ $\{2,3,5,7\}$-simple groups in Table 1 of the preprint, Lean verifies the $17$ rational density inequalities (`monoid_table_all_17_7smooth_verified`, outside `Challenge.lean`) while their concrete subgroup-index classifications remain classical finite-group inputs outside Lean.

### Parametric General-Family Theorems (Explicit Classical Subgroup-Index & Automorphism Hypotheses)

4. **`theoremA_PSL2_r_all_primes`:** General primes $r \ge 7$ via elementary Ingredients A ($k = 5$ cyclotomic), B (discrete Abel–Mertens $\Pi_p \le 2.45 \ln p$), C (odd-part $h$-function bound $\delta_{\mathrm{Dickson}}(r) \le 32/15 + 3((r+1)/2)^{1/4}$), and pure-kernel sound certificates for $7 \le r < p < 2100$. In Lean, this theorem quantifies over an abstract finite nonabelian simple group $T$ and takes Dickson's subgroup-order list (`HasDicksonOrders T r`), automorphism-order coprimality (`hAut`), and $r'$-index maximal subgroup divisibility (`hLoc7`, `hLoc11`) as explicit hypotheses (discharged unconditionally at $r = 7$ in `theoremA_PSL2_7_unconditional`).
5. **`theoremB1_An_homogeneous_powers` & `theoremB2_PSL2q_homogeneous_powers`:** Both use the subnormal composition-factor predicate `AllNonabelianCFsIso G S` (every nonabelian simple normal factor $T \trianglelefteq N \trianglelefteq H/R$ of any normal subgroup $H \trianglelefteq G$ is isomorphic to $S$). When $S$ is nonabelian simple (e.g., $A_n$ or $\mathrm{PSL}_2(q)$), this condition holds for $S$ itself, direct powers $S^k$, smooth solvable extensions thereof, and wreath products whose top group also has all nonabelian composition factors isomorphic to $S$ (e.g., a solvable top group), without constraining non-subnormal subgroups such as $A_5 \le A_n$ for $n \ge 11$.
   - `theoremB1_An_homogeneous_powers` assumes $n \ge 11$, ambient prime bound $P^+(|G|) \le n$, and explicit Jordan (1873), Bochert (1889), and small-$n$ ($11 \le n \le 15$) subgroup-index hypotheses on $S$.
   - `theoremB2_PSL2q_homogeneous_powers` assumes prime $p \ge 11$, $q \ge p - 1$, ambient prime bound $P^+(|G|) \le p$, and explicit Dickson reciprocal-sum bounds in three explicit branches `hcase`: (i) $q = p$; (ii) $p \ge 17$ and $q = p - 1$; or (iii) $q \ge 25$ (when $p \le 13$) and $q \ge p + 1$ (when $p \ge 17$) — pairs outside these three branches (such as $p = 11, q = 16$ or $q \in \{10, 12, 14\}$) are not covered by `hcase`.

## Verification & Palomar Registry Package

- **Palomar Submission Interface:** `Challenge.lean` (imports only `Mathlib`), `Solution.lean` (imports `Mathlib` and `HerzogSchonheim`), `comparator.json` (17 headline definitions, 26 compared theorems: 25 headline theorems + `opPrimeSubgroup_normal`), `formalization.yaml` (`v0.4`), `CITATION.cff`, and `.github/workflows/palomar-preflight.yml`.
- **Lean 4 Build & Axiom Audit (CI):** `lake build HerzogSchonheim Challenge Solution && lake env lean CheckAxioms.lean` verifies all 40 audited theorems depend solely on `[propext, Classical.choice, Quot.sound]`.
- **Standalone Python Audit:** `python3 scripts/verify_all.py` (separate numerical cross-check of rational bounds in CI).
