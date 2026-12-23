# Sun Defect Submultiplicativity, Non-Solvable Menon Engines, and the Herzog–Schönheim Conjecture

Formal Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) proof library and manuscript for:

> **Sun Defect Submultiplicativity, Non-Solvable Menon Engines, and the Herzog–Schönheim Conjecture for Unrestricted Solvable-Radical and Homogeneous-Power Extensions**  
> Abdul Rahim Iqbal (December 23, 2026)

## Main Results (100% Machine-Verified, Zero `sorry`, Zero `native_decide`, Zero CFSG Core)

1. **Engine 1 — Submultiplicativity of the Sun Defect (`HerzogSchonheim/SunDefect.lean`):**
   - Finite Sun defect $\delta(G) \ge 1$ defined via exact `ZMod |G|` divisibility counts and the finite truncated geometric product space (zero measure theory).
   - **Theorem 1 (`sunDefect_mul_le`):** $\delta(G) \le \delta(N)\cdot\delta(G/N)$ for every finite group $G$ and normal subgroup $N \trianglelefteq G$.
   - **3-Line New Proof of Sun's 2004 Theorem (`sunDefect_solvable`):** $\delta(G) = 1$ for every finite solvable group $G$.
   - **Exact Non-Solvable Sun Defect (`sunDefect_alternatingGroup_five`):** $\delta(A_5) = 8/7$ (first exact non-solvable value), plus $\delta(\mathrm{PSL}_2(7)) \le 9/7$.
   - **Unboundedness Theorem (`sunDefect_unbounded`):** $\sup_G \delta(G) = \infty$ via consecutive-odd-prime-triple cycle stitching in $\prod_j A_{N_j}$ and a self-contained proof of Euler's $\sum 1/p = \infty$.
2. **Engine 2 — Non-Solvable Menon–Goursat–Scott Cyclotomic Engine (`HerzogSchonheim/NonSolvableMenon.lean`):**
   - Scott's subdirect/projection-kernel lemma (`exists_maximal_index_dvd_pi`) and minimal normal decomposition (`minimal_normal_decomposition`).
   - **Theorem 2 (`nonSolvable_menon_criterion`):** Non-solvable cyclotomic obstruction criterion incorporating $\delta(G/F)$ and nonabelian $p'$-index maximal subgroup reciprocals $R_p(T)$.
   - **5-Line Automorphism Lemma (`automorphism_solvable_O_p_prime`):** $p \nmid |\operatorname{Aut}(T)| \implies O^{p'}(G)$ is solvable and $\delta(G/O^{p'}(G)) \le \delta(T)$.
   - **Non-Solvable $p = 7$ Chamber & Charging Theorem (`nonSolvable_seven_universal`).**
3. **Breakthrough Theorem A (`HerzogSchonheim/MainTheorems.lean`):**
   - **`theoremA_PSL2_7_unconditional`:** 100% unconditional proof of the Herzog–Schönheim Conjecture for every finite group whose unique nonabelian composition factor is $\mathrm{PSL}_2(7)$, with arbitrary solvable radical and arbitrary solvable quotient.
   - **`theoremA_PSL2_r_all_primes`:** Complete proof for ALL primes $r \ge 7$ via elementary Ingredients A ($k = 5$ cyclotomic), B (discrete Abel Mertens $\Pi_p \le 2.45 \ln p$), C (odd-part $h$-function bound $\delta_{\mathrm{Dickson}}(r) \le 32/15 + 3((r+1)/2)^{1/4}$), and pure-kernel sound certificates for $7 \le r < p < 2100$.
   - **`theoremA_A5_no_nonuniversal_ge_11` & `theoremA_A5_extensions_isHS`:** Unconditional $P^+(|G|) \ge 11$ elimination for unique nonabelian composition factor $A_5$ via exact $\delta(A_5) = 8/7$.
4. **Breakthrough Theorems B1, B2, B3 (`HerzogSchonheim/MainTheorems.lean`, `HerzogSchonheim/MonoidAndQuasisimple.lean`):**
   - **`theoremB_PSL2_7_homogeneous_powers`**, **`theoremB1_An_homogeneous_powers`** ($n \ge 11$, zero CFSG via Jordan 1873 + Bochert 1889), **`theoremB2_PSL2q_homogeneous_powers`** ($q \ge 7, q \notin \{8, 9, 49\}$, zero CFSG).
   - **6-Line Monoid Theorem (`isHS_of_smooth_monoid_le_one`)**, **Quasisimple Cover Lemma (`quasisimple_central_mul_eq_top`)**, unconditional HS theorems for arbitrary iterated extensions, direct powers, and quasisimple covers of $A_5, A_6, \mathrm{PSL}_2(7)$ and $\{A_5, A_6\} + (\le 1\text{ copy of }C_2)$, plus kernel verification of all 18 $\{2,3,5,7\}$-simple groups.

## Verification

- **Lean 4 Build & Axiom Audit (CI):** `lake build HerzogSchonheim && lake env lean CheckAxioms.lean` verifies all 39 audited theorems depend solely on `[propext, Classical.choice, Quot.sound]`.
- **Independent Python Audit:** `python3 scripts/verify_all.py`.
