module

public import Mathlib
public import HerzogSchonheim

/-!
# Solution Module: Sun Defect Submultiplicativity, Non-Solvable Menon Engines, and the Herzog–Schönheim Conjecture

Imports the sorry-free, zero-`native_decide` proof development in `HerzogSchonheim`
covering all 17 headline definitions and 26 compared theorems (25 headline theorems plus the
supporting normality instance `opPrimeSubgroup_normal`) in `Challenge.lean` and
`comparator.json`:

- `HerzogSchonheim.SunDefect` (Engine 1): submultiplicativity `sunDefect_mul_le`,
  three-line proof of Sun's 2004 theorem `sunDefect_solvable`, exact value
  `sunDefect_alternatingGroup_five` (`δ(A₅) = 8/7`), and unboundedness `sunDefect_unbounded`.
- `HerzogSchonheim.NonSolvableMenon` (Engine 2): local index divisibility
  `nonSolvable_local_index_div`, general non-solvable cyclotomic obstruction
  `nonSolvable_menon_criterion` (taking `hD_cov`, bridged to composition factors by
  `nonSolvable_local_index_div`), 5-line Automorphism Lemma `automorphism_solvable_O_p_prime`,
  and non-solvable `p = 7` chamber-charging theorem `nonSolvable_seven_universal`.
- `HerzogSchonheim.MonoidAndQuasisimple` (Engine 3 & Concrete Simple Groups):
  `isHS_of_smooth_monoid_le_one`, `quasisimple_central_mul_eq_top`, from-scratch simplicity
  and Sun defect bound for `PSL2_7 := SL(2, ZMod 7) ⧸ center` (`isSimpleGroup_PSL2_7`,
  `sunDefect_PSL2_7_le`), and unconditional HS theorems for concrete iterated extensions,
  direct powers, index-2-normal-subgroup `C₂` extensions, and quasisimple covers of `A₅`,
  `A₆`, and `PSL2_7` (`isHS_of_series_A5_A6`, `isHS_of_series_A5_A6_at_most_one_C2`,
  `isHS_of_series_PSL2_7`, `isHS_of_series_quasisimple_A5_A6`,
  `isHS_of_series_quasisimple_PSL2_7`).
- `HerzogSchonheim.AnalyticBounds`, `HerzogSchonheim.FiniteCertificates`, and
  `HerzogSchonheim.MainTheorems`: self-contained proof of Menon's solvable theorem
  (`solvable_isHS`), unconditional concrete HS theorems (`theoremA_PSL2_7_unconditional`,
  `theoremA_A5_no_nonuniversal_ge_11`, `theoremB_PSL2_7_homogeneous_powers`), the
  `{2,3,5,7}`-quotient base reduction `theoremA_A5_extensions_isHS` (taking `hBase`), and
  hypothesis-explicit general-family parametric theorems (`theoremA_PSL2_r_all_primes`,
  `theoremB1_An_homogeneous_powers`, `theoremB2_PSL2q_homogeneous_powers`) taking classical
  Dickson / Jordan / Bochert / automorphism-order classifications explicitly as Lean hypotheses.
-/
