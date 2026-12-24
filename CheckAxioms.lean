module

public import HerzogSchonheim

/-!
# Complete Axiom Audit for `HerzogSchonheim`

Every headline theorem below MUST depend ONLY on Lean's three standard foundations:
`[propext, Classical.choice, Quot.sound]` — with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`
(`native_decide`), and ZERO custom axioms!
-/

open HerzogSchonheim

-- Engine 1: Sun Defect Submultiplicativity, 3-Line Sun Proof, Exact δ(A₅), Unboundedness
#print axioms truncGeom_conv_le
#print axioms sunDefect_mul_le
#print axioms sunDefect_solvable
#print axioms sunDefect_le_of_antichains
#print axioms sunDefect_le_oneCoset
#print axioms sunDefect_alternatingGroup_five
#print axioms sunDefect_unbounded

-- Engine 2: Non-Solvable Menon–Goursat–Scott Cyclotomic Engine & p = 7 Chamber/Charging
#print axioms opPrimeSubgroup_normal
#print axioms exists_maximal_index_dvd_pi
#print axioms minimal_normal_decomposition
#print axioms nonSolvable_local_index_div
#print axioms nonSolvable_menon_criterion
#print axioms automorphism_solvable_O_p_prime
#print axioms nonSolvable_seven_universal

-- Engine 3: 6-Line Monoid Theorem, Quasisimple Cover Lemma & Concrete Simple Groups (A₅, A₆, PSL₂(7))
#print axioms isHS_of_smooth_monoid_le_one
#print axioms quasisimple_central_mul_eq_top
#print axioms isSimpleGroup_PSL2_7
#print axioms sunDefect_PSL2_7_le
#print axioms isHS_of_series_A5_A6
#print axioms isHS_of_series_A5_A6_at_most_one_C2
#print axioms isHS_of_series_PSL2_7
#print axioms isHS_of_series_quasisimple_A5_A6
#print axioms isHS_of_series_quasisimple_PSL2_7
#print axioms monoid_table_all_17_7smooth_verified

-- Elementary Analytic Bounds & Sound Pure-Kernel Finite Certificates
#print axioms S_p_k5_bound
#print axioms Pi_le_elem_mertens
#print axioms sunDefect_dickson_le_analytic
#print axioms menon_numeric_lt_one
#print axioms theoremA_case1_all_primes
#print axioms theoremA_case2_all_primes
#print axioms theoremB1_all_n
#print axioms theoremB2_all_q

-- Main Breakthrough Theorems (Solvable, Theorem A, Theorem B1, Theorem B2, PSL₂(7), A₅)
#print axioms solvable_isHS
#print axioms theoremA_PSL2_7_unconditional
#print axioms theoremA_PSL2_r_all_primes
#print axioms theoremA_A5_no_nonuniversal_ge_11
#print axioms theoremA_A5_extensions_isHS
#print axioms theoremB_PSL2_7_homogeneous_powers
#print axioms theoremB1_An_homogeneous_powers
#print axioms theoremB2_PSL2q_homogeneous_powers
