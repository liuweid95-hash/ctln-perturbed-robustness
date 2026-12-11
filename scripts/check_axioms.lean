/-
Axiom audit script for PerturbedCTLN (Paper 4, v1.0).
Run with: `lake env lean scripts/check_axioms.lean`
Every theorem below should depend exclusively on the three standard Lean axioms:
`[propext, Classical.choice, Quot.sound]`.
-/
import PerturbedCTLN

-- === 7 Top-Level Acceptance Theorems ===
#print axioms PerturbedCTLN.clique_hurwitz_bound
#print axioms PerturbedCTLN.clique_positivity_bound
#print axioms PerturbedCTLN.clique_off_neuron_negativity
#print axioms PerturbedCTLN.global_linear_bound_2A
#print axioms PerturbedCTLN.global_unconditional_bound_2B
#print axioms PerturbedCTLN.cycle_cpg_global_exclusion
#print axioms PerturbedCTLN.optimal_cpg_design_law

-- === 11 Core Supporting Theorems & Lemmas ===
#print axioms PerturbedCTLN.clique_two_phase_hierarchy
#print axioms PerturbedCTLN.clique_exactness_witnesses
#print axioms PerturbedCTLN.nonneg_shift_decomp
#print axioms PerturbedCTLN.perturbed_zero_row_exclusion
#print axioms PerturbedCTLN.c2_pos_of_posStable
#print axioms PerturbedCTLN.cpg_exclude_size_one
#print axioms PerturbedCTLN.cpg_exclude_size_two
#print axioms PerturbedCTLN.collatz_wielandt_lower_bound
#print axioms PerturbedCTLN.not_posStable_of_pos_rowSum_gt_trace
#print axioms PerturbedCTLN.low_indegree_exclusion
#print axioms PerturbedCTLN.c3_hopf_exactness
