import PerturbedCTLN.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Dimension-Free Robustness of `k`-Cycle and Low-In-Degree CPGs (Paper 4, Section 4)

This module formalizes Section 4 of Paper 4:

1. `cpg_exclude_size_one`: `η < ε` excludes every singleton support `|τ| = 1` with an outgoing edge.
2. `cpg_exclude_size_two`: `η < δ` excludes every 2-neuron support `|τ| = 2` having at least one
   directed non-edge.
3. `collatz_wielandt_lower_bound` & `not_posStable_of_pos_rowSum_gt_trace`: Self-contained
   elementary proof (Wielandt 1950 simplex compactness argument, zero Brouwer/heavy spectral
   dependencies) that every entrywise strictly positive matrix `M` whose row sums are all `≥ c`
   admits a real eigenvalue `ρ ≥ c`, ruling out `PosStable M` whenever `M.trace < c`.
4. `low_indegree_exclusion` (**Corollary 4.2**): Generalization to arbitrary loopless digraphs
   of maximum in-degree `Δ_in ≥ 1` on subsets of size `d ≥ Δ_in + 2`.
5. `cycle_cpg_global_exclusion` (**Theorem 4.1(a) / Theorem 3(a)**): Dimension-free exclusion of
   all `2^k - 1` nonempty subsets of the directed `k`-cycle `C_k` (`k ≥ 3`) for
   `η < η_CPG(ε, δ) = min(ε, (δ - ε)/2, 1 - ε)`.
6. `c3_hopf_exactness` (**Theorem 4.1(b) / Theorem 3(b)**): Exact spectral-crossing threshold
   at `C_3` under uniform perturbation `ΔW_{ij} = +η`, with non-trivial eigenvalue real part
   `η - (δ - ε)/2` and positive-stable full-support fixed point for `(δ - ε)/2 < η < (3 + δ - ε)/2`.
7. `optimal_cpg_design_law` (**Corollary 4.3**): For fixed `ε ∈ (0, 1/2]`, `δ = 3ε` maximizes
   `η_CPG(ε, δ)` at `ε`, doubling the tolerance `ε/2` of the default `δ = 2ε`.
-/

open Matrix BigOperators Polynomial

namespace PerturbedCTLN

/-! ### Core CPG Definitions -/

/-- Dimension-free CPG robustness radius `η_CPG(ε, δ) = min(ε, (δ - ε)/2, 1 - ε)`. -/
noncomputable def etaCPG (p : LegalParams) : ℝ :=
  min p.ε (min ((p.δ - p.ε) / 2) (1 - p.ε))

lemma etaCPG_pos (p : LegalParams) : 0 < etaCPG p := by
  unfold etaCPG
  exact lt_min p.hε_pos (lt_min (div_pos p.hδ_sub_ε_pos two_pos) p.h_one_sub_ε_pos)

/-- Non-edge matrix of the directed `k`-cycle `C_k` (`0 → 1 → ... → k-1 → 0`):
`N i j = 0` iff `i = j` or `i = (j + 1) mod k`, and `N i j = 1` otherwise. -/
def cycleNonEdge (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j =>
    if i = j then 0
    else if i.val = (j.val + 1) % k then 0
    else 1

lemma cycleNonEdge_isNonEdgeMatrix (k : ℕ) : IsNonEdgeMatrix (cycleNonEdge k) := by
  refine ⟨fun i => by simp [cycleNonEdge], fun i j => ?_⟩
  unfold cycleNonEdge
  split_ifs <;> simp

lemma cycleNonEdge_has_outEdge {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    ∃ i : Fin k, i ≠ j ∧ cycleNonEdge k i j = 0 := by
  let i : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  refine ⟨i, ?_, ?_⟩
  · intro hij
    have hval : (j.val + 1) % k = j.val := congr_arg Fin.val hij
    have hj : j.val < k := j.isLt
    by_cases hlast : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have heq : j.val + 1 = k := by omega
      rw [heq, Nat.mod_self] at hval; omega
  · unfold cycleNonEdge
    split_ifs with h1 h2
    · rfl
    · rfl
    · exfalso; exact h2 rfl

lemma cycleNonEdge_no_bidir {k : ℕ} (hk : 3 ≤ k) {a b : Fin k} (hab : a ≠ b) :
    cycleNonEdge k a b = 1 ∨ cycleNonEdge k b a = 1 := by
  by_contra hboth
  push Not at hboth
  have ha0 : cycleNonEdge k a b = 0 :=
    ((cycleNonEdge_isNonEdgeMatrix k).2 a b).resolve_right hboth.1
  have hb0 : cycleNonEdge k b a = 0 :=
    ((cycleNonEdge_isNonEdgeMatrix k).2 b a).resolve_right hboth.2
  have h1 : a.val = (b.val + 1) % k := by
    unfold cycleNonEdge at ha0
    simp only [hab, ↓reduceIte] at ha0
    split_ifs at ha0 with h
    · exact h
    · norm_num at ha0
  have h2 : b.val = (a.val + 1) % k := by
    unfold cycleNonEdge at hb0
    simp only [hab.symm, ↓reduceIte] at hb0
    split_ifs at hb0 with h
    · exact h
    · norm_num at hb0
  have ha_lt : a.val < k := a.isLt
  have hb_lt : b.val < k := b.isLt
  by_cases h1lt : b.val + 1 < k
  · rw [Nat.mod_eq_of_lt h1lt] at h1
    by_cases h2lt : a.val + 1 < k
    · rw [Nat.mod_eq_of_lt h2lt] at h2; omega
    · have : a.val + 1 = k := by omega
      rw [this, Nat.mod_self] at h2; omega
  · have : b.val + 1 = k := by omega
    rw [this, Nat.mod_self] at h1
    rw [h1] at h2
    have hlt2 : 0 + 1 < k := by omega
    rw [Nat.mod_eq_of_lt hlt2] at h2
    omega

lemma cycleNonEdge_indeg_le_one {k : ℕ} (i : Fin k) :
    ∀ j₁ j₂ : Fin k, j₁ ≠ i → j₂ ≠ i →
      cycleNonEdge k i j₁ = 0 → cycleNonEdge k i j₂ = 0 → j₁ = j₂ := by
  intro j₁ j₂ hj₁ hj₂ h1 h2
  have hm1 : i.val = (j₁.val + 1) % k := by
    unfold cycleNonEdge at h1
    simp only [hj₁.symm, ↓reduceIte] at h1
    split_ifs at h1 with h
    · exact h
    · norm_num at h1
  have hm2 : i.val = (j₂.val + 1) % k := by
    unfold cycleNonEdge at h2
    simp only [hj₂.symm, ↓reduceIte] at h2
    split_ifs at h2 with h
    · exact h
    · norm_num at h2
  have hlt1 : j₁.val < k := j₁.isLt
  have hlt2 : j₂.val < k := j₂.isLt
  apply Fin.ext
  by_cases c1 : j₁.val + 1 < k <;> by_cases c2 : j₂.val + 1 < k
  · rw [Nat.mod_eq_of_lt c1] at hm1; rw [Nat.mod_eq_of_lt c2] at hm2; omega
  · have : j₂.val + 1 = k := by omega
    rw [Nat.mod_eq_of_lt c1] at hm1; rw [this, Nat.mod_self] at hm2; omega
  · have : j₁.val + 1 = k := by omega
    rw [this, Nat.mod_self] at hm1; rw [Nat.mod_eq_of_lt c2] at hm2; omega
  · have : j₁.val + 1 = k := by omega
    have : j₂.val + 1 = k := by omega
    omega

/-- Predicate stating that a subset `τ ⊆ Fin k` supports a linearly stable fixed point of the
perturbed CTLN `(p, N, ΔW)`:
(i) strictly positive on-neuron fixed point `x > 0` solving `Ã_τ x = 1`,
(ii) strictly negative net input `h_i < 0` on every off-neuron `i ∉ τ`,
(iii) positive-stability (`PosStable Ã_τ`). -/
noncomputable def SupportsStableFP {k : ℕ} (p : LegalParams)
    (N ΔW : Matrix (Fin k) (Fin k) ℝ) (τ : Finset (Fin k)) : Prop :=
  let d := τ.card
  let e : Fin d ≃ τ := (Fintype.equivFinOfCardEq (Fintype.card_coe τ)).symm
  let Nτ : Matrix (Fin d) (Fin d) ℝ := fun a b => N (e a).1 (e b).1
  let ΔWτ : Matrix (Fin d) (Fin d) ℝ := fun a b => ΔW (e a).1 (e b).1
  ∃ x : Fin d → ℝ,
    (∀ a, 0 < x a) ∧
    (perturbedA p Nτ ΔWτ).mulVec x = (fun _ => 1) ∧
    (∀ i : Fin k, i ∉ τ →
      1 + ∑ a : Fin d, ((-1 + p.ε - (p.δ + p.ε) * N i (e a).1) + ΔW i (e a).1) * x a < 0) ∧
    PosStable (perturbedA p Nτ ΔWτ)

/-! ### Case `d = 1`: Singleton Support Exclusion -/

/-- **Theorem 4.1, Case `d = 1`:** Any outgoing edge `j → i` (`N_{ij} = 0`) prevents the
singleton `{j}` from supporting a stable fixed point whenever `η < ε`. -/
theorem cpg_exclude_size_one (p : LegalParams) (η ΔW_ij : ℝ)
    (hΔ : |ΔW_ij| ≤ η) (hη : η < p.ε) :
    0 < 1 + ((-1 + p.ε) + ΔW_ij) * 1 := by
  have hlo : -η ≤ ΔW_ij := (abs_le.mp hΔ).1
  linarith

/-! ### Case `d = 2`: Pair Support Exclusion -/

/-- **Theorem 4.1, Case `d = 2`:** On any 2-neuron support missing at least one directed edge
(`N 0 1 = 1 ∨ N 1 0 = 1`), no valid perturbation with `η < δ` admits a positive-stable fixed
point. -/
theorem cpg_exclude_size_two (p : LegalParams)
    (N ΔW : Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ)
    (hnonedge : N 0 1 = 1 ∨ N 1 0 = 1)
    (hΔ : ValidPerturb ΔW η) (hη : η < p.δ) :
    ¬ ((∃ x : Fin 2 → ℝ, (∀ i, 0 < x i) ∧ (perturbedA p N ΔW).mulVec x = fun _ => 1) ∧
       PosStable (perturbedA p N ΔW)) := by
  rintro ⟨⟨x, hx_pos, hx⟩, hPos⟩
  have hdet_pos : 0 < (perturbedA p N ΔW).det := hPos.det_pos
  rw [Matrix.det_fin_two, perturbedA_diag, perturbedA_diag, one_mul] at hdet_pos
  have hrow0 : x 0 + perturbedA p N ΔW 0 1 * x 1 = 1 := by
    have h0 := congr_fun hx 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, perturbedA_diag, one_mul] at h0
    exact h0
  have hrow1 : perturbedA p N ΔW 1 0 * x 0 + x 1 = 1 := by
    have h1 := congr_fun hx 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, perturbedA_diag, one_mul] at h1
    exact h1
  rcases hnonedge with h01 | h10
  · -- Cramer numerator for x 0 is 1 - Ã_{01} ≤ -(δ - η) < 0.
    have hcramer : (1 - perturbedA p N ΔW 0 1 * perturbedA p N ΔW 1 0) * x 0 =
        1 - perturbedA p N ΔW 0 1 := by
      linear_combination hrow0 - perturbedA p N ΔW 0 1 * hrow1
    have hA01 : perturbedA p N ΔW 0 1 = 1 + p.δ - ΔW 0 1 := by
      rw [perturbedA_off p N ΔW (by decide : (0 : Fin 2) ≠ 1), h01]
      ring
    have hhi : ΔW 0 1 ≤ η := (abs_le.mp (hΔ.2 0 1 (by decide))).2
    have hneg : 1 - perturbedA p N ΔW 0 1 < 0 := by linarith
    have hpos_lhs : 0 < (1 - perturbedA p N ΔW 0 1 * perturbedA p N ΔW 1 0) * x 0 :=
      mul_pos hdet_pos (hx_pos 0)
    linarith
  · -- Cramer numerator for x 1 is 1 - Ã_{10} ≤ -(δ - η) < 0.
    have hcramer : (1 - perturbedA p N ΔW 0 1 * perturbedA p N ΔW 1 0) * x 1 =
        1 - perturbedA p N ΔW 1 0 := by
      linear_combination hrow1 - perturbedA p N ΔW 1 0 * hrow0
    have hA10 : perturbedA p N ΔW 1 0 = 1 + p.δ - ΔW 1 0 := by
      rw [perturbedA_off p N ΔW (by decide : (1 : Fin 2) ≠ 0), h10]
      ring
    have hhi : ΔW 1 0 ≤ η := (abs_le.mp (hΔ.2 1 0 (by decide))).2
    have hneg : 1 - perturbedA p N ΔW 1 0 < 0 := by linarith
    have hpos_lhs : 0 < (1 - perturbedA p N ΔW 0 1 * perturbedA p N ΔW 1 0) * x 1 :=
      mul_pos hdet_pos (hx_pos 1)
    linarith

/-! ### Self-Contained Wielandt / Collatz–Wielandt Lower Bound for Positive Matrices -/

/-- **Collatz–Wielandt / Perron–Frobenius Lower Bound (Wielandt 1950 Elementary Proof):**
Every entrywise strictly positive `d × d` real matrix `M` (`d ≥ 1`) whose row sums are all
at least `c` admits a real eigenvalue `ρ ≥ c` with a nonnegative nonzero eigenvector `x`. -/
theorem collatz_wielandt_lower_bound {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (hM_pos : ∀ i j, 0 < M i j)
    (hrow_ge : ∀ i, c ≤ ∑ j : Fin d, M i j) :
    ∃ (ρ : ℝ) (x : Fin d → ℝ),
      c ≤ ρ ∧ x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ M.mulVec x = ρ • x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty := by
    have : NeZero d := ⟨by omega⟩
    exact Finset.univ_nonempty
  -- Probability simplex Δ = {x ≥ 0 | ∑ x_i = 1} is compact.
  let Δ : Set (Fin d → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin d, x i = 1}
  have hΔ_compact : IsCompact Δ := by
    let B : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
    have hB_compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
    have hΔ_sub : Δ ⊆ B := by
      intro x hx i _
      refine ⟨hx.1 i, ?_⟩
      calc
        x i ≤ ∑ j : Fin d, x j :=
          Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
        _ = 1 := hx.2
    have hΔ_closed : IsClosed Δ := by
      have heq : Δ = (⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i}) ∩
          {x : Fin d → ℝ | ∑ i : Fin d, x i = 1} := by
        ext x; simp [Δ]
      rw [heq]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      · exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const
    exact hB_compact.of_isClosed_subset hΔ_closed hΔ_sub
  -- Collatz-Wielandt feasible set Λ = {r : ℝ | ∃ x ∈ Δ, M x ≥ r x}.
  let Λ : Set ℝ := {r | ∃ x ∈ Δ, ∀ i, r * x i ≤ M.mulVec x i}
  have hc_mem : c ∈ Λ := by
    let u : Fin d → ℝ := fun _ => 1 / (d : ℝ)
    have hu_mem : u ∈ Δ := by
      refine ⟨fun _ => div_nonneg zero_le_one (le_of_lt hd_pos), ?_⟩
      simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (ne_of_gt hd_pos)
    refine ⟨u, hu_mem, fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct, u, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow_ge i) (div_nonneg zero_le_one (le_of_lt hd_pos))
  have hΛ_ne : Λ.Nonempty := ⟨c, hc_mem⟩
  have hΛ_bdd : BddAbove Λ := by
    refine ⟨∑ i : Fin d, ∑ j : Fin d, M i j, ?_⟩
    rintro r ⟨x, hxΔ, hrx⟩
    have hsum1 : r ≤ ∑ i : Fin d, M.mulVec x i := by
      calc
        r = r * ∑ i : Fin d, x i := by rw [hxΔ.2, mul_one]
        _ = ∑ i : Fin d, r * x i := Finset.mul_sum Finset.univ x r
        _ ≤ ∑ i : Fin d, M.mulVec x i := Finset.sum_le_sum fun i _ => hrx i
    have hsum2 : ∑ i : Fin d, M.mulVec x i ≤ ∑ i : Fin d, ∑ j : Fin d, M i j := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hxj_le : x j ≤ 1 := by
        calc
          x j ≤ ∑ ℓ : Fin d, x ℓ :=
            Finset.single_le_sum (fun ℓ _ => hxΔ.1 ℓ) (Finset.mem_univ j)
          _ = 1 := hxΔ.2
      nlinarith [hM_pos i j]
    linarith
  let ρ : ℝ := sSup Λ
  have hρ_ge_c : c ≤ ρ := le_csSup hΛ_bdd hc_mem
  -- Achieve ρ on Δ via a maximizing sequence and compactness of Δ.
  have hseq_exists : ∀ n : ℕ, ∃ r ∈ Λ, ρ - 1 / ((n : ℝ) + 1) < r := by
    intro n
    have hlt : ρ - 1 / ((n : ℝ) + 1) < sSup Λ := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact (lt_csSup_iff hΛ_bdd hΛ_ne).mp hlt
  choose rseq hrseq_mem hrseq_gt using hseq_exists
  choose xseq hxseq_mem hxseq_ineq using hrseq_mem
  obtain ⟨x, hxΔ, φ, hφ_mono, hx_tendsto⟩ := hΔ_compact.tendsto_subseq hxseq_mem
  have hr_tendsto : Filter.Tendsto (fun n => rseq (φ n)) Filter.atTop (nhds ρ) := by
    have hlo : Filter.Tendsto (fun n : ℕ => ρ - 1 / (((φ n : ℕ) : ℝ) + 1)) Filter.atTop (nhds ρ) := by
      have hinv : Filter.Tendsto (fun n : ℕ => 1 / (((φ n : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun n : ℕ => ((φ n : ℕ) : ℝ) + 1) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop) tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hnat
      simpa using tendsto_const_nhds.sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun n => le_of_lt (hrseq_gt (φ n)))
      (fun n => le_csSup hΛ_bdd ⟨xseq (φ n), hxseq_mem (φ n), hxseq_ineq (φ n)⟩)
  have hMx_ge : ∀ i : Fin d, ρ * x i ≤ M.mulVec x i := by
    intro i
    have hlhs_t : Filter.Tendsto (fun n => rseq (φ n) * xseq (φ n) i) Filter.atTop
        (nhds (ρ * x i)) :=
      hr_tendsto.mul (((continuous_apply i).tendsto x).comp hx_tendsto)
    have hrow_cont : Continuous (fun v : Fin d → ℝ => M.mulVec v i) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
    have hrhs_t : Filter.Tendsto (fun n => M.mulVec (xseq (φ n)) i) Filter.atTop
        (nhds (M.mulVec x i)) :=
      (hrow_cont.tendsto x).comp hx_tendsto
    exact le_of_tendsto_of_tendsto hlhs_t hrhs_t
      (Filter.Eventually.of_forall fun n => hxseq_ineq (φ n) i)
  -- Nonzero witness for x ∈ Δ.
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hsum0 := hxΔ.2
    rw [hx0] at hsum0
    simp at hsum0
  -- Wielandt positivity boost: prove M *ᵥ x = ρ • x.
  have hMx_eq : M.mulVec x = ρ • x := by
    by_contra hne
    have hex_strict : ∃ k0 : Fin d, ρ * x k0 < M.mulVec x k0 := by
      by_contra hall
      push Not at hall
      apply hne
      funext i
      exact le_antisymm (hall i) (hMx_ge i)
    obtain ⟨k0, hk0⟩ := hex_strict
    let y : Fin d → ℝ := M.mulVec x - ρ • x
    have hy_nn : ∀ j : Fin d, 0 ≤ y j := fun j => by
      dsimp [y]; linarith [hMx_ge j]
    have hy_k0_pos : 0 < y k0 := by
      dsimp [y]; linarith
    let z : Fin d → ℝ := M.mulVec x
    -- Every entry of z = M x is strictly positive (since x ∈ Δ has a positive coordinate).
    have hz_pos : ∀ i : Fin d, 0 < z i := by
      intro i
      have hex_j : ∃ j0 : Fin d, 0 < x j0 := by
        by_contra hall
        push Not at hall
        have hx0 : ∀ j : Fin d, x j = 0 := fun j => le_antisymm (hall j) (hxΔ.1 j)
        have hsum := hxΔ.2
        simp [hx0] at hsum
      obtain ⟨j0, hj0⟩ := hex_j
      have hterm : 0 < M i j0 * x j0 := mul_pos (hM_pos i j0) hj0
      have hle : M i j0 * x j0 ≤ ∑ j : Fin d, M i j * x j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hM_pos i j)) (hxΔ.1 j))
          (Finset.mem_univ j0)
      dsimp [z, Matrix.mulVec, dotProduct]
      linarith
    -- Every entry of M z - ρ z = M y is strictly positive.
    have hMz_gt : ∀ i : Fin d, ρ * z i < M.mulVec z i := by
      intro i
      have hdiff : M.mulVec z i - ρ * z i = M.mulVec y i := by
        have hlin : M.mulVec y = M.mulVec z - ρ • z := by
          dsimp [y, z]
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
        have := congr_fun hlin i
        simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using this.symm
      have hMy_pos : 0 < M.mulVec y i := by
        have hterm : 0 < M i k0 * y k0 := mul_pos (hM_pos i k0) hy_k0_pos
        have hle : M i k0 * y k0 ≤ ∑ j : Fin d, M i j * y j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hM_pos i j)) (hy_nn j))
            (Finset.mem_univ k0)
        dsimp [Matrix.mulVec, dotProduct]
        linarith
      linarith
    -- Pick uniform margin δ = min_i (M z i - ρ z i) / z i > 0.
    let gap : Fin d → ℝ := fun i => (M.mulVec z i - ρ * z i) / z i
    let δ : ℝ := Finset.univ.inf' hne_fin gap
    have hδ_pos : 0 < δ := by
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' hne_fin gap
      rw [show δ = gap i0 from hi0]
      exact div_pos (by linarith [hMz_gt i0]) (hz_pos i0)
    have hMz_ge_boost : ∀ i : Fin d, (ρ + δ) * z i ≤ M.mulVec z i := by
      intro i
      have hle : δ ≤ gap i := Finset.inf'_le gap (Finset.mem_univ i)
      dsimp [gap] at hle
      have hmul := (le_div_iff₀ (hz_pos i)).mp hle
      linarith
    -- Normalize z into Δ to produce ρ + δ ∈ Λ, contradicting ρ = sSup Λ.
    let Sz : ℝ := ∑ i : Fin d, z i
    have hSz_pos : 0 < Sz := Finset.sum_pos (fun i _ => hz_pos i) hne_fin
    let z' : Fin d → ℝ := (1 / Sz) • z
    have hz'_mem : z' ∈ Δ := by
      refine ⟨fun i => mul_nonneg (div_nonneg zero_le_one (le_of_lt hSz_pos))
        (le_of_lt (hz_pos i)), ?_⟩
      simp only [z', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact one_div_mul_cancel (ne_of_gt hSz_pos)
    have hboost_mem : ρ + δ ∈ Λ := by
      refine ⟨z', hz'_mem, fun i => ?_⟩
      have hlin : M.mulVec z' i = (1 / Sz) * M.mulVec z i := by
        dsimp [z']
        rw [Matrix.mulVec_smul]
        rfl
      rw [hlin]
      dsimp [z']
      have h1 : (ρ + δ) * ((1 / Sz) * z i) = (1 / Sz) * ((ρ + δ) * z i) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hMz_ge_boost i) (div_nonneg zero_le_one (le_of_lt hSz_pos))
    have hle_sup : ρ + δ ≤ ρ := le_csSup hΛ_bdd hboost_mem
    linarith
  exact ⟨ρ, x, hρ_ge_c, hx_ne, hxΔ.1, hMx_eq⟩

/-- **Trace–Spectral Contradiction:**
If an entrywise strictly positive `d × d` real matrix `M` (`d ≥ 1`) has all row sums `≥ c` and
`M.trace < c`, then `M` cannot be positive-stable. -/
theorem not_posStable_of_pos_rowSum_gt_trace {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (hM_pos : ∀ i j, 0 < M i j)
    (hrow_ge : ∀ i, c ≤ ∑ j : Fin d, M i j)
    (htrace : M.trace < c) :
    ¬ PosStable M := by
  intro hPos
  obtain ⟨ρ, x, hρ_ge_c, hx_ne, _, hMx⟩ := collatz_wielandt_lower_bound hd M c hM_pos hrow_ge
  let MC : Matrix (Fin d) (Fin d) ℂ := M.map (algebraMap ℝ ℂ)
  let xC : Fin d → ℂ := fun i => (x i : ℂ)
  have hxC_ne : xC ≠ 0 := by
    intro h0
    apply hx_ne
    funext i
    exact Complex.ofReal_eq_zero.mp (congr_fun h0 i)
  have hMCx : MC.mulVec xC = (ρ : ℂ) • xC := by
    funext i
    simp only [MC, xC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.smul_apply, smul_eq_mul]
    have hi := congr_fun hMx i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    calc
      ∑ j : Fin d, (M i j : ℂ) * (x j : ℂ)
          = ((∑ j : Fin d, M i j * x j : ℝ) : ℂ) := by push_cast; rfl
      _ = ((ρ * x i : ℝ) : ℂ) := by rw [hi]
      _ = (ρ : ℂ) * (x i : ℂ) := by push_cast; rfl
  -- Hence (ρ : ℂ) is a root of MC.charpoly.
  have hroot : MC.charpoly.IsRoot (ρ : ℂ) := by
    change MC.charpoly.eval (ρ : ℂ) = 0
    rw [Matrix.eval_charpoly]
    have hmat_zero : (Matrix.scalar (Fin d) (ρ : ℂ) - MC).mulVec xC = 0 := by
      rw [Matrix.sub_mulVec, hMCx]
      funext i
      simp [Matrix.scalar_apply]
    have hdet0 : (Matrix.scalar (Fin d) (ρ : ℂ) - MC).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨xC, hxC_ne, hmat_zero⟩
    simpa [Matrix.charmatrix, Matrix.map_sub, Matrix.scalar_apply] using hdet0
  have hmem : (ρ : ℂ) ∈ MC.charpoly.roots :=
    (Polynomial.mem_roots MC.charpoly_monic.ne_zero).mpr hroot
  -- Use trace = sum of roots of charpoly over ℂ.
  have htr_sum : MC.trace = MC.charpoly.roots.sum := Matrix.trace_eq_sum_roots_charpoly MC
  have hsplit : MC.charpoly.roots = (ρ : ℂ) ::ₘ (MC.charpoly.roots.erase (ρ : ℂ)) :=
    (Multiset.cons_erase hmem).symm
  rw [hsplit, Multiset.sum_cons] at htr_sum
  have htr_re : M.trace = ρ + ((MC.charpoly.roots.erase (ρ : ℂ)).map Complex.re).sum := by
    have hre := congr_arg Complex.re htr_sum
    have hlhs : MC.trace.re = M.trace := by
      simp [MC, Matrix.trace, Matrix.diag, Complex.re_sum]
    have hrhs : ((ρ : ℂ) + (MC.charpoly.roots.erase (ρ : ℂ)).sum).re =
        ρ + ((MC.charpoly.roots.erase (ρ : ℂ)).map Complex.re).sum := by
      rw [Complex.add_re, Complex.ofReal_re]
      congr 1
      induction (MC.charpoly.roots.erase (ρ : ℂ)) using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [Complex.add_re, ih]
    linarith
  -- Every remaining root has strictly positive real part by PosStable M.
  have hrest_nn : 0 ≤ ((MC.charpoly.roots.erase (ρ : ℂ)).map Complex.re).sum := by
    apply Multiset.sum_nonneg
    intro r hr
    rw [Multiset.mem_map] at hr
    obtain ⟨μ, hμ_erase, rfl⟩ := hr
    have hμ_mem : μ ∈ MC.charpoly.roots := Multiset.mem_of_mem_erase hμ_erase
    have hμ_root : MC.charpoly.IsRoot μ :=
      (Polynomial.mem_roots MC.charpoly_monic.ne_zero).mp hμ_mem
    exact le_of_lt (hPos.charpoly_root_re_pos hμ_root)
  linarith

/-! ### Corollary 4.2: Low-In-Degree Digraph Exclusion -/

/-- **Corollary 4.2 (Low-In-Degree Digraph Exclusion):**
If every vertex `i ∈ Fin d` has at most `Δ_in` incoming edges (`N i j = 0` for `j ≠ i`) and
`d ≥ Δ_in + 2`, then `perturbedA p N ΔW` is not positive-stable whenever
`η < min (((d - 1 - Δ_in) δ - Δ_in ε) / (d - 1), 1 - ε)`. -/
theorem low_indegree_exclusion {d Δ_in : ℕ} (hΔ_in : 1 ≤ Δ_in) (hd : Δ_in + 2 ≤ d)
    (p : LegalParams) (N ΔW : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (hN : IsNonEdgeMatrix N)
    (hindeg : ∀ i : Fin d, ((Finset.univ.erase i).filter (fun j => N i j = 0)).card ≤ Δ_in)
    (hΔ : ValidPerturb ΔW η) (hη_lt_1e : η < 1 - p.ε)
    (hη_bound : η < (((d : ℝ) - 1 - (Δ_in : ℝ)) * p.δ - (Δ_in : ℝ) * p.ε) / ((d : ℝ) - 1)) :
    ¬ PosStable (perturbedA p N ΔW) := by
  have hd1 : 1 ≤ d := by omega
  have hdR_sub : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
    linarith
  have hη_mul : ((d : ℝ) - 1) * η < ((d : ℝ) - 1 - (Δ_in : ℝ)) * p.δ - (Δ_in : ℝ) * p.ε := by
    rwa [lt_div_iff₀ hdR_sub, mul_comm] at hη_bound
  let c : ℝ := (d : ℝ) + ((d : ℝ) - 1 - (Δ_in : ℝ)) * p.δ - (Δ_in : ℝ) * p.ε - ((d : ℝ) - 1) * η
  have hM_pos : ∀ i j : Fin d, 0 < perturbedA p N ΔW i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [perturbedA_off p N ΔW hij]
      have hN_nn : 0 ≤ N i j := by rcases hN.2 i j with h0 | h1 <;> linarith
      have hmul_nn : 0 ≤ (p.δ + p.ε) * N i j := mul_nonneg (le_of_lt p.hδ_add_ε_pos) hN_nn
      have hhi : ΔW i j ≤ η := (abs_le.mp (hΔ.2 i j hij)).2
      linarith
  have hrow_ge : ∀ i : Fin d, c ≤ ∑ j : Fin d, perturbedA p N ΔW i j := by
    intro i
    -- Split sum into diagonal i and off-diagonal j ∈ univ.erase i.
    rw [← Finset.add_sum_erase Finset.univ (fun j => perturbedA p N ΔW i j) (Finset.mem_univ i),
      perturbedA_diag]
    have hoff_ge :
        ∑ j ∈ Finset.univ.erase i, ((1 - p.ε - η) + (p.δ + p.ε) * N i j) ≤
        ∑ j ∈ Finset.univ.erase i, perturbedA p N ΔW i j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [perturbedA_off p N ΔW hij]
      have hhi : ΔW i j ≤ η := (abs_le.mp (hΔ.2 i j hij)).2
      linarith
    -- Count non-edges in row i: at least d - 1 - Δ_in.
    have hN_sum_ge : ((d : ℝ) - 1 - (Δ_in : ℝ)) ≤ ∑ j ∈ Finset.univ.erase i, N i j := by
      let S0 := (Finset.univ.erase i).filter (fun j => N i j = 0)
      let S1 := (Finset.univ.erase i).filter (fun j => ¬ N i j = 0)
      have hsum_split :
          ∑ j ∈ Finset.univ.erase i, N i j = (∑ j ∈ S0, N i j) + (∑ j ∈ S1, N i j) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j => N i j = 0)
          (fun j => N i j)).symm
      have hS0_zero : ∑ j ∈ S0, N i j = 0 :=
        Finset.sum_eq_zero fun j hj => (Finset.mem_filter.mp hj).2
      have hS1_one : ∑ j ∈ S1, N i j = (S1.card : ℝ) := by
        have hcongr : ∀ j ∈ S1, N i j = 1 := fun j hj =>
          (hN.2 i j).resolve_left (Finset.mem_filter.mp hj).2
        rw [Finset.sum_congr rfl hcongr]
        simp
      have hcard_sum : S0.card + S1.card = d - 1 := by
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro j hj0 hj1
          exact (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj0).2
        have hunion : S0 ∪ S1 = Finset.univ.erase i := by
          ext j
          simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hS0_le : S0.card ≤ Δ_in := hindeg i
      have hS1_ge_nat : d - 1 - Δ_in ≤ S1.card := by omega
      have hS1_ge : ((d : ℝ) - 1 - (Δ_in : ℝ)) ≤ (S1.card : ℝ) := by
        have hcast : ((d - 1 - Δ_in : ℕ) : ℝ) ≤ (S1.card : ℝ) := by exact_mod_cast hS1_ge_nat
        have hsub : ((d - 1 - Δ_in : ℕ) : ℝ) = (d : ℝ) - 1 - (Δ_in : ℝ) := by
          rw [Nat.cast_sub (by omega : Δ_in ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        linarith
      rw [hsum_split, hS0_zero, zero_add, hS1_one]
      exact hS1_ge
    have hcard_erase : ((Finset.univ.erase i).card : ℝ) = (d : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hd1, Nat.cast_one]
    have heval :
        ∑ j ∈ Finset.univ.erase i, ((1 - p.ε - η) + (p.δ + p.ε) * N i j) =
        ((d : ℝ) - 1) * (1 - p.ε - η) + (p.δ + p.ε) * ∑ j ∈ Finset.univ.erase i, N i j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase, ← Finset.mul_sum]
    have hmul_N :
        (p.δ + p.ε) * ((d : ℝ) - 1 - (Δ_in : ℝ)) ≤
        (p.δ + p.ε) * ∑ j ∈ Finset.univ.erase i, N i j :=
      mul_le_mul_of_nonneg_left hN_sum_ge (le_of_lt p.hδ_add_ε_pos)
    dsimp [c]
    linarith
  have htrace : (perturbedA p N ΔW).trace < c := by
    rw [perturbedA_trace]
    dsimp [c]
    linarith
  exact not_posStable_of_pos_rowSum_gt_trace hd1 (perturbedA p N ΔW) c hM_pos hrow_ge htrace

/-- Monotonicity lemma for Corollary 4.2: the bound `((d - 1 - Δ_in) δ - Δ_in ε) / (d - 1)` is
minimized over all `d ≥ Δ_in + 2` at `d = Δ_in + 2`, giving `(δ - Δ_in ε) / (Δ_in + 1)`. -/
lemma low_indegree_threshold_mono {d Δ_in : ℕ} (hd : Δ_in + 2 ≤ d) (p : LegalParams) :
    (p.δ - (Δ_in : ℝ) * p.ε) / ((Δ_in : ℝ) + 1) ≤
      (((d : ℝ) - 1 - (Δ_in : ℝ)) * p.δ - (Δ_in : ℝ) * p.ε) / ((d : ℝ) - 1) := by
  have hdR : (Δ_in : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hden1 : (0 : ℝ) < (Δ_in : ℝ) + 1 := by positivity
  have hden2 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hδε : 0 < p.δ + p.ε := p.hδ_add_ε_pos
  have hdiff : (0 : ℝ) ≤ (d : ℝ) - (Δ_in : ℝ) - 2 := by linarith
  have hΔ_ge : (0 : ℝ) ≤ (Δ_in : ℝ) := by positivity
  have hid :
      (((d : ℝ) - 1 - (Δ_in : ℝ)) * p.δ - (Δ_in : ℝ) * p.ε) * ((Δ_in : ℝ) + 1) -
      (p.δ - (Δ_in : ℝ) * p.ε) * ((d : ℝ) - 1) =
      (Δ_in : ℝ) * ((d : ℝ) - (Δ_in : ℝ) - 2) * (p.δ + p.ε) := by
    ring
  have hnn : 0 ≤ (Δ_in : ℝ) * ((d : ℝ) - (Δ_in : ℝ) - 2) * (p.δ + p.ε) :=
    mul_nonneg (mul_nonneg hΔ_ge hdiff) (le_of_lt hδε)
  linarith

/-! ### Theorem 4.1(a) / Theorem 3(a): Dimension-Free Global Exclusion on `C_k` -/

/-- **Theorem 4.1(a) / Theorem 3(a) (Dimension-Free Global CPG Exclusion on `C_k`):**
For every directed `k`-cycle `C_k` (`k ≥ 3`), every legal parameter pair `(ε, δ)`, and every
no-autapse perturbation `ΔW` with `0 ≤ η < η_CPG(ε, δ) = min(ε, (δ - ε)/2, 1 - ε)`,
NO nonempty subset `τ ⊆ Fin k` among all `2^k - 1` subsets supports a linearly stable fixed
point of the perturbed CTLN. -/
theorem cycle_cpg_global_exclusion {k : ℕ} (hk : 3 ≤ k) (p : LegalParams)
    (ΔW : Matrix (Fin k) (Fin k) ℝ) (η : ℝ)
    (hΔ : ValidPerturb ΔW η) (hη0 : 0 ≤ η) (hη : η < etaCPG p) :
    ∀ τ : Finset (Fin k), τ.Nonempty → ¬ SupportsStableFP p (cycleNonEdge k) ΔW τ := by
  intro τ hτ_ne hFP
  have hη_lt_ε : η < p.ε := lt_of_lt_of_le hη (min_le_left _ _)
  have hη_lt_half : η < (p.δ - p.ε) / 2 :=
    lt_of_lt_of_le hη (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη_lt_1e : η < 1 - p.ε :=
    lt_of_lt_of_le hη (le_trans (min_le_right _ _) (min_le_right _ _))
  have hη_lt_δ : η < p.δ := by linarith [p.hε_pos, p.hε_lt_δ]
  -- Unpack SupportsStableFP on d = τ.card.
  dsimp only [SupportsStableFP] at hFP
  set d := τ.card
  set e : Fin d ≃ τ := (Fintype.equivFinOfCardEq (Fintype.card_coe τ)).symm
  set Nτ : Matrix (Fin d) (Fin d) ℝ := fun a b => cycleNonEdge k (e a).1 (e b).1
  set ΔWτ : Matrix (Fin d) (Fin d) ℝ := fun a b => ΔW (e a).1 (e b).1
  obtain ⟨x, hx_pos, hx_eq, hoff_neg, hPos⟩ := hFP
  have hΔτ : ValidPerturb ΔWτ η := by
    refine ⟨fun a => hΔ.1 (e a).1, fun a b hab => ?_⟩
    apply hΔ.2 (e a).1 (e b).1
    intro heq
    apply hab
    exact e.injective (Subtype.ext heq)
  have hNτ_valid : IsNonEdgeMatrix Nτ := by
    refine ⟨fun a => (cycleNonEdge_isNonEdgeMatrix k).1 (e a).1,
      fun a b => (cycleNonEdge_isNonEdgeMatrix k).2 (e a).1 (e b).1⟩
  have hd_pos : 1 ≤ d := Finset.card_pos.mpr hτ_ne
  -- Case split on d = 1, d = 2, or d ≥ 3.
  by_cases hd1 : d = 1
  · -- Case d = 1: τ = {j}, use outgoing edge j → i (i ∉ τ).
    let a0 : Fin d := ⟨0, by omega⟩
    let j : Fin k := (e a0).1
    have hj_mem : j ∈ τ := (e a0).2
    have hτ_eq : τ = {j} := by
      have hsub : ({j} : Finset (Fin k)) ⊆ τ := Finset.singleton_subset_iff.mpr hj_mem
      exact (Finset.eq_of_subset_of_card_le hsub (by simp [d, hd1])).symm
    obtain ⟨i, hij, hNij⟩ := cycleNonEdge_has_outEdge hk j
    have hi_not_mem : i ∉ τ := by rw [hτ_eq]; simp [hij]
    -- Solve 1×1 system: x a0 = 1.
    have hx_a0 : x a0 = 1 := by
      have h0 := congr_fun hx_eq a0
      simp only [Matrix.mulVec, dotProduct] at h0
      have huniv : (Finset.univ : Finset (Fin d)) = {a0} := by
        ext a
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Fin.ext
        have ha : a.val < d := a.isLt
        omega
      rw [huniv, Finset.sum_singleton, perturbedA_diag, one_mul] at h0
      exact h0
    have hneg := hoff_neg i hi_not_mem
    have huniv : (Finset.univ : Finset (Fin d)) = {a0} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext
      have ha : a.val < d := a.isLt
      omega
    rw [huniv, Finset.sum_singleton, hx_a0] at hneg
    change 1 + ((-1 + p.ε - (p.δ + p.ε) * cycleNonEdge k i j) + ΔW i j) * 1 < 0 at hneg
    rw [hNij, mul_zero, sub_zero] at hneg
    have hpos := cpg_exclude_size_one p η (ΔW i j) (hΔ.2 i j hij) hη_lt_ε
    linarith
  · by_cases hd2 : d = 2
    · -- Case d = 2: transport to Fin 2 and apply cpg_exclude_size_two.
      let equiv2 : Fin 2 ≃ Fin d := finCongr hd2.symm
      let N2 : Matrix (Fin 2) (Fin 2) ℝ := fun u v => Nτ (equiv2 u) (equiv2 v)
      let ΔW2 : Matrix (Fin 2) (Fin 2) ℝ := fun u v => ΔWτ (equiv2 u) (equiv2 v)
      let x2 : Fin 2 → ℝ := fun u => x (equiv2 u)
      have hne_01 : (e (equiv2 0)).1 ≠ (e (equiv2 1)).1 := by
        intro heq
        have h01 : equiv2 0 = equiv2 1 := e.injective (Subtype.ext heq)
        have : (0 : Fin 2) = 1 := equiv2.injective h01
        exact absurd this (by decide)
      have hnonedge2 : N2 0 1 = 1 ∨ N2 1 0 = 1 :=
        cycleNonEdge_no_bidir hk hne_01
      have hΔ2 : ValidPerturb ΔW2 η :=
        ⟨fun u => hΔτ.1 (equiv2 u), fun u v huv =>
          hΔτ.2 (equiv2 u) (equiv2 v) (fun h => huv (equiv2.injective h))⟩
      have hx2_pos : ∀ u : Fin 2, 0 < x2 u := fun u => hx_pos (equiv2 u)
      have hA2_eq : ∀ u v : Fin 2,
          perturbedA p N2 ΔW2 u v = perturbedA p Nτ ΔWτ (equiv2 u) (equiv2 v) := by
        intro u v
        by_cases huv : u = v
        · subst huv; simp
        · have heuv : equiv2 u ≠ equiv2 v := fun h => huv (equiv2.injective h)
          rw [perturbedA_off p N2 ΔW2 huv, perturbedA_off p Nτ ΔWτ heuv]
      have hx2_eq : (perturbedA p N2 ΔW2).mulVec x2 = fun _ => 1 := by
        funext u
        have hu := congr_fun hx_eq (equiv2 u)
        simp only [Matrix.mulVec, dotProduct] at hu ⊢
        rw [← hu]
        calc
          ∑ v : Fin 2, perturbedA p N2 ΔW2 u v * x2 v
              = ∑ v : Fin 2, perturbedA p Nτ ΔWτ (equiv2 u) (equiv2 v) * x (equiv2 v) :=
                Finset.sum_congr rfl fun v _ => by rw [hA2_eq u v]
          _ = ∑ b : Fin d, perturbedA p Nτ ΔWτ (equiv2 u) b * x b :=
                Fintype.sum_equiv equiv2 _ _ fun _ => rfl
      have hPos2 : PosStable (perturbedA p N2 ΔW2) := by
        intro μ v hv hmul
        let w : Fin d → ℂ := fun b => v (equiv2.symm b)
        have hw_ne : w ≠ 0 := by
          intro hw0
          apply hv
          funext u
          have := congr_fun hw0 (equiv2 u)
          simpa [w] using this
        have hw_mul : ((perturbedA p Nτ ΔWτ).map (algebraMap ℝ ℂ)).mulVec w = μ • w := by
          funext b
          have hu := congr_fun hmul (equiv2.symm b)
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
            Pi.smul_apply, smul_eq_mul] at hu ⊢
          rw [← hu]
          have hstep :
              ∑ c : Fin d, (perturbedA p Nτ ΔWτ b c : ℂ) * w c =
              ∑ u : Fin 2, (perturbedA p Nτ ΔWτ b (equiv2 u) : ℂ) * v u := by
            symm
            exact Fintype.sum_equiv equiv2 _ _ fun u => by simp [w]
          rw [hstep]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hb : equiv2 (equiv2.symm b) = b := equiv2.apply_symm_apply b
          rw [hA2_eq (equiv2.symm b) u, hb]
        exact hPos μ w hw_ne hw_mul
      exact cpg_exclude_size_two p N2 ΔW2 η hnonedge2 hΔ2 hη_lt_δ ⟨⟨x2, hx2_pos, hx2_eq⟩, hPos2⟩
    · -- Case d ≥ 3: apply Corollary 4.2 with Δ_in = 1.
      have hd3 : 1 + 2 ≤ d := by omega
      have hindeg1 : ∀ a : Fin d,
          ((Finset.univ.erase a).filter (fun b => Nτ a b = 0)).card ≤ 1 := by
        intro a
        rw [Finset.card_le_one]
        intro b₁ hb₁ b₂ hb₂
        simp only [Finset.mem_filter, Finset.mem_erase] at hb₁ hb₂
        have he1 : (e b₁).1 ≠ (e a).1 := fun h => hb₁.1.1 (e.injective (Subtype.ext h))
        have he2 : (e b₂).1 ≠ (e a).1 := fun h => hb₂.1.1 (e.injective (Subtype.ext h))
        have hval := cycleNonEdge_indeg_le_one (e a).1 (e b₁).1 (e b₂).1 he1 he2 hb₁.2 hb₂.2
        exact e.injective (Subtype.ext hval)
      have hmono := low_indegree_threshold_mono (Δ_in := 1) hd3 p
      have hη_d : η < (((d : ℝ) - 1 - ((1 : ℕ) : ℝ)) * p.δ - ((1 : ℕ) : ℝ) * p.ε) /
          ((d : ℝ) - 1) := by
        have hbase : (p.δ - ((1 : ℕ) : ℝ) * p.ε) / (((1 : ℕ) : ℝ) + 1) = (p.δ - p.ε) / 2 := by
          norm_num
        linarith
      exact low_indegree_exclusion (le_refl 1) hd3 p Nτ ΔWτ η hNτ_valid hindeg1 hΔτ hη_lt_1e hη_d hPos

/-! ### Theorem 4.1(b): Exact Spectral-Crossing Threshold at `C_3` -/

/-- Uniform off-diagonal perturbation `ΔW_{ij} = +η` (`i ≠ j`), `0` on the diagonal. -/
def unifPerturb (k : ℕ) (η : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => if i = j then 0 else η

/-- Primitive cube root of unity `ω = -1/2 + (√3 / 2) i`. -/
noncomputable def omega3 : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma omega3_sq : omega3 ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext
  · simp only [pow_two, Complex.mul_re, omega3]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [pow_two, Complex.mul_im, omega3]
    ring

private lemma omega3_cube : omega3 ^ 3 = 1 := by
  rw [pow_succ, omega3_sq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.one_re, omega3]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [Complex.mul_im, Complex.one_im, omega3]
    ring

/-- **Theorem 4.1(b) (Exact Sharpness / Spectral-Crossing Threshold at `C_3`):**
For `C_3` with uniform perturbation `ΔW_{ij} = +η` (`i ≠ j`):
1. The non-trivial eigenvalue `μ = 1 + (1 + δ - η) ω + (1 - ε - η) ω²` with eigenvector
   `v = (1, ω, ω²)` has exact real part `μ.re = η - (δ - ε)/2`, crossing zero at exact
   `η = (δ - ε)/2`.
2. For every `η < (3 + δ - ε)/2`, the symmetric fixed point `x^*_i = 1 / (3 + δ - ε - 2η) > 0`
   solves `Ã x^* = 1` (at the upper endpoint `η = (3 + δ - ε)/2`, the row sum vanishes and
   `Ã x = 1` has no solution).
3. For every `η` with `(δ - ε)/2 < η < (3 + δ - ε)/2`, `Ã` is `PosStable`, demonstrating
   the emergence of a linearly stable full-support fixed point immediately above `η = (δ - ε)/2`. -/
theorem c3_hopf_exactness (p : LegalParams) (η : ℝ) :
    let A := perturbedA p (cycleNonEdge 3) (unifPerturb 3 η)
    let μ : ℂ := 1 + ((1 + p.δ - η : ℝ) : ℂ) * omega3 + ((1 - p.ε - η : ℝ) : ℂ) * omega3 ^ 2
    let v : Fin 3 → ℂ := ![1, omega3, omega3 ^ 2]
    (v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)).mulVec v = μ • v ∧ μ.re = η - (p.δ - p.ε) / 2) ∧
    (η < (3 + p.δ - p.ε) / 2 →
      ∃ x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ A.mulVec x = (fun _ => 1)) ∧
    ((p.δ - p.ε) / 2 < η → η < (3 + p.δ - p.ε) / 2 → PosStable A) := by
  dsimp only
  set A := perturbedA p (cycleNonEdge 3) (unifPerturb 3 η)
  set μ : ℂ := 1 + ((1 + p.δ - η : ℝ) : ℂ) * omega3 + ((1 - p.ε - η : ℝ) : ℂ) * omega3 ^ 2
  set v : Fin 3 → ℂ := ![1, omega3, omega3 ^ 2]
  -- Explicit entries of A on C_3 (0 → 1 → 2 → 0):
  have hA00 : A 0 0 = 1 := perturbedA_diag _ _ _ 0
  have hA11 : A 1 1 = 1 := perturbedA_diag _ _ _ 1
  have hA22 : A 2 2 = 1 := perturbedA_diag _ _ _ 2
  have hA01 : A 0 1 = 1 + p.δ - η := by
    dsimp [A]; rw [perturbedA_off _ _ _ (by decide)]; simp [cycleNonEdge, unifPerturb]
  have hA02 : A 0 2 = 1 - p.ε - η := by
    dsimp [A]; rw [perturbedA_off _ _ _ (by decide)]; simp [cycleNonEdge, unifPerturb]
  have hA10 : A 1 0 = 1 - p.ε - η := by
    dsimp [A]; rw [perturbedA_off _ _ _ (by decide)]; simp [cycleNonEdge, unifPerturb]
  have hA12 : A 1 2 = 1 + p.δ - η := by
    dsimp [A]; rw [perturbedA_off _ _ _ (by decide)]; simp [cycleNonEdge, unifPerturb]
  have hA20 : A 2 0 = 1 + p.δ - η := by
    dsimp [A]; rw [perturbedA_off _ _ _ (by decide)]; simp [cycleNonEdge, unifPerturb]
  have hA21 : A 2 1 = 1 - p.ε - η := by
    dsimp [A]; rw [perturbedA_off _ _ _ (by decide)]; simp [cycleNonEdge, unifPerturb]
  have hμ_re : μ.re = η - (p.δ - p.ε) / 2 := by
    dsimp [μ]
    rw [omega3_sq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, omega3]
    ring
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = omega3 := rfl
  have hv2 : v 2 = omega3 ^ 2 := rfl
  refine ⟨⟨?_, ?_, hμ_re⟩, ?_, ?_⟩
  · intro h0
    have := congr_fun h0 0
    rw [hv0] at this
    exact one_ne_zero this
  · funext i
    match i with
    | 0 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
        Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul]
      rw [hA00, hA01, hA02, hv0, hv1, hv2]
      dsimp only [μ]
      push_cast; ring
    | 1 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
        Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul]
      rw [hA10, hA11, hA12, hv0, hv1, hv2]
      dsimp only [μ]
      have h3 : omega3 ^ 3 = 1 := omega3_cube
      push_cast
      linear_combination -(1 - (p.ε : ℂ) - (η : ℂ)) * h3
    | 2 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
        Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul]
      rw [hA20, hA21, hA22, hv0, hv1, hv2]
      dsimp only [μ]
      have h3 : omega3 ^ 3 = 1 := omega3_cube
      have h4 : omega3 ^ 4 = omega3 := by rw [pow_succ, h3, one_mul]
      push_cast
      linear_combination -(1 + (p.δ : ℂ) - (η : ℂ)) * h3 - (1 - (p.ε : ℂ) - (η : ℂ)) * h4
  · intro hη_hi
    let S := 3 + p.δ - p.ε - 2 * η
    have hS_pos : 0 < S := by dsimp [S]; linarith
    refine ⟨fun _ => 1 / S, fun _ => div_pos one_pos hS_pos, ?_⟩
    funext i
    match i with
    | 0 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hA00, hA01, hA02]
      have hcalc : 1 * (1 / S) + (1 + p.δ - η) * (1 / S) + (1 - p.ε - η) * (1 / S) = S * (1 / S) := by
        dsimp [S]; ring
      rw [hcalc]
      exact mul_one_div_cancel (ne_of_gt hS_pos)
    | 1 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hA10, hA11, hA12]
      have hcalc : (1 - p.ε - η) * (1 / S) + 1 * (1 / S) + (1 + p.δ - η) * (1 / S) = S * (1 / S) := by
        dsimp [S]; ring
      rw [hcalc]
      exact mul_one_div_cancel (ne_of_gt hS_pos)
    | 2 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hA20, hA21, hA22]
      have hcalc : (1 + p.δ - η) * (1 / S) + (1 - p.ε - η) * (1 / S) + 1 * (1 / S) = S * (1 / S) := by
        dsimp [S]; ring
      rw [hcalc]
      exact mul_one_div_cancel (ne_of_gt hS_pos)
  · -- Positive-stability for (δ - ε)/2 < η < (3 + δ - ε)/2:
    -- Evaluate det (λ I - A) explicitly as (λ - λ₀)(λ - μ)(λ - conj μ).
    intro hη_lo hη_hi lam w hw hmul
    let a : ℂ := ((1 + p.δ - η : ℝ) : ℂ)
    let b : ℂ := ((1 - p.ε - η : ℝ) : ℂ)
    let lam0 : ℂ := 1 + a + b
    let μbar : ℂ := starRingEnd ℂ μ
    have hdet0 : (Matrix.scalar (Fin 3) lam - A.map (algebraMap ℝ ℂ)).det = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨w, hw, ?_⟩
      rw [Matrix.sub_mulVec, hmul]
      funext i
      simp [Matrix.scalar_apply]
    have hdet_circ :
        (Matrix.scalar (Fin 3) lam - A.map (algebraMap ℝ ℂ)).det =
        (lam - 1) ^ 3 - a ^ 3 - b ^ 3 - 3 * a * b * (lam - 1) := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
        Complex.coe_algebraMap, hA00, hA01, hA02, hA10, hA11, hA12, hA20, hA21, hA22, a, b]
      norm_num
      push_cast
      ring
    have hfactor :
        (lam - 1) ^ 3 - a ^ 3 - b ^ 3 - 3 * a * b * (lam - 1) =
        (lam - lam0) * (lam - μ) * (lam - μbar) := by
      have hμ_eq : μ = 1 + a * omega3 + b * omega3 ^ 2 := rfl
      have hμbar_eq : μbar = 1 + a * omega3 ^ 2 + b * omega3 := by
        dsimp [μbar, μ, a, b]
        rw [map_add, map_add, map_one, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
          map_pow]
        have hconj_w : starRingEnd ℂ omega3 = omega3 ^ 2 := by
          rw [omega3_sq]
          apply Complex.ext <;> simp [omega3]
        have hconj_w2 : (starRingEnd ℂ omega3) ^ 2 = omega3 := by
          rw [hconj_w, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, omega3_cube, one_mul, pow_one]
        rw [hconj_w2, hconj_w]
      have hsum_w : omega3 + omega3 ^ 2 = -1 := by
        rw [omega3_sq]
        apply Complex.ext <;> simp [omega3]
      have h3 : omega3 ^ 3 = 1 := omega3_cube
      have h4 : omega3 ^ 4 = omega3 := by rw [pow_succ, h3, one_mul]
      rw [hμ_eq, hμbar_eq]
      dsimp [lam0]
      have hquad : (lam - (1 + a * omega3 + b * omega3 ^ 2)) *
          (lam - (1 + a * omega3 ^ 2 + b * omega3)) =
          (lam - 1) ^ 2 + (a + b) * (lam - 1) + (a ^ 2 - a * b + b ^ 2) := by
        linear_combination
          -(lam - 1) * (a + b) * hsum_w + (a ^ 2 + b ^ 2) * h3 +
          a * b * h4 + a * b * hsum_w
      linear_combination -(lam - (1 + a + b)) * hquad
    rw [hdet_circ, hfactor] at hdet0
    rcases mul_eq_zero.mp hdet0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hlam : lam = lam0 := sub_eq_zero.mp h1
        rw [hlam]
        dsimp [lam0, a, b]
        linarith
      · have hlam : lam = μ := sub_eq_zero.mp h2
        rw [hlam, hμ_re]
        linarith
    · have hlam : lam = μbar := sub_eq_zero.mp h3
      rw [hlam]
      dsimp [μbar]
      rw [hμ_re]
      linarith

/-! ### Corollary 4.3: Optimal CPG Parameter Design Law (`δ = 3ε`) -/

/-- Legal parameter constructor for the optimal CPG design `δ = 3ε` (`0 < ε ≤ 1/2`). -/
def optimalCPGParams (ε : ℝ) (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) : LegalParams where
  ε := ε
  δ := 3 * ε
  hε_pos := hε0
  hε_lt_one := by linarith
  hδ_pos := by linarith
  hq_gt_one := by nlinarith

/-- Legal parameter constructor for the literature default `δ = 2ε` (`0 < ε < 1/2`). -/
def defaultCPGParams (ε : ℝ) (hε0 : 0 < ε) (hε_lt_half : ε < 1 / 2) : LegalParams where
  ε := ε
  δ := 2 * ε
  hε_pos := hε0
  hε_lt_one := by linarith
  hδ_pos := by linarith
  hq_gt_one := by nlinarith

/-- **Corollary 4.3 (Optimal CPG Parameter Design Law):**
For any fixed `ε ∈ (0, 1/2]`:
1. Every legal parameter pair `(ε, δ)` satisfies `η_CPG(ε, δ) ≤ ε`.
2. Setting `δ = 3ε` attains the global maximum `η_CPG(ε, 3ε) = ε`.
3. For `ε ∈ (0, 1/2)`, the literature default `δ = 2ε` achieves only `η_CPG(ε, 2ε) = ε / 2`,
   so `δ = 3ε` exactly doubles the dimension-free noise tolerance. -/
theorem optimal_cpg_design_law (ε : ℝ) (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    (∀ p : LegalParams, p.ε = ε → etaCPG p ≤ ε) ∧
    etaCPG (optimalCPGParams ε hε0 hε_half) = ε ∧
    (∀ hε_lt : ε < 1 / 2,
      etaCPG (defaultCPGParams ε hε0 hε_lt) = ε / 2 ∧
      etaCPG (optimalCPGParams ε hε0 hε_half) = 2 * etaCPG (defaultCPGParams ε hε0 hε_lt)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [← hp]
    unfold etaCPG
    exact min_le_left _ _
  · unfold etaCPG optimalCPGParams
    simp only
    have h1 : (3 * ε - ε) / 2 = ε := by ring
    have h2 : ε ≤ 1 - ε := by linarith
    rw [h1, min_eq_left h2, min_self]
  · intro hε_lt
    have hdef : etaCPG (defaultCPGParams ε hε0 hε_lt) = ε / 2 := by
      unfold etaCPG defaultCPGParams
      simp only
      have h1 : (2 * ε - ε) / 2 = ε / 2 := by ring
      have h2 : ε / 2 ≤ 1 - ε := by linarith
      have h3 : ε / 2 ≤ ε := by linarith
      rw [h1, min_eq_left h2, min_eq_right h3]
    have hopt : etaCPG (optimalCPGParams ε hε0 hε_half) = ε := by
      unfold etaCPG optimalCPGParams
      simp only
      have h1 : (3 * ε - ε) / 2 = ε := by ring
      have h2 : ε ≤ 1 - ε := by linarith
      rw [h1, min_eq_left h2, min_self]
    exact ⟨hdef, by linarith⟩

end PerturbedCTLN
