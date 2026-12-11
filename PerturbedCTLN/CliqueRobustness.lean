import PerturbedCTLN.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Matrix

/-!
# Local Target-Free Clique Robustness Radius (Paper 4, Theorem 1)

This module formalizes **Theorem 1** (`thm:local_clique`) of Paper 4:

1. `clique_hurwitz_bound`: For `k ≥ 2`, `0 ≤ η < ε / (k - 1)`, and `ValidPerturb ΔW η`,
   `perturbedA p 0 ΔW` is positive-stable (`PosStable`) and nonsingular (`IsUnit det`),
   proved directly via the symmetric-part quadratic form and elementary AM-GM.
2. `clique_positivity_bound`: For `k ≥ 2`, `0 ≤ η < ε / (2k - 3)`, the unique solution `x`
   to `(perturbedA p 0 ΔW) *ᵥ x = 1` is strictly positive (`∀ i, 0 < x i`), proved via
   continuous 1D homotopy `t ↦ t • ΔW` and max/min row subtraction at the first zero crossing.
3. `clique_off_neuron_negativity`: For any off-clique neuron with non-neighbor set `R ⊆ Fin k`
   of size `1 ≤ r ≤ k`, under the exact quadratic bound (`1 ≤ r < k`) or linear bound (`r = k`),
   the off-neuron net input `1 + ∑ j, W̃_off j * x j` is strictly negative.
4. `clique_two_phase_hierarchy`: Establishes `η_pos(k) < η_Hurw(k)` for `k ≥ 3`,
   `η_off(k, 1) < η_pos(k)` and `η_pos(k) < η_off(k, k)` for all `k ≥ 2`.
5. `clique_exactness_witnesses`: Explicit adversarial perturbation matrices attaining exact
   equality at `η = η_pos(k)` (`x 0 = 0`) and at `η = η_off(k, r)` (`h_off = 0`).
-/

open Matrix BigOperators

namespace PerturbedCTLN

/-! ### Closed-Form Local Threshold Definitions -/

/-- Hurwitz eigenvalue stability threshold `η_Hurw(k) = ε / (k - 1)`. -/
noncomputable def etaHurw (p : LegalParams) (k : ℕ) : ℝ :=
  p.ε / ((k : ℝ) - 1)

/-- On-neuron support positivity threshold `η_pos(k) = ε / (2k - 3)`. -/
noncomputable def etaPos (p : LegalParams) (k : ℕ) : ℝ :=
  p.ε / (2 * (k : ℝ) - 3)

/-- Off-neuron invasion threshold `η_off(k, r)` from Theorem 1. -/
noncomputable def etaOff (p : LegalParams) (k r : ℕ) : ℝ :=
  if r = k then
    ((k : ℝ) * p.δ + ((k : ℝ) - 1) * p.ε) / (2 * (k : ℝ) - 1)
  else
    let B : ℝ := 2 * (r : ℝ) * p.ε + (r : ℝ) * (p.δ + p.ε) * (2 * (k : ℝ) - 2 * (r : ℝ) - 1)
    (-B + Real.sqrt (B ^ 2 + 4 * (2 * (r : ℝ) - 1) * p.ε * ((r : ℝ) * p.δ + ((r : ℝ) - 1) * p.ε))) /
      (2 * (2 * (r : ℝ) - 1))

/-- Exact off-neuron quadratic expression whose sign governs `1 ≤ r < k`. -/
def offQuad (p : LegalParams) (k r : ℕ) (η : ℝ) : ℝ :=
  (p.ε + η) * (p.ε + (2 * (r : ℝ) - 1) * η) -
    (r : ℝ) * (p.δ + p.ε) * (p.ε - (2 * (k : ℝ) - 2 * (r : ℝ) - 1) * η)

lemma offQuad_expand (p : LegalParams) (k r : ℕ) (η : ℝ) :
    offQuad p k r η =
      (2 * (r : ℝ) - 1) * η ^ 2 +
      (2 * (r : ℝ) * p.ε + (r : ℝ) * (p.δ + p.ε) * (2 * (k : ℝ) - 2 * (r : ℝ) - 1)) * η -
      p.ε * ((r : ℝ) * p.δ + ((r : ℝ) - 1) * p.ε) := by
  unfold offQuad
  ring

lemma etaOff_pos {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k) (p : LegalParams) :
    0 < etaOff p k r := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrkR : (r : ℝ) ≤ k := by exact_mod_cast hrk
  unfold etaOff
  split_ifs with h
  · have hnum : 0 < (k : ℝ) * p.δ + ((k : ℝ) - 1) * p.ε := by
      nlinarith [p.hδ_pos, p.hε_pos]
    have hden : 0 < 2 * (k : ℝ) - 1 := by linarith
    exact div_pos hnum hden
  · set B : ℝ := 2 * (r : ℝ) * p.ε + (r : ℝ) * (p.δ + p.ε) * (2 * (k : ℝ) - 2 * (r : ℝ) - 1)
    have hlt : r < k := lt_of_le_of_ne hrk h
    have hltR : (r : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    have hB_pos : 0 < B := by
      dsimp [B]
      have h1 : 0 < 2 * (r : ℝ) * p.ε := by nlinarith [p.hε_pos]
      have h2 : 0 < (r : ℝ) * (p.δ + p.ε) := mul_pos (by linarith) p.hδ_add_ε_pos
      have h3 : 0 < 2 * (k : ℝ) - 2 * (r : ℝ) - 1 := by linarith
      have h23 : 0 < (r : ℝ) * (p.δ + p.ε) * (2 * (k : ℝ) - 2 * (r : ℝ) - 1) := mul_pos h2 h3
      linarith
    have hC_pos : 0 < 4 * (2 * (r : ℝ) - 1) * p.ε * ((r : ℝ) * p.δ + ((r : ℝ) - 1) * p.ε) := by
      have h1 : 0 < 2 * (r : ℝ) - 1 := by linarith
      have h2 : 0 < (r : ℝ) * p.δ + ((r : ℝ) - 1) * p.ε := by nlinarith [p.hδ_pos, p.hε_pos]
      have h3 : 0 < 4 * (2 * (r : ℝ) - 1) * p.ε := mul_pos (mul_pos (by norm_num) h1) p.hε_pos
      exact mul_pos h3 h2
    have hsqrt_gt : B < Real.sqrt (B ^ 2 + 4 * (2 * (r : ℝ) - 1) * p.ε *
        ((r : ℝ) * p.δ + ((r : ℝ) - 1) * p.ε)) := by
      calc
        B = Real.sqrt (B ^ 2) := (Real.sqrt_sq (le_of_lt hB_pos)).symm
        _ < Real.sqrt (B ^ 2 + 4 * (2 * (r : ℝ) - 1) * p.ε *
              ((r : ℝ) * p.δ + ((r : ℝ) - 1) * p.ε)) :=
            Real.sqrt_lt_sqrt (sq_nonneg B) (by linarith)
    have hden : 0 < 2 * (2 * (r : ℝ) - 1) := by linarith
    exact div_pos (by linarith) hden

lemma offQuad_etaOff_eq_zero {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) (p : LegalParams) :
    offQuad p k r (etaOff p k r) = 0 := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrkR : (r : ℝ) + 1 ≤ k := by exact_mod_cast hrk
  have hne : r ≠ k := ne_of_lt hrk
  rw [offQuad_expand]
  unfold etaOff
  rw [if_neg hne]
  set B : ℝ := 2 * (r : ℝ) * p.ε + (r : ℝ) * (p.δ + p.ε) * (2 * (k : ℝ) - 2 * (r : ℝ) - 1)
  set A : ℝ := 2 * (r : ℝ) - 1
  set C : ℝ := p.ε * ((r : ℝ) * p.δ + ((r : ℝ) - 1) * p.ε)
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hC_pos : 0 < C := by
    dsimp [C]
    have h1 : 0 < (r : ℝ) * p.δ + ((r : ℝ) - 1) * p.ε := by nlinarith [p.hδ_pos, p.hε_pos]
    exact mul_pos p.hε_pos h1
  have hdisc_nn : 0 ≤ B ^ 2 + 4 * A * C := by
    have : 0 < 4 * A * C := by positivity
    nlinarith [sq_nonneg B]
  have hsq : (Real.sqrt (B ^ 2 + 4 * A * C)) ^ 2 = B ^ 2 + 4 * A * C :=
    Real.sq_sqrt hdisc_nn
  have hA_ne : A ≠ 0 := ne_of_gt hA_pos
  dsimp only
  have hgoal_eq :
      A * ((-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)) ^ 2 +
        B * ((-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)) - C = 0 := by
    have h4 : (2 * A) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hA_ne)
    have hnum : A * (-B + Real.sqrt (B ^ 2 + 4 * A * C)) ^ 2 +
        B * (-B + Real.sqrt (B ^ 2 + 4 * A * C)) * (2 * A) - C * (2 * A) ^ 2 = 0 := by
      linear_combination A * hsq
    calc
      A * ((-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)) ^ 2 +
          B * ((-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)) - C
          = (A * (-B + Real.sqrt (B ^ 2 + 4 * A * C)) ^ 2 +
              B * (-B + Real.sqrt (B ^ 2 + 4 * A * C)) * (2 * A) - C * (2 * A) ^ 2) /
              (2 * A) ^ 2 := by field_simp [hA_ne]
      _ = 0 / (2 * A) ^ 2 := by rw [hnum]
      _ = 0 := zero_div _
  simpa [A, B, C, mul_assoc] using hgoal_eq

lemma offQuad_strictMonoOn {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) (p : LegalParams)
    {η₁ η₂ : ℝ} (h1 : 0 ≤ η₁) (hlt : η₁ < η₂) :
    offQuad p k r η₁ < offQuad p k r η₂ := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrkR : (r : ℝ) + 1 ≤ k := by exact_mod_cast hrk
  rw [offQuad_expand, offQuad_expand]
  have hA : 0 < 2 * (r : ℝ) - 1 := by linarith
  have hB : 0 < 2 * (r : ℝ) * p.ε + (r : ℝ) * (p.δ + p.ε) * (2 * (k : ℝ) - 2 * (r : ℝ) - 1) := by
    have h1' : 0 < 2 * (r : ℝ) * p.ε := by nlinarith [p.hε_pos]
    have h2' : 0 < (r : ℝ) * (p.δ + p.ε) := mul_pos (by linarith) p.hδ_add_ε_pos
    have h3' : 0 < 2 * (k : ℝ) - 2 * (r : ℝ) - 1 := by linarith
    have h23' : 0 < (r : ℝ) * (p.δ + p.ε) * (2 * (k : ℝ) - 2 * (r : ℝ) - 1) := mul_pos h2' h3'
    linarith
  have hsq_lt : η₁ ^ 2 < η₂ ^ 2 := by nlinarith
  have hterm1 : (2 * (r : ℝ) - 1) * η₁ ^ 2 < (2 * (r : ℝ) - 1) * η₂ ^ 2 :=
    mul_lt_mul_of_pos_left hsq_lt hA
  have hterm2 :
      (2 * (r : ℝ) * p.ε + (r : ℝ) * (p.δ + p.ε) * (2 * (k : ℝ) - 2 * (r : ℝ) - 1)) * η₁ <
      (2 * (r : ℝ) * p.ε + (r : ℝ) * (p.δ + p.ε) * (2 * (k : ℝ) - 2 * (r : ℝ) - 1)) * η₂ :=
    mul_lt_mul_of_pos_left hlt hB
  linarith

lemma offQuad_lt_zero_iff_lt_etaOff {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k)
    (p : LegalParams) {η : ℝ} (hη0 : 0 ≤ η) :
    offQuad p k r η < 0 ↔ η < etaOff p k r := by
  have hzero := offQuad_etaOff_eq_zero hr1 hrk p
  have hpos := etaOff_pos hk hr1 (le_of_lt hrk) p
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq, hzero] at hlt; exact lt_irrefl 0 hlt
    · have := offQuad_strictMonoOn hr1 hrk p (le_of_lt hpos) hgt
      linarith
  · intro hlt
    have := offQuad_strictMonoOn hr1 hrk p hη0 hlt
    linarith

lemma etaPos_le_etaHurw {k : ℕ} (hk : 2 ≤ k) (p : LegalParams) :
    etaPos p k ≤ etaHurw p k := by
  unfold etaPos etaHurw
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < (k : ℝ) - 1 := by linarith
  have h2 : (k : ℝ) - 1 ≤ 2 * (k : ℝ) - 3 := by linarith
  exact div_le_div_of_nonneg_left (le_of_lt p.hε_pos) h1 h2

/-! ### Step 1: Hurwitz Stability Bound (`η < ε / (k - 1)`) -/

private lemma complex_re_star_mul (z w : ℂ) :
    (star z * w).re = z.re * w.re + z.im * w.im := by
  simp [Complex.mul_re]

private lemma am_gm_complex_inner (z w : ℂ) :
    |z.re * w.re + z.im * w.im| ≤ ((z.re ^ 2 + z.im ^ 2) + (w.re ^ 2 + w.im ^ 2)) / 2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im),
    sq_nonneg (z.re + w.re), sq_nonneg (z.im + w.im)]

/-- **Theorem 1, Step 1 (Hurwitz Stability Bound):**
For any clique of size `k ≥ 2` and no-autapse perturbation with `0 ≤ η < ε / (k - 1)`,
the perturbed matrix `Ã = ε I + (1 - ε) J - ΔW` is positive-stable and nonsingular. -/
theorem clique_hurwitz_bound {k : ℕ} (hk : 2 ≤ k) (p : LegalParams)
    (ΔW : Matrix (Fin k) (Fin k) ℝ) (η : ℝ)
    (hΔ : ValidPerturb ΔW η) (hη0 : 0 ≤ η) (hη : η < p.ε / ((k : ℝ) - 1)) :
    PosStable (perturbedA p 0 ΔW) ∧ IsUnit (perturbedA p 0 ΔW).det := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hε_gt : ((k : ℝ) - 1) * η < p.ε := by
    rwa [lt_div_iff₀ hk1_pos, mul_comm] at hη
  have hPos : PosStable (perturbedA p 0 ΔW) := by
    intro μ v hv hmul
    let ns : Fin k → ℝ := fun i => (v i).re ^ 2 + (v i).im ^ 2
    let S2 : ℝ := ∑ i : Fin k, ns i
    have hS2_pos : 0 < S2 := by
      have hex : ∃ i : Fin k, v i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (funext hall)
      obtain ⟨i0, hi0⟩ := hex
      have hns_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ ns i := fun i _ => by
        dsimp [ns]; positivity
      have hns_pos : 0 < ns i0 := by
        dsimp [ns]
        by_contra hle
        push Not at hle
        have hre0 : (v i0).re = 0 := by nlinarith [sq_nonneg (v i0).re, sq_nonneg (v i0).im]
        have him0 : (v i0).im = 0 := by nlinarith [sq_nonneg (v i0).re, sq_nonneg (v i0).im]
        exact hi0 (Complex.ext hre0 him0)
      exact Finset.sum_pos' hns_nn ⟨i0, Finset.mem_univ i0, hns_pos⟩
    -- Compute Q = ∑ i, star (v i) * (Ã_C *ᵥ v) i in two ways.
    let Q : ℂ := ∑ i : Fin k, star (v i) * ((perturbedA p 0 ΔW).map (algebraMap ℝ ℂ)).mulVec v i
    have hQ_lhs : Q.re = μ.re * S2 := by
      have hQ_eq : Q = μ * ∑ i : Fin k, ((ns i : ℝ) : ℂ) := by
        calc
          Q = ∑ i : Fin k, star (v i) * ((μ • v) i) := by
                dsimp only [Q]; rw [hmul]
          _ = μ * ∑ i : Fin k, ((ns i : ℝ) : ℂ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [Pi.smul_apply, smul_eq_mul, ns]
                apply Complex.ext <;> simp [pow_two] <;> ring
      rw [hQ_eq]
      have hsum_cast : (∑ i : Fin k, ((ns i : ℝ) : ℂ)) = (S2 : ℂ) := by
        simp [S2]
      rw [hsum_cast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    -- Expand Ã i j = (if i = j then ε else 0) + (1 - ε) - ΔW i j.
    have hA_split : ∀ i j : Fin k,
        perturbedA p 0 ΔW i j = (if i = j then p.ε else 0) + (1 - p.ε) - ΔW i j := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [perturbedA, hΔ.1 i]
      · simp [perturbedA, hij]
    have hQ_rhs : Q.re =
        p.ε * S2 + (1 - p.ε) * ((∑ i : Fin k, (v i).re) ^ 2 + (∑ i : Fin k, (v i).im) ^ 2) -
        ∑ i : Fin k, ∑ j : Fin k, ΔW i j * ((v i).re * (v j).re + (v i).im * (v j).im) := by
      have hQ_re_double :
          Q.re = ∑ i : Fin k, ∑ j : Fin k,
            perturbedA p 0 ΔW i j * ((v i).re * (v j).re + (v i).im * (v j).im) := by
        dsimp only [Q]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
          Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Complex.mul_re]
        ring
      rw [hQ_re_double]
      simp_rw [hA_split, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hterm1 :
          ∑ i : Fin k, ∑ j : Fin k,
            (if i = j then p.ε else 0) * ((v i).re * (v j).re + (v i).im * (v j).im) =
          p.ε * S2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [ns, pow_two]
      have hterm2 :
          ∑ i : Fin k, ∑ j : Fin k,
            (1 - p.ε) * ((v i).re * (v j).re + (v i).im * (v j).im) =
          (1 - p.ε) * ((∑ i : Fin k, (v i).re) ^ 2 + (∑ i : Fin k, (v i).im) ^ 2) := by
        simp_rw [← Finset.mul_sum, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, pow_two]
        ring
      rw [hterm1, hterm2]
      ring
    -- Bound the perturbation quadratic form via triangle inequality + AM-GM.
    have hpert_le :
        ∑ i : Fin k, ∑ j : Fin k, ΔW i j * ((v i).re * (v j).re + (v i).im * (v j).im) ≤
        ((k : ℝ) - 1) * η * S2 := by
      have hpw : ∀ i j : Fin k,
          ΔW i j * ((v i).re * (v j).re + (v i).im * (v j).im) ≤
          if i = j then 0 else η * ((ns i + ns j) / 2) := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp [hΔ.1 i]
        · simp only [hij, ↓reduceIte]
          calc
            ΔW i j * ((v i).re * (v j).re + (v i).im * (v j).im)
                ≤ |ΔW i j * ((v i).re * (v j).re + (v i).im * (v j).im)| := le_abs_self _
            _ = |ΔW i j| * |(v i).re * (v j).re + (v i).im * (v j).im| := abs_mul _ _
            _ ≤ η * ((ns i + ns j) / 2) :=
              mul_le_mul (hΔ.2 i j hij) (am_gm_complex_inner (v i) (v j))
                (abs_nonneg _) hη0
      calc
        ∑ i : Fin k, ∑ j : Fin k, ΔW i j * ((v i).re * (v j).re + (v i).im * (v j).im)
            ≤ ∑ i : Fin k, ∑ j : Fin k, (if i = j then (0 : ℝ) else η * ((ns i + ns j) / 2)) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpw i j
        _ = ∑ i : Fin k, ∑ j : Fin k, (η * ((ns i + ns j) / 2) - if i = j then η * ns i else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
        _ = ((k : ℝ) - 1) * η * S2 := by
              simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              have hdouble :
                  ∑ i : Fin k, ∑ j : Fin k, η * ((ns i + ns j) / 2) = (k : ℝ) * η * S2 := by
                have hinner : ∀ i : Fin k,
                    ∑ j : Fin k, η * ((ns i + ns j) / 2) =
                      (η / 2) * ((k : ℝ) * ns i + S2) := by
                  intro i
                  have hsplit : ∀ j : Fin k,
                      η * ((ns i + ns j) / 2) = (η / 2) * ns i + (η / 2) * ns j := fun j => by
                    ring
                  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
                  dsimp [S2]; ring
                simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                dsimp [S2]; ring
              rw [hdouble, ← Finset.mul_sum]
              dsimp [S2]; ring
    have hnonneg :
        0 ≤ (1 - p.ε) * ((∑ i : Fin k, (v i).re) ^ 2 + (∑ i : Fin k, (v i).im) ^ 2) := by
      have h1 : 0 < 1 - p.ε := p.h_one_sub_ε_pos
      positivity
    have hQ_pos : 0 < μ.re * S2 := by
      have : (p.ε - ((k : ℝ) - 1) * η) * S2 ≤ μ.re * S2 := by
        linarith [hQ_lhs, hQ_rhs, hpert_le, hnonneg]
      have hcoef : 0 < p.ε - ((k : ℝ) - 1) * η := by linarith
      nlinarith
    nlinarith
  exact ⟨hPos, hPos.isUnit_det⟩

/-! ### Step 2: On-Neuron Positivity Bound (`η < ε / (2k - 3)`) -/

private lemma continuousOn_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {S : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t => s.inf' hs (fun i => f i t)) S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hfun : (fun t => (insert a s).inf' hs (fun i => f i t)) =
          (fun t => min (f a t) (s.inf' hs' (fun i => f i t))) := by
        funext t
        exact Finset.inf'_insert hs' (f := fun i => f i t)
      rw [hfun]
      exact ContinuousOn.inf (hf a (Finset.mem_insert_self a s))
        (ih hs' fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      simpa using hf a (Finset.mem_singleton_self a)

private lemma continuousOn_perturbedA_homotopy {k : ℕ} (p : LegalParams)
    (ΔW : Matrix (Fin k) (Fin k) ℝ) :
    Continuous (fun t : ℝ => perturbedA p 0 (t • ΔW)) := by
  refine continuous_matrix fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simpa [perturbedA] using continuous_const
  · simp only [perturbedA, hij, ↓reduceIte, Matrix.zero_apply, mul_zero, add_zero,
      Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.sub (continuous_id.mul continuous_const)

/-- **Theorem 1, Step 2 (On-Neuron Support Positivity):**
For any clique of size `k ≥ 2` and `0 ≤ η < ε / (2k - 3)`, the fixed point `x` satisfying
`(perturbedA p 0 ΔW) *ᵥ x = 1` is strictly positive on every neuron in the clique. -/
theorem clique_positivity_bound {k : ℕ} (hk : 2 ≤ k) (p : LegalParams)
    (ΔW : Matrix (Fin k) (Fin k) ℝ) (η : ℝ) (x : Fin k → ℝ)
    (hΔ : ValidPerturb ΔW η) (hη0 : 0 ≤ η) (hη : η < p.ε / (2 * (k : ℝ) - 3))
    (hx : (perturbedA p 0 ΔW).mulVec x = fun _ => 1) :
    ∀ i, 0 < x i := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hη_hurw : η < p.ε / ((k : ℝ) - 1) :=
    lt_of_lt_of_le hη (etaPos_le_etaHurw hk p)
  have h2k3_pos : (0 : ℝ) < 2 * (k : ℝ) - 3 := by linarith
  have h_pos_ineq : (2 * (k : ℝ) - 3) * η < p.ε := by
    rwa [lt_div_iff₀ h2k3_pos, mul_comm] at hη
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := by
    have : NeZero k := ⟨by omega⟩
    exact Finset.univ_nonempty
  -- Define homotopy path A(t) = perturbedA p 0 (t • ΔW) for t ∈ [0, 1].
  let A : ℝ → Matrix (Fin k) (Fin k) ℝ := fun t => perturbedA p 0 (t • ΔW)
  have hA_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A t).det := fun t ht =>
    (clique_hurwitz_bound hk p (t • ΔW) η (hΔ.smul_unit hη0 ht.1 ht.2) hη0 hη_hurw).2
  let sol : ℝ → Fin k → ℝ := fun t => (A t)⁻¹.mulVec (fun _ => 1)
  have hsol_mul : ∀ t ∈ Set.Icc (0 : ℝ) 1, (A t).mulVec (sol t) = fun _ => 1 := by
    intro t ht
    dsimp [sol]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (A t) (hA_unit t ht), Matrix.one_mulVec]
  -- Continuity of t ↦ sol t i on [0, 1] via Cramer/adjugate representation.
  have hA_cont : Continuous A := continuousOn_perturbedA_homotopy p ΔW
  have hsol_cont : ∀ i : Fin k, ContinuousOn (fun t => sol t i) (Set.Icc 0 1) := by
    intro i
    have hdet_cont : Continuous (fun t => (A t).det) := hA_cont.matrix_det
    have hadj_cont : Continuous (fun t => (A t).adjugate) := hA_cont.matrix_adjugate
    have hinv_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        sol t i = (A t).det⁻¹ * ∑ j : Fin k, (A t).adjugate i j := by
      intro t ht
      dsimp [sol]
      rw [Matrix.inv_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        Ring.inverse_of_isUnit (hA_unit t ht)]
      simp [Matrix.mulVec, dotProduct]
    have hcont_rhs : ContinuousOn
        (fun t => (A t).det⁻¹ * ∑ j : Fin k, (A t).adjugate i j) (Set.Icc 0 1) := by
      apply ContinuousOn.mul
      · exact hdet_cont.continuousOn.inv₀ fun t ht => isUnit_iff_ne_zero.mp (hA_unit t ht)
      · exact (continuous_finsetSum Finset.univ fun j _ =>
          ((continuous_apply j).comp ((continuous_apply i).comp hadj_cont))).continuousOn
    exact hcont_rhs.congr hinv_eq
  -- Minimum coordinate function m(t) = min_i sol(t)_i.
  let m : ℝ → ℝ := fun t => Finset.univ.inf' hne_fin (sol t)
  have hm_cont : ContinuousOn m (Set.Icc 0 1) :=
    continuousOn_finset_inf' Finset.univ hne_fin fun i _ => hsol_cont i
  -- At t = 0, sol(0)_i = 1 / (k - (k - 1) ε) > 0.
  have hm0_pos : 0 < m 0 := by
    let c : ℝ := 1 / ((k : ℝ) - ((k : ℝ) - 1) * p.ε)
    have hden_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * p.ε := by
      nlinarith [p.hε_lt_one, p.hε_pos]
    have hc_pos : 0 < c := div_pos one_pos hden_pos
    have hA0_c : (A 0).mulVec (fun _ => c) = fun _ => 1 := by
      funext i
      simp only [A, zero_smul, Matrix.mulVec, dotProduct]
      have hsplit : ∀ j : Fin k,
          perturbedA p 0 0 i j * c = (1 - p.ε) * c + if i = j then p.ε * c else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij; simp [perturbedA]; ring
        · simp [perturbedA, hij]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hcalc : (k : ℝ) * ((1 - p.ε) * c) + p.ε * c =
          ((k : ℝ) - ((k : ℝ) - 1) * p.ε) * c := by ring
      rw [hcalc]
      dsimp [c]
      exact mul_one_div_cancel (ne_of_gt hden_pos)
    have hsol0 : sol 0 = fun _ => c := by
      have hu := hA_unit 0 ⟨le_rfl, zero_le_one⟩
      calc
        sol 0 = (A 0)⁻¹.mulVec ((A 0).mulVec (fun _ => c)) := by rw [hA0_c]
        _ = ((A 0)⁻¹ * A 0).mulVec (fun _ => c) := by rw [Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (fun _ => c) := by
              rw [Matrix.nonsing_inv_mul (A 0) hu]
        _ = fun _ => c := Matrix.one_mulVec _
    have hm0_eq : m 0 = c := by
      dsimp [m]
      rw [hsol0]
      exact Finset.inf'_const hne_fin c
    rw [hm0_eq]
    exact hc_pos
  -- At t = 1, sol 1 = x.
  have hsol1 : sol 1 = x := by
    have hu := hA_unit 1 ⟨zero_le_one, le_rfl⟩
    have hA1 : A 1 = perturbedA p 0 ΔW := by simp [A]
    calc
      sol 1 = (A 1)⁻¹.mulVec ((A 1).mulVec x) := by dsimp only [sol]; rw [hA1, hx]
      _ = ((A 1)⁻¹ * A 1).mulVec x := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin k) (Fin k) ℝ).mulVec x := by rw [Matrix.nonsing_inv_mul (A 1) hu]
      _ = x := Matrix.one_mulVec x
  -- Proof by contradiction via the first zero crossing t₀ = sInf {t ∈ [0, 1] | m t ≤ 0}.
  by_contra hnot
  push Not at hnot
  obtain ⟨i_neg, hi_neg⟩ := hnot
  have hm1_le : m 1 ≤ 0 := by
    calc
      m 1 ≤ sol 1 i_neg := Finset.inf'_le (sol 1) (Finset.mem_univ i_neg)
      _ = x i_neg := by rw [hsol1]
      _ ≤ 0 := hi_neg
  let Z : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | m t ≤ 0}
  have hZ_nonempty : Z.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hm1_le⟩
  have hZ_bdd : BddBelow Z := ⟨0, fun t ht => ht.1.1⟩
  have hZ_closed : IsClosed Z := by
    have hpre : Z = Set.Icc (0 : ℝ) 1 ∩ m ⁻¹' Set.Iic 0 := by
      ext t; simp [Z]
    rw [hpre]
    exact hm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t0 : ℝ := sInf Z
  have ht0_mem : t0 ∈ Z := hZ_closed.csInf_mem hZ_nonempty hZ_bdd
  have ht0_Icc : t0 ∈ Set.Icc (0 : ℝ) 1 := ht0_mem.1
  have hm_t0_le : m t0 ≤ 0 := ht0_mem.2
  have ht0_pos : 0 < t0 := by
    rcases eq_or_lt_of_le ht0_Icc.1 with h0 | hpos
    · rw [← h0] at hm_t0_le
      linarith
    · exact hpos
  have hm_t0_ge : 0 ≤ m t0 := by
    by_contra hlt
    push Not at hlt
    -- By continuity of m on [0, 1] at t0, there exists t1 ∈ [0, t0) with m t1 < 0,
    -- contradicting t0 = sInf Z.
    have hnhds : m ⁻¹' Set.Iio 0 ∈ nhdsWithin t0 (Set.Icc 0 1) :=
      (hm_cont t0 ht0_Icc) (isOpen_Iio.mem_nhds hlt)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ_pos, hball⟩ := hnhds
    let t1 : ℝ := max 0 (t0 - δ / 2)
    have ht1_lt : t1 < t0 := by
      dsimp [t1]
      exact max_lt ht0_pos (by linarith)
    have ht1_Icc : t1 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, le_trans (le_of_lt ht1_lt) ht0_Icc.2⟩
    have ht1_ball : t1 ∈ Metric.ball t0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hle : t0 - δ / 2 ≤ t1 := le_max_right _ _
      constructor <;> linarith
    have hm_t1 : m t1 < 0 := hball ⟨ht1_ball, ht1_Icc⟩
    have ht1_Z : t1 ∈ Z := ⟨ht1_Icc, le_of_lt hm_t1⟩
    have hle_inf : t0 ≤ t1 := csInf_le hZ_bdd ht1_Z
    linarith
  have hm_t0_eq : m t0 = 0 := le_antisymm hm_t0_le hm_t0_ge
  -- Now work at y = sol t0: y ≥ 0, min y = 0, max y = M > 0, and A(t0) *ᵥ y = 1.
  let y : Fin k → ℝ := sol t0
  have hy_nn : ∀ j : Fin k, 0 ≤ y j := fun j => by
    rw [← hm_t0_eq]
    exact Finset.inf'_le y (Finset.mem_univ j)
  obtain ⟨a, _, ha_eq⟩ := Finset.exists_mem_eq_inf' hne_fin y
  have hya : y a = 0 := by
    have : m t0 = y a := ha_eq
    linarith
  obtain ⟨b, _, hb_eq⟩ := Finset.exists_mem_eq_sup' hne_fin y
  let M : ℝ := Finset.univ.sup' hne_fin y
  have hyb : y b = M := hb_eq.symm
  have hy_le_M : ∀ j : Fin k, y j ≤ M := fun j =>
    Finset.le_sup' y (Finset.mem_univ j)
  have hM_pos : 0 < M := by
    have hM_nn : 0 ≤ M := by rw [← hyb]; exact hy_nn b
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · have hy0 : y = 0 := funext fun j => by
        simp only [Pi.zero_apply]
        exact le_antisymm (by linarith [hy_le_M j]) (hy_nn j)
      have hmul0 := congr_fun (hsol_mul t0 ht0_Icc) b
      simp [y] at hy0
      rw [hy0, Matrix.mulVec_zero] at hmul0
      norm_num at hmul0
    · exact hMpos
  let S : ℝ := ∑ j : Fin k, y j
  have hΔt : ValidPerturb (t0 • ΔW) η := hΔ.smul_unit hη0 ht0_Icc.1 ht0_Icc.2
  -- Row a upper bound: 1 ≤ (1 - ε + η) * S.
  have hrow_a : 1 ≤ (1 - p.ε + η) * S := by
    have hmul_a := congr_fun (hsol_mul t0 ht0_Icc) a
    simp only [A, Matrix.mulVec, dotProduct] at hmul_a
    have hle : ∑ j : Fin k, perturbedA p 0 (t0 • ΔW) a j * y j ≤
        ∑ j : Fin k, (1 - p.ε + η) * y j := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases haj : a = j
      · subst haj; simp [hya]
      · simp only [perturbedA, haj, ↓reduceIte, Matrix.zero_apply, mul_zero, add_zero]
        have habs : |(t0 • ΔW) a j| ≤ η := hΔt.2 a j haj
        have hlo : -(t0 • ΔW) a j ≤ η := (abs_le.mp habs).1 |> fun h => by linarith
        nlinarith [hy_nn j]
    rw [← Finset.mul_sum] at hle
    change (∑ j : Fin k, perturbedA p 0 (t0 • ΔW) a j * y j) = 1 at hmul_a
    linarith
  -- Row b lower bound: (ε + η) * M + (1 - ε - η) * S ≤ 1.
  have hrow_b : (p.ε + η) * M + (1 - p.ε - η) * S ≤ 1 := by
    have hmul_b := congr_fun (hsol_mul t0 ht0_Icc) b
    simp only [A, Matrix.mulVec, dotProduct] at hmul_b
    have hge : ∑ j : Fin k, ((1 - p.ε - η) * y j + if b = j then (p.ε + η) * y b else 0) ≤
        ∑ j : Fin k, perturbedA p 0 (t0 • ΔW) b j * y j := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hbj : b = j
      · subst hbj; simp [perturbedA]; ring_nf; linarith
      · simp only [perturbedA, hbj, ↓reduceIte, Matrix.zero_apply, mul_zero, add_zero, add_zero]
        have habs : |(t0 • ΔW) b j| ≤ η := hΔt.2 b j hbj
        have hhi : (t0 • ΔW) b j ≤ η := (abs_le.mp habs).2
        nlinarith [hy_nn j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, hyb] at hge
    change (∑ j : Fin k, perturbedA p 0 (t0 • ΔW) b j * y j) = 1 at hmul_b
    linarith
  -- Bound S ≤ (k - 1) * M since y a = 0 and y j ≤ M for all j ≠ a.
  have hS_le : S ≤ ((k : ℝ) - 1) * M := by
    have hS_erase : S = ∑ j ∈ Finset.univ.erase a, y j := by
      dsimp [S]
      rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ a), hya, zero_add]
    rw [hS_erase]
    calc
      ∑ j ∈ Finset.univ.erase a, y j ≤ ∑ _j ∈ Finset.univ.erase a, M :=
        Finset.sum_le_sum fun j _ => hy_le_M j
      _ = ((Finset.univ.erase a).card : ℝ) * M := by simp
      _ = ((k : ℝ) - 1) * M := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
        have hk1 : 1 ≤ k := by omega
        rw [Nat.cast_sub hk1, Nat.cast_one]
  -- Subtract row b from row a: (ε + η) * M ≤ 2 * η * S ≤ 2 * (k - 1) * η * M.
  have hcontra : (p.ε + η) * M ≤ 2 * η * (((k : ℝ) - 1) * M) := by
    nlinarith
  have hcontra' : p.ε + η ≤ 2 * η * ((k : ℝ) - 1) := by
    nlinarith
  nlinarith

/-! ### Step 3: Off-Neuron Negativity Bound (`η < η_off(k, r)`) -/

/-- **Theorem 1, Step 3 (Off-Neuron Negativity Bound):**
Let `x > 0` solve `(perturbedA p 0 ΔW) *ᵥ x = 1` on a clique of size `k ≥ 2`, and let an
off-clique neuron have non-neighbor set `R ⊆ Fin k` of size `r := R.card ≥ 1` and perturbation
vector `ΔW_off` with `|ΔW_off j| ≤ η`. Under the exact threshold (`η < (kδ + (k-1)ε)/(2k-1)` if
`r = k`, or `offQuad p k r η < 0` if `1 ≤ r < k`), the off-neuron receives strictly negative net
input `1 + ∑ j, W̃_off j * x j < 0`. -/
theorem clique_off_neuron_negativity {k : ℕ} (hk : 2 ≤ k) (p : LegalParams)
    (ΔW : Matrix (Fin k) (Fin k) ℝ) (ΔW_off : Fin k → ℝ) (η : ℝ) (x : Fin k → ℝ)
    (R : Finset (Fin k))
    (hr1 : 1 ≤ R.card)
    (hΔ : ValidPerturb ΔW η) (hΔ_off : ∀ j, |ΔW_off j| ≤ η)
    (hη0 : 0 ≤ η) (hη_pos : η < p.ε / (2 * (k : ℝ) - 3))
    (hx_pos : ∀ i, 0 < x i)
    (hx : (perturbedA p 0 ΔW).mulVec x = fun _ => 1)
    (hη_off :
      if R.card = k then
        η < ((k : ℝ) * p.δ + ((k : ℝ) - 1) * p.ε) / (2 * (k : ℝ) - 1)
      else
        (p.ε + η) * (p.ε + (2 * (R.card : ℝ) - 1) * η) <
          (R.card : ℝ) * (p.δ + p.ε) * (p.ε - (2 * (k : ℝ) - 2 * (R.card : ℝ) - 1) * η)) :
    1 + ∑ j : Fin k, ((if j ∈ R then -1 - p.δ else -1 + p.ε) + ΔW_off j) * x j < 0 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hrR : (1 : ℝ) ≤ R.card := by exact_mod_cast hr1
  have hr_le_k : R.card ≤ k := by
    calc R.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ R
      _ = k := Fintype.card_fin k
  have hrkR : (R.card : ℝ) ≤ k := by exact_mod_cast hr_le_k
  have h2k3_pos : (0 : ℝ) < 2 * (k : ℝ) - 3 := by linarith
  have hη_bound : (2 * (k : ℝ) - 3) * η < p.ε := by
    rwa [lt_div_iff₀ h2k3_pos, mul_comm] at hη_pos
  have hη_lt_ε : η < p.ε := by nlinarith
  let S : ℝ := ∑ j : Fin k, x j
  let SR : ℝ := ∑ j ∈ R, x j
  let SE : ℝ := ∑ j ∈ Rᶜ, x j
  have hS_split : S = SR + SE := by
    dsimp [S, SR, SE]
    exact (Finset.sum_add_sum_compl R x).symm
  -- Basic upper bound on the off-neuron net input h_i:
  have hh_upper :
      1 + ∑ j : Fin k, ((if j ∈ R then -1 - p.δ else -1 + p.ε) + ΔW_off j) * x j ≤
      1 - (1 - p.ε - η) * S - (p.δ + p.ε) * SR := by
    have hsplit_sum :
        ∑ j : Fin k, ((if j ∈ R then -1 - p.δ else -1 + p.ε) + ΔW_off j) * x j ≤
        ∑ j : Fin k, (-(1 - p.ε - η) * x j - if j ∈ R then (p.δ + p.ε) * x j else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj_pos : 0 < x j := hx_pos j
      have hhi : ΔW_off j ≤ η := (abs_le.mp (hΔ_off j)).2
      by_cases hjR : j ∈ R
      · simp only [hjR, ↓reduceIte]; nlinarith
      · simp only [hjR, ↓reduceIte]; nlinarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum] at hsplit_sum
    dsimp [S, SR]
    linarith
  -- Per-row upper and lower bounds for every m ∈ Fin k:
  have hrow_upper : ∀ m : Fin k, 1 ≤ (p.ε - η) * x m + (1 - p.ε + η) * S := by
    intro m
    have hmul_m := congr_fun hx m
    simp only [Matrix.mulVec, dotProduct] at hmul_m
    have hle : ∑ j : Fin k, perturbedA p 0 ΔW m j * x j ≤
        ∑ j : Fin k, ((1 - p.ε + η) * x j + if m = j then (p.ε - η) * x m else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hmj : m = j
      · subst hmj; simp [perturbedA]; ring_nf; linarith
      · simp only [perturbedA, hmj, ↓reduceIte, Matrix.zero_apply, mul_zero, add_zero, add_zero]
        have hlo : -ΔW m j ≤ η := by linarith [(abs_le.mp (hΔ.2 m j hmj)).1]
        nlinarith [hx_pos j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hle
    change (∑ j : Fin k, perturbedA p 0 ΔW m j * x j) = 1 at hmul_m
    dsimp [S]
    linarith
  have hrow_lower : ∀ m : Fin k, (p.ε + η) * x m + (1 - p.ε - η) * S ≤ 1 := by
    intro m
    have hmul_m := congr_fun hx m
    simp only [Matrix.mulVec, dotProduct] at hmul_m
    have hge : ∑ j : Fin k, ((1 - p.ε - η) * x j + if m = j then (p.ε + η) * x m else 0) ≤
        ∑ j : Fin k, perturbedA p 0 ΔW m j * x j := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hmj : m = j
      · subst hmj; simp [perturbedA]; ring_nf; linarith
      · simp only [perturbedA, hmj, ↓reduceIte, Matrix.zero_apply, mul_zero, add_zero, add_zero]
        have hhi : ΔW m j ≤ η := (abs_le.mp (hΔ.2 m j hmj)).2
        nlinarith [hx_pos j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hge
    change (∑ j : Fin k, perturbedA p 0 ΔW m j * x j) = 1 at hmul_m
    dsimp [S]
    linarith
  -- Split into Case 1 (r = k) and Case 2 (1 ≤ r < k).
  by_cases hrk : R.card = k
  · -- Case 1: r = k, so R = univ and SR = S.
    rw [if_pos hrk] at hη_off
    have hR_univ : R = Finset.univ :=
      Finset.eq_univ_of_card R (by rw [Fintype.card_fin]; exact hrk)
    have hSR_eq : SR = S := by simp [SR, S, hR_univ]
    have hsum_rows : (k : ℝ) ≤ ((k : ℝ) - ((k : ℝ) - 1) * (p.ε - η)) * S := by
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
        fun m _ => hrow_upper m
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      dsimp [S] at hsum ⊢
      linarith
    have hden_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * (p.ε - η) := by
      nlinarith [p.hε_lt_one]
    have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    have hη_lin : (2 * (k : ℝ) - 1) * η < (k : ℝ) * p.δ + ((k : ℝ) - 1) * p.ε := by
      rwa [lt_div_iff₀ h2k1_pos, mul_comm] at hη_off
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun j _ => hx_pos j) (by have : NeZero k := ⟨by omega⟩; exact Finset.univ_nonempty)
    have hcomb : 1 - (1 - p.ε - η) * S - (p.δ + p.ε) * S < 0 := by
      have h1 : (k : ℝ) * (1 + p.δ - η) > (k : ℝ) - ((k : ℝ) - 1) * (p.ε - η) := by
        linarith
      have h2 : (1 + p.δ - η) * ((k : ℝ) - ((k : ℝ) - 1) * (p.ε - η)) * S ≥
          (1 + p.δ - η) * (k : ℝ) := by
        have hpos1 : 0 < 1 + p.δ - η := by linarith [p.hδ_pos, p.hε_lt_one]
        nlinarith
      nlinarith
    rw [hSR_eq] at hh_upper
    linarith
  · -- Case 2: 1 ≤ r < k. Use two-block means ū = SR / r and v̄ = SE / (k - r).
    rw [if_neg hrk] at hη_off
    have hr_lt_k : R.card < k := lt_of_le_of_ne hr_le_k hrk
    have hkr_pos_nat : 0 < k - R.card := by omega
    have hRc_card : Rᶜ.card = k - R.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hkr_pos : (0 : ℝ) < (k : ℝ) - (R.card : ℝ) := by
      have : (R.card : ℝ) < (k : ℝ) := by exact_mod_cast hr_lt_k
      linarith
    have hr_pos : (0 : ℝ) < (R.card : ℝ) := by linarith
    let rR : ℝ := (R.card : ℝ)
    let krR : ℝ := (k : ℝ) - rR
    let ubar : ℝ := SR / rR
    let vbar : ℝ := SE / krR
    have hSR_eq : SR = rR * ubar := (mul_div_cancel₀ SR (ne_of_gt hr_pos)).symm
    have hSE_eq : SE = krR * vbar := (mul_div_cancel₀ SE (ne_of_gt hkr_pos)).symm
    have hS_uv : S = rR * ubar + krR * vbar := by linarith [hS_split, hSR_eq, hSE_eq]
    have hubar_pos : 0 < ubar := by
      have hSR_pos : 0 < SR := Finset.sum_pos (fun j _ => hx_pos j) (Finset.card_pos.mp (by omega))
      exact div_pos hSR_pos hr_pos
    -- Sum upper row bound over R and divide by r:
    have hblock_R : 1 ≤ (p.ε - η) * ubar + (1 - p.ε + η) * S := by
      have hsum := Finset.sum_le_sum (s := R) fun m _ => hrow_upper m
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
        ← Finset.mul_sum] at hsum
      have hsum' : rR ≤ (p.ε - η) * (rR * ubar) + rR * ((1 - p.ε + η) * S) := by
        simpa [rR, SR, hSR_eq] using hsum
      nlinarith
    -- Sum lower row bound over Rᶜ and divide by k - r:
    have hblock_Rc : (p.ε + η) * vbar + (1 - p.ε - η) * S ≤ 1 := by
      have hsum := Finset.sum_le_sum (s := Rᶜ) fun m _ => hrow_lower m
      simp only [Finset.sum_const, hRc_card, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
        ← Finset.mul_sum] at hsum
      have hcast : ((k - R.card : ℕ) : ℝ) = krR := Nat.cast_sub hr_le_k
      rw [hcast] at hsum
      have hsum' : (p.ε + η) * (krR * vbar) + krR * ((1 - p.ε - η) * S) ≤ krR := by
        simpa [SE, hSE_eq] using hsum
      nlinarith
    -- Subtract the two block inequalities: (ε - (2k - 2r - 1)η) v̄ ≤ (ε + (2r - 1)η) ū.
    have huv_ratio :
        (p.ε - (2 * (k : ℝ) - 2 * rR - 1) * η) * vbar ≤ (p.ε + (2 * rR - 1) * η) * ubar := by
      have hdiff : (p.ε + η) * vbar + (1 - p.ε - η) * S ≤
          (p.ε - η) * ubar + (1 - p.ε + η) * S := le_trans hblock_Rc hblock_R
      rw [hS_uv] at hdiff
      dsimp [krR] at hdiff
      linarith
    have hden_v_pos : 0 < p.ε - (2 * (k : ℝ) - 2 * rR - 1) * η := by
      have hle_coef : 2 * (k : ℝ) - 2 * rR - 1 ≤ 2 * (k : ℝ) - 3 := by dsimp [rR]; linarith
      have hmul_le : (2 * (k : ℝ) - 2 * rR - 1) * η ≤ (2 * (k : ℝ) - 3) * η :=
        mul_le_mul_of_nonneg_right hle_coef hη0
      linarith
    -- Combine h_i upper bound, hblock_R, and huv_ratio by multiplying by the positive denominator.
    have h_step1 :
        1 - (1 - p.ε - η) * S - (p.δ + p.ε) * SR ≤
        (p.ε + (2 * rR - 1) * η - rR * (p.δ + p.ε)) * ubar + 2 * krR * η * vbar := by
      rw [hSR_eq, hS_uv]
      have h1 : 1 - (1 - p.ε - η) * S ≤ (p.ε - η) * ubar + 2 * η * S := by linarith [hblock_R]
      rw [hS_uv] at h1
      linarith
    have h_scaled :
        (p.ε - (2 * (k : ℝ) - 2 * rR - 1) * η) *
          ((p.ε + (2 * rR - 1) * η - rR * (p.δ + p.ε)) * ubar + 2 * krR * η * vbar) ≤
        ubar * ((p.ε + η) * (p.ε + (2 * rR - 1) * η) -
          rR * (p.δ + p.ε) * (p.ε - (2 * (k : ℝ) - 2 * rR - 1) * η)) := by
      have h2kr_nn : 0 ≤ 2 * krR * η := mul_nonneg (mul_nonneg zero_le_two (le_of_lt hkr_pos)) hη0
      have hmul_uv := mul_le_mul_of_nonneg_left huv_ratio h2kr_nn
      have hid :
          (p.ε - (2 * (k : ℝ) - 2 * rR - 1) * η) *
            ((p.ε + (2 * rR - 1) * η - rR * (p.δ + p.ε)) * ubar + 2 * krR * η * vbar) -
          ubar * ((p.ε + η) * (p.ε + (2 * rR - 1) * η) -
            rR * (p.δ + p.ε) * (p.ε - (2 * (k : ℝ) - 2 * rR - 1) * η)) =
          2 * krR * η * ((p.ε - (2 * (k : ℝ) - 2 * rR - 1) * η) * vbar -
            (p.ε + (2 * rR - 1) * η) * ubar) := by
        dsimp [krR]; ring
      linarith
    have hquad_neg :
        (p.ε + η) * (p.ε + (2 * rR - 1) * η) -
          rR * (p.δ + p.ε) * (p.ε - (2 * (k : ℝ) - 2 * rR - 1) * η) < 0 := by
      dsimp [rR]; linarith
    have hrhs_neg :
        (p.ε + (2 * rR - 1) * η - rR * (p.δ + p.ε)) * ubar + 2 * krR * η * vbar < 0 := by
      have hprod_neg :
          (p.ε - (2 * (k : ℝ) - 2 * rR - 1) * η) *
            ((p.ε + (2 * rR - 1) * η - rR * (p.δ + p.ε)) * ubar + 2 * krR * η * vbar) < 0 :=
        lt_of_le_of_lt h_scaled (mul_neg_of_pos_of_neg hubar_pos hquad_neg)
      exact (mul_neg_iff.mp hprod_neg).elim (fun h => h.2) (fun h => absurd hden_v_pos (not_lt.mpr (le_of_lt h.1)))
    linarith

/-! ### Part (c): Two-Phase Hierarchy -/

/-- **Theorem 1, Part (c) (Two-Phase Hierarchy):**
1. For every `k ≥ 3`, `η_pos(k) < η_Hurw(k)` strictly (support collapse precedes Hurwitz loss).
2. For every `k ≥ 2`, `η_off(k, 1) < η_pos(k)` strictly (at `r = 1`, cross-coupled off-neuron
   invasion binds strictly before support collapse).
3. For every `k ≥ 2`, `η_pos(k) < η_off(k, k)` strictly (at `r = k`, support collapse binds
   strictly before off-neuron invasion). -/
theorem clique_two_phase_hierarchy (p : LegalParams) :
    (∀ k : ℕ, 3 ≤ k → etaPos p k < etaHurw p k) ∧
    (∀ k : ℕ, 2 ≤ k → etaOff p k 1 < etaPos p k) ∧
    (∀ k : ℕ, 2 ≤ k → etaPos p k < etaOff p k k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold etaPos etaHurw
    have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 0 < (k : ℝ) - 1 := by linarith
    have h2 : (k : ℝ) - 1 < 2 * (k : ℝ) - 3 := by linarith
    exact div_lt_div_of_pos_left p.hε_pos h1 h2
  · intro k hk
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hrk : 1 < k := by omega
    have hpos_nn : 0 ≤ etaPos p k := by
      unfold etaPos
      have hden : (0 : ℝ) < 2 * (k : ℝ) - 3 := by linarith
      exact le_of_lt (div_pos p.hε_pos hden)
    have hquad_pos : 0 < offQuad p k 1 (etaPos p k) := by
      unfold offQuad etaPos
      have hden : (0 : ℝ) < 2 * (k : ℝ) - 3 := by linarith
      have hden_ne : 2 * (k : ℝ) - 3 ≠ 0 := ne_of_gt hden
      have hcancel :
          p.ε - (2 * (k : ℝ) - 2 * ((1 : ℕ) : ℝ) - 1) * (p.ε / (2 * (k : ℝ) - 3)) = 0 := by
        push_cast
        field_simp [hden_ne]
        ring
      rw [hcancel, mul_zero, sub_zero]
      have hterm : 0 < p.ε + p.ε / (2 * (k : ℝ) - 3) := add_pos p.hε_pos (div_pos p.hε_pos hden)
      have hcoeff : (2 * ((1 : ℕ) : ℝ) - 1) = 1 := by norm_num
      rw [hcoeff, one_mul]
      exact mul_pos hterm hterm
    by_contra hge
    push Not at hge
    have hzero := offQuad_etaOff_eq_zero (le_refl 1) hrk p
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq, hzero] at hquad_pos; exact lt_irrefl 0 hquad_pos
    · have hmono := offQuad_strictMonoOn (le_refl 1) hrk p hpos_nn hlt
      linarith
  · intro k hk
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    unfold etaPos etaOff
    rw [if_pos rfl]
    have hden1 : (0 : ℝ) < 2 * (k : ℝ) - 3 := by linarith
    have hden2 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    rw [div_lt_div_iff₀ hden1 hden2]
    have hδε : p.ε < p.δ := p.hε_lt_δ
    have h1 : (k : ℝ) * p.ε < (k : ℝ) * p.δ := mul_lt_mul_of_pos_left hδε (by linarith)
    have h2 : (2 * (k : ℝ) - 1) * p.ε < (k : ℝ) * p.δ + ((k : ℝ) - 1) * p.ε := by linarith
    have h3 : (2 * (k : ℝ) - 3) * ((2 * (k : ℝ) - 1) * p.ε) <
        (2 * (k : ℝ) - 3) * ((k : ℝ) * p.δ + ((k : ℝ) - 1) * p.ε) :=
      mul_lt_mul_of_pos_left h2 hden1
    have h4 : p.ε * (2 * (k : ℝ) - 1) ≤ (2 * (k : ℝ) - 3) * ((2 * (k : ℝ) - 1) * p.ε) := by
      have hpos : 0 < (2 * (k : ℝ) - 1) * p.ε := mul_pos hden2 p.hε_pos
      nlinarith
    linarith

/-! ### Part (b): Explicit Adversarial Exactness Witnesses -/

/-- Adversarial perturbation for `η = η_pos(k)`: row `0` takes `-η`, rows `i ≠ 0` take `+η`. -/
def posAdvPerturb (k : ℕ) (η : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j =>
    if i = j then 0
    else if i.val = 0 then -η
    else η

/-- Two-block adversarial perturbation for `η = η_off(k, r)`:
rows in `R` take `-η`, rows outside `R` take `+η`. -/
def offAdvPerturb {k : ℕ} (R : Finset (Fin k)) (η : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j =>
    if i = j then 0
    else if i ∈ R then -η
    else η

/-- **Theorem 1, Part (b) (Exact Adversarial Witnesses):**
1. At `η = η_pos(k)`, the explicit matrix `posAdvPerturb k η` is a valid perturbation of norm `η`
   whose fixed-point solution satisfies `x 0 = 0` (exact on-neuron support collapse).
2. At `η = η_off(k, r)` (for `1 ≤ r ≤ k` and `R` of cardinality `r`), the explicit two-block
   perturbation `offAdvPerturb R η` together with `ΔW_off ≡ +η` admits a positive fixed point `x`
   for which the off-neuron net input vanishes identically (`h_off = 0`). -/
theorem clique_exactness_witnesses {k : ℕ} (hk : 2 ≤ k) (p : LegalParams) :
    (let η := etaPos p k
     ValidPerturb (posAdvPerturb k η) η ∧
     ∃ x : Fin k → ℝ,
       (perturbedA p 0 (posAdvPerturb k η)).mulVec x = (fun _ => 1) ∧
       x ⟨0, by omega⟩ = 0) ∧
    (∀ (R : Finset (Fin k)), 1 ≤ R.card →
     let r := R.card
     let η := etaOff p k r
     ValidPerturb (offAdvPerturb R η) η ∧
     (∀ j : Fin k, |(fun _ => η) j| ≤ η) ∧
     ∃ x : Fin k → ℝ,
       (perturbedA p 0 (offAdvPerturb R η)).mulVec x = (fun _ => 1) ∧
       1 + ∑ j : Fin k, ((if j ∈ R then -1 - p.δ else -1 + p.ε) + η) * x j = 0) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · -- Witness 1: Exact support collapse at η = ε / (2k - 3).
    dsimp only
    let η : ℝ := etaPos p k
    have h2k3_pos : (0 : ℝ) < 2 * (k : ℝ) - 3 := by linarith
    have hη_pos : 0 < η := div_pos p.hε_pos h2k3_pos
    have hη_eq : (2 * (k : ℝ) - 3) * η = p.ε := by
      dsimp [η, etaPos]
      field_simp [ne_of_gt h2k3_pos]
    refine ⟨?_, ?_⟩
    · refine ⟨fun i => by simp [posAdvPerturb], fun i j hij => ?_⟩
      simp only [posAdvPerturb, hij, ↓reduceIte]
      split_ifs
      · rw [abs_neg, abs_of_pos hη_pos]
      · rw [abs_of_pos hη_pos]
    · let val : ℝ := 1 / (((k : ℝ) - 1) * (1 - p.ε + η))
      have hden_pos : 0 < ((k : ℝ) - 1) * (1 - p.ε + η) := by
        have h1 : 0 < (k : ℝ) - 1 := by linarith
        have h2 : 0 < 1 - p.ε + η := by linarith [p.h_one_sub_ε_pos, hη_pos]
        exact mul_pos h1 h2
      let x : Fin k → ℝ := fun j => if j.val = 0 then 0 else val
      refine ⟨x, ?_, by simp [x]⟩
      funext i
      simp only [Matrix.mulVec, dotProduct]
      let i0 : Fin k := ⟨0, by omega⟩
      have hsum_x : ∑ j : Fin k, x j = ((k : ℝ) - 1) * val := by
        have hsplit : ∑ j : Fin k, x j = x i0 + ∑ j ∈ Finset.univ.erase i0, x j :=
          (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i0)).symm
        rw [hsplit]
        have hx0 : x i0 = 0 := by simp [x, i0]
        have hrest : ∀ j ∈ Finset.univ.erase i0, x j = val := by
          intro j hj
          have hne : j ≠ i0 := Finset.ne_of_mem_erase hj
          have hval_ne : j.val ≠ 0 := fun h => hne (Fin.ext h)
          simp [x, hval_ne]
        rw [hx0, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      by_cases hi : i.val = 0
      · have hrow : ∀ j : Fin k,
            perturbedA p 0 (posAdvPerturb k η) i j * x j = (1 - p.ε + η) * x j := by
          intro j
          by_cases hij : i = j
          · subst hij; simp [x, hi]
          · rw [perturbedA_off p 0 (posAdvPerturb k η) hij]
            simp [posAdvPerturb, hij, hi]
        rw [Finset.sum_congr rfl fun j _ => hrow j, ← Finset.mul_sum, hsum_x]
        dsimp [val]
        have hcalc : (1 - p.ε + η) * (((k : ℝ) - 1) * (1 / (((k : ℝ) - 1) * (1 - p.ε + η)))) =
            (((k : ℝ) - 1) * (1 - p.ε + η)) * (1 / (((k : ℝ) - 1) * (1 - p.ε + η))) := by ring
        rw [hcalc]
        exact mul_one_div_cancel (ne_of_gt hden_pos)
      · have hrow : ∀ j : Fin k,
            perturbedA p 0 (posAdvPerturb k η) i j * x j =
            (1 - p.ε - η) * x j + if i = j then (p.ε + η) * val else 0 := by
          intro j
          by_cases hij : i = j
          · subst hij; rw [perturbedA_diag]; simp only [one_mul, ↓reduceIte, x, hi]; ring
          · rw [perturbedA_off p 0 (posAdvPerturb k η) hij]
            simp [posAdvPerturb, hij, hi]
        rw [Finset.sum_congr rfl fun j _ => hrow j, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hsum_x]
        have hcalc : (1 - p.ε - η) * (((k : ℝ) - 1) * val) + (p.ε + η) * val =
            (((k : ℝ) - 1) * (1 - p.ε + η)) * val := by
          have : (1 - p.ε - η) * ((k : ℝ) - 1) + (p.ε + η) =
              ((k : ℝ) - 1) * (1 - p.ε + η) := by linarith [hη_eq]
          linear_combination val * this
        rw [hcalc]
        dsimp [val]
        exact mul_one_div_cancel (ne_of_gt hden_pos)
  · -- Witness 2: Exact off-neuron invasion h_off = 0 at η = η_off(k, r).
    intro R hr1
    dsimp only
    let r : ℕ := R.card
    let η : ℝ := etaOff p k r
    have hr_le_k : r ≤ k := by
      calc r ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ R
        _ = k := Fintype.card_fin k
    have hη_pos : 0 < η := etaOff_pos hk hr1 hr_le_k p
    have hvalid : ValidPerturb (offAdvPerturb R η) η := by
      refine ⟨fun i => by simp [offAdvPerturb], fun i j hij => ?_⟩
      simp only [offAdvPerturb, hij, ↓reduceIte]
      split_ifs
      · rw [abs_neg, abs_of_pos hη_pos]
      · rw [abs_of_pos hη_pos]
    refine ⟨hvalid, fun _ => by rw [abs_of_pos hη_pos], ?_⟩
    by_cases hrk : r = k
    · -- Subcase r = k: R = univ, uniform x_j = 1 / (k - (k - 1)(ε - η)).
      have hR_univ : R = Finset.univ :=
        Finset.eq_univ_of_card R (by rw [Fintype.card_fin]; exact hrk)
      have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
      have hη_eq : (2 * (k : ℝ) - 1) * η = (k : ℝ) * p.δ + ((k : ℝ) - 1) * p.ε := by
        dsimp [η, etaOff]
        rw [if_pos hrk]
        field_simp [ne_of_gt h2k1_pos]
      let D : ℝ := (k : ℝ) - ((k : ℝ) - 1) * (p.ε - η)
      have hD_pos : 0 < D := by
        dsimp [D]; nlinarith [p.hε_lt_one, hη_pos]
      let u : ℝ := 1 / D
      refine ⟨fun _ => u, ?_, ?_⟩
      · funext i
        simp only [Matrix.mulVec, dotProduct]
        have hiR : i ∈ R := by rw [hR_univ]; exact Finset.mem_univ i
        have hrow : ∀ j : Fin k,
            perturbedA p 0 (offAdvPerturb R η) i j * u =
            (1 - p.ε + η) * u + if i = j then (p.ε - η) * u else 0 := by
          intro j
          by_cases hij : i = j
          · subst hij; rw [perturbedA_diag]; simp only [one_mul, ↓reduceIte]; ring
          · rw [perturbedA_off p 0 (offAdvPerturb R η) hij]
            simp [offAdvPerturb, hij, hiR]
        rw [Finset.sum_congr rfl fun j _ => hrow j, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hcalc : (k : ℝ) * ((1 - p.ε + η) * u) + (p.ε - η) * u = D * u := by
          dsimp [D]; ring
        rw [hcalc]
        dsimp [u]
        exact mul_one_div_cancel (ne_of_gt hD_pos)
      · have hterm : ∀ j : Fin k,
            ((if j ∈ R then -1 - p.δ else -1 + p.ε) + η) * u = (-1 - p.δ + η) * u := by
          intro j
          have hjR : j ∈ R := by rw [hR_univ]; exact Finset.mem_univ j
          simp [hjR]
        rw [Finset.sum_congr rfl fun j _ => hterm j]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnum : D + (k : ℝ) * (-1 - p.δ + η) = 0 := by dsimp [D]; linarith [hη_eq]
        have hcalc : 1 + (k : ℝ) * ((-1 - p.δ + η) * u) = (D + (k : ℝ) * (-1 - p.δ + η)) * u := by
          have h1 : D * u = 1 := mul_one_div_cancel (ne_of_gt hD_pos)
          linear_combination -h1
        rw [hcalc, hnum, zero_mul]
    · -- Subcase 1 ≤ r < k: two-block solution x_j = u (j ∈ R), x_j = v (j ∉ R).
      have hr_lt_k : r < k := lt_of_le_of_ne hr_le_k hrk
      have hquad0 : offQuad p k r η = 0 := offQuad_etaOff_eq_zero hr1 hr_lt_k p
      have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      have hkrR_pos : (0 : ℝ) < (k : ℝ) - (r : ℝ) := by
        have : (r : ℝ) < (k : ℝ) := by exact_mod_cast hr_lt_k
        linarith
      -- From offQuad = 0, (ε + η)(ε + (2r - 1)η) = r(δ + ε)(ε - (2k - 2r - 1)η),
      -- so ε - (2k - 2r - 1)η > 0 strictly!
      have hα_pos : 0 < p.ε - (2 * (k : ℝ) - 2 * (r : ℝ) - 1) * η := by
        have h0 : (p.ε + η) * (p.ε + (2 * (r : ℝ) - 1) * η) =
            (r : ℝ) * (p.δ + p.ε) * (p.ε - (2 * (k : ℝ) - 2 * (r : ℝ) - 1) * η) := by
          unfold offQuad at hquad0; linarith
        have hlhs : 0 < (p.ε + η) * (p.ε + (2 * (r : ℝ) - 1) * η) := by
          have h1 : 0 < p.ε + η := by linarith [p.hε_pos, hη_pos]
          have h2 : 0 < p.ε + (2 * (r : ℝ) - 1) * η := by nlinarith [p.hε_pos, hη_pos]
          exact mul_pos h1 h2
        have hrde : 0 < (r : ℝ) * (p.δ + p.ε) := mul_pos (by linarith) p.hδ_add_ε_pos
        nlinarith
      let α : ℝ := p.ε - (2 * (k : ℝ) - 2 * (r : ℝ) - 1) * η
      let β : ℝ := p.ε + (2 * (r : ℝ) - 1) * η
      have hβ_pos : 0 < β := by dsimp [β]; nlinarith [p.hε_pos, hη_pos]
      -- Unnormalized two-block vector (u₀, v₀) = (α, β), normalized by row sum Δ.
      let S0 : ℝ := (r : ℝ) * α + ((k : ℝ) - (r : ℝ)) * β
      let Δ : ℝ := (p.ε - η) * α + (1 - p.ε + η) * S0
      have hΔ_eq_other : Δ = (p.ε + η) * β + (1 - p.ε - η) * S0 := by
        dsimp [Δ, S0, α, β]; ring
      have hΔ_pos : 0 < Δ := by
        have hS0_pos : 0 < S0 := by dsimp [S0]; nlinarith
        have h1e_pos : 0 < 1 - p.ε + η := by linarith [p.h_one_sub_ε_pos, hη_pos]
        have hη_lt_ε : η < p.ε := by
          have hcoef : (1 : ℝ) ≤ 2 * (k : ℝ) - 2 * (r : ℝ) - 1 := by
            have : (r : ℝ) + 1 ≤ k := by exact_mod_cast hr_lt_k
            linarith
          nlinarith [hα_pos]
        dsimp [Δ]
        nlinarith
      let u : ℝ := α / Δ
      let v : ℝ := β / Δ
      let x : Fin k → ℝ := fun j => if j ∈ R then u else v
      have hRc_card : Rᶜ.card = k - r := by
        rw [Finset.card_compl, Fintype.card_fin]
      have hsum_R : ∑ j ∈ R, x j = (r : ℝ) * u := by
        have hcongr : ∀ j ∈ R, x j = u := fun j hj => by simp [x, hj]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have hsum_Rc : ∑ j ∈ Rᶜ, x j = ((k : ℝ) - (r : ℝ)) * v := by
        have hcongr : ∀ j ∈ Rᶜ, x j = v := fun j hj => by
          have hnot : j ∉ R := Finset.mem_compl.mp hj
          simp [x, hnot]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hRc_card, nsmul_eq_mul,
          Nat.cast_sub hr_le_k]
      have hsum_all : ∑ j : Fin k, x j = S0 / Δ := by
        rw [← Finset.sum_add_sum_compl R x, hsum_R, hsum_Rc]
        dsimp [u, v, S0]; ring
      refine ⟨x, ?_, ?_⟩
      · funext i
        simp only [Matrix.mulVec, dotProduct]
        by_cases hiR : i ∈ R
        · have hrow : ∀ j : Fin k,
              perturbedA p 0 (offAdvPerturb R η) i j * x j =
              (1 - p.ε + η) * x j + if i = j then (p.ε - η) * u else 0 := by
            intro j
            by_cases hij : i = j
            · subst hij; rw [perturbedA_diag]; simp only [one_mul, ↓reduceIte, x, hiR]; ring
            · rw [perturbedA_off p 0 (offAdvPerturb R η) hij]
              simp [offAdvPerturb, hij, hiR]
          rw [Finset.sum_congr rfl fun j _ => hrow j, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [hsum_all]
          dsimp [u]
          have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
          field_simp [hΔ_ne]
          dsimp [Δ]; ring
        · have hrow : ∀ j : Fin k,
              perturbedA p 0 (offAdvPerturb R η) i j * x j =
              (1 - p.ε - η) * x j + if i = j then (p.ε + η) * v else 0 := by
            intro j
            by_cases hij : i = j
            · subst hij; rw [perturbedA_diag]; simp only [one_mul, ↓reduceIte, x, hiR]; ring
            · rw [perturbedA_off p 0 (offAdvPerturb R η) hij]
              simp [offAdvPerturb, hij, hiR]
          rw [Finset.sum_congr rfl fun j _ => hrow j, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [hsum_all]
          dsimp [v]
          have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
          field_simp [hΔ_ne]
          linarith [hΔ_eq_other]
      · have hsplit :
            ∑ j : Fin k, ((if j ∈ R then -1 - p.δ else -1 + p.ε) + η) * x j =
            (-1 - p.δ + η) * (∑ j ∈ R, x j) + (-1 + p.ε + η) * (∑ j ∈ Rᶜ, x j) := by
          rw [← Finset.sum_add_sum_compl R]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => by simp [hj]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => by
              have hnot : j ∉ R := Finset.mem_compl.mp hj
              simp [hnot]
        rw [hsplit, hsum_R, hsum_Rc]
        dsimp [u, v]
        have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
        field_simp [hΔ_ne]
        have hquad_zero :
            (p.ε + η) * (p.ε + (2 * (r : ℝ) - 1) * η) -
              (r : ℝ) * (p.δ + p.ε) * (p.ε - (2 * (k : ℝ) - 2 * (r : ℝ) - 1) * η) = 0 := hquad0
        dsimp [Δ, S0, α, β]
        linarith

end PerturbedCTLN
