import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Core Definitions for Perturbed Combinatorial Threshold-Linear Networks (Paper 4)

This module establishes the foundational definitions shared across all modules of the Paper 4
formalization (*Global Robust Stability Radii and Quantization Bounds for Perturbed
Combinatorial Threshold-Linear Networks*):

- `LegalParams`: legal CTLN parameter pairs `(ε, δ)` satisfying `0 < ε < 1`, `0 < δ`, and
  `q = δ(1 - ε) / ε > 1`.
- `ValidPerturb`: no-autapse additive synaptic perturbations `ΔW` with `ΔW i i = 0` and
  `max_{i ≠ j} |ΔW i j| ≤ η`.
- `perturbedA`: the perturbed linear-region matrix `Ã = I - W(G, ε, δ) - ΔW`.
- `PosStable`: positive-stability (every complex eigenvalue of `A` has strictly positive real part).
- Shared spectral utilities, including the elementary real-factorization proof that every
  positive-stable real matrix has strictly alternating-sign characteristic polynomial coefficients
  (in particular `det A > 0` and `c₂(A) > 0`).
-/

open Matrix BigOperators Polynomial

namespace PerturbedCTLN

/-- Legal CTLN parameter pair `(ε, δ)`: `0 < ε < 1`, `0 < δ`, and `q = δ(1-ε)/ε > 1`. -/
structure LegalParams where
  ε : ℝ
  δ : ℝ
  hε_pos : 0 < ε
  hε_lt_one : ε < 1
  hδ_pos : 0 < δ
  hq_gt_one : ε < δ * (1 - ε)

namespace LegalParams

lemma h_one_sub_ε_pos (p : LegalParams) : 0 < 1 - p.ε := by
  linarith [p.hε_lt_one]

lemma hε_lt_δ (p : LegalParams) : p.ε < p.δ := by
  have h1 : p.δ * (1 - p.ε) < p.δ := by nlinarith [p.hδ_pos, p.hε_pos]
  linarith [p.hq_gt_one]

lemma hδ_add_ε_pos (p : LegalParams) : 0 < p.δ + p.ε := by
  linarith [p.hδ_pos, p.hε_pos]

lemma hδ_sub_ε_pos (p : LegalParams) : 0 < p.δ - p.ε := by
  linarith [p.hε_lt_δ]

end LegalParams

/-- No-autapse additive perturbation `ΔW` with max off-diagonal magnitude `≤ η`. -/
def ValidPerturb {n : ℕ} (ΔW : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) : Prop :=
  (∀ i, ΔW i i = 0) ∧ (∀ i j, i ≠ j → |ΔW i j| ≤ η)

lemma ValidPerturb.smul {n : ℕ} {ΔW : Matrix (Fin n) (Fin n) ℝ} {η t : ℝ}
    (hΔ : ValidPerturb ΔW η) (ht0 : 0 ≤ t) :
    ValidPerturb (t • ΔW) (t * η) := by
  refine ⟨fun i => by simp [hΔ.1 i], fun i j hij => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
  exact mul_le_mul_of_nonneg_left (hΔ.2 i j hij) ht0

lemma ValidPerturb.mono {n : ℕ} {ΔW : Matrix (Fin n) (Fin n) ℝ} {η₁ η₂ : ℝ}
    (hΔ : ValidPerturb ΔW η₁) (hη : η₁ ≤ η₂) :
    ValidPerturb ΔW η₂ :=
  ⟨hΔ.1, fun i j hij => (hΔ.2 i j hij).trans hη⟩

lemma ValidPerturb.smul_unit {n : ℕ} {ΔW : Matrix (Fin n) (Fin n) ℝ} {η t : ℝ}
    (hΔ : ValidPerturb ΔW η) (hη : 0 ≤ η) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ValidPerturb (t • ΔW) η :=
  (hΔ.smul ht0).mono (by nlinarith)

/-- Non-edge matrix of a loopless directed graph: `0` on the diagonal and `{0, 1}` off-diagonal. -/
def IsNonEdgeMatrix {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, N i i = 0) ∧ (∀ i j, N i j = 0 ∨ N i j = 1)

/-- The `n × n` all-ones matrix `J_n`. -/
def allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ)

@[simp] lemma allOnes_apply {n : ℕ} (i j : Fin n) : allOnes n i j = 1 := rfl

/-- Perturbed linear-region matrix `Ã = I - W(G, ε, δ) - ΔW`.
    Here `N : Matrix (Fin n) (Fin n) ℝ` is the `0/1` non-edge matrix (`N i i = 0`). -/
def perturbedA {n : ℕ} (p : LegalParams) (N ΔW : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i = j then 1
    else (1 - p.ε) + (p.δ + p.ε) * N i j - ΔW i j

@[simp] lemma perturbedA_diag {n : ℕ} (p : LegalParams)
    (N ΔW : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    perturbedA p N ΔW i i = 1 := by
  simp [perturbedA]

lemma perturbedA_off {n : ℕ} (p : LegalParams)
    (N ΔW : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    perturbedA p N ΔW i j = (1 - p.ε) + (p.δ + p.ε) * N i j - ΔW i j := by
  simp [perturbedA, hij]

lemma perturbedA_trace {n : ℕ} (p : LegalParams) (N ΔW : Matrix (Fin n) (Fin n) ℝ) :
    (perturbedA p N ΔW).trace = (n : ℝ) := by
  simp [Matrix.trace, Matrix.diag]

/-- Positive-stability: every complex eigenvalue of `A` has strictly positive real part. -/
def PosStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 →
    (A.map (algebraMap ℝ ℂ)).mulVec v = μ • v → 0 < μ.re

lemma PosStable.isUnit_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : PosStable A) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : Fin n → ℂ := fun i => (v i : ℂ)
  have hw_ne : w ≠ 0 := by
    intro hw
    apply hv_ne
    funext i
    have hi := congr_fun hw i
    exact Complex.ofReal_eq_zero.mp hi
  have hw_mul : (A.map (algebraMap ℝ ℂ)).mulVec w = (0 : ℂ) • w := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.smul_apply, smul_eq_mul, zero_mul, w]
    have hi := congr_fun hv_zero i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    calc
      ∑ j : Fin n, (A i j : ℂ) * (v j : ℂ)
          = ((∑ j : Fin n, A i j * v j : ℝ) : ℂ) := by push_cast; rfl
      _ = ((0 : ℝ) : ℂ) := by rw [hi]
      _ = 0 := by simp
  have hpos := hA 0 w hw_ne hw_mul
  simp at hpos

lemma PosStable.smul_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 < c) (hA : PosStable A) :
    PosStable (c • A) := by
  intro μ v hv hmul
  have hmap : ((c • A).map (algebraMap ℝ ℂ)) = (c : ℂ) • (A.map (algebraMap ℝ ℂ)) := by
    ext i j
    simp
  rw [hmap, Matrix.smul_mulVec] at hmul
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hmul' : (A.map (algebraMap ℝ ℂ)).mulVec v = ((c : ℂ)⁻¹ * μ) • v := by
    have h1 := congr_arg ((c : ℂ)⁻¹ • ·) hmul
    simp only [smul_smul, inv_mul_cancel₀ hcC, one_smul] at h1
    exact h1
  have hre := hA ((c : ℂ)⁻¹ * μ) v hv hmul'
  have hre_eq : (((c : ℂ)⁻¹ * μ)).re = c⁻¹ * μ.re := by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hre_eq] at hre
  have hinv_pos : 0 < c⁻¹ := inv_pos.mpr hc
  nlinarith

/-- Every complex root of the characteristic polynomial of a positive-stable real matrix has
strictly positive real part. -/
lemma PosStable.charpoly_root_re_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : PosStable A) {μ : ℂ}
    (hroot : ((A.map (algebraMap ℝ ℂ)).charpoly).IsRoot μ) :
    0 < μ.re := by
  have hdet : (Matrix.scalar (Fin n) μ - A.map (algebraMap ℝ ℂ)).det = 0 := by
    have hev : (A.map (algebraMap ℝ ℂ)).charpoly.eval μ = 0 := hroot
    rw [Matrix.eval_charpoly] at hev
    simpa [Matrix.charmatrix, Matrix.map_sub, Matrix.scalar_apply] using hev
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hmul : (A.map (algebraMap ℝ ℂ)).mulVec v = μ • v := by
    have hsub : (Matrix.scalar (Fin n) μ).mulVec v - (A.map (algebraMap ℝ ℂ)).mulVec v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_zero
    have heq : (A.map (algebraMap ℝ ℂ)).mulVec v = (Matrix.scalar (Fin n) μ).mulVec v :=
      (sub_eq_zero.mp hsub).symm
    rw [heq]
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
  exact hA μ v hv_ne hmul

lemma charpoly_map_real_complex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.charpoly.map (algebraMap ℝ ℂ) = (A.map (algebraMap ℝ ℂ)).charpoly := by
  simpa using (Matrix.charpoly_map (M := A) (f := algebraMap ℝ ℂ)).symm

/-! ### Alternating-Sign Coefficients of Positive-Root Real Polynomials

If a monic real polynomial `p` has all complex roots in the open right half-plane `Re(z) > 0`,
then `p` factors over `ℝ` into linear factors `X - r` (`r > 0`) and quadratic factors
`X² - b X + c` (`b > 0, c > 0`). Consequently, every coefficient satisfies
`(-1)^(deg p - k) * p.coeff k > 0`. This simultaneously yields `det A > 0`, `tr A > 0`, and
Geneson's `c₂(A) > 0` for all positive-stable real matrices `A`. -/

/-- A monic real polynomial whose coefficients strictly alternate in sign from the leading term. -/
def AlternatingPos (p : ℝ[X]) : Prop :=
  p.Monic ∧ ∀ k ≤ p.natDegree, 0 < (-1 : ℝ) ^ (p.natDegree - k) * p.coeff k

private lemma alternatingPos_one : AlternatingPos (1 : ℝ[X]) := by
  refine ⟨Polynomial.monic_one, fun k hk => ?_⟩
  simp only [Polynomial.natDegree_one, Nat.le_zero] at hk
  subst hk
  simp

private lemma alternatingPos_X_sub_C {r : ℝ} (hr : 0 < r) :
    AlternatingPos (X - C r : ℝ[X]) := by
  refine ⟨Polynomial.monic_X_sub_C r, fun k hk => ?_⟩
  have hdeg : (X - C r : ℝ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C r
  rw [hdeg] at hk ⊢
  interval_cases k
  · simp [hr]
  · simp

private lemma alternatingPos_quad {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    AlternatingPos (X ^ 2 - C b * X + C c : ℝ[X]) := by
  have hdeg : (X ^ 2 - C b * X + C c : ℝ[X]).natDegree = 2 := by
    compute_degree!
  have hmonic : (X ^ 2 - C b * X + C c : ℝ[X]).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [Polynomial.coeff_X_pow]
  refine ⟨hmonic, fun k hk => ?_⟩
  rw [hdeg] at hk ⊢
  interval_cases k
  · simp [hc]
  · simp [hb]
  · simp [Polynomial.coeff_X_pow]

private lemma alternatingPos_mul {p q : ℝ[X]}
    (hp : AlternatingPos p) (hq : AlternatingPos q) :
    AlternatingPos (p * q) := by
  have hmonic : (p * q).Monic := hp.1.mul hq.1
  have hp0 : p ≠ 0 := hp.1.ne_zero
  have hq0 : q ≠ 0 := hq.1.ne_zero
  have hdeg : (p * q).natDegree = p.natDegree + q.natDegree :=
    Polynomial.natDegree_mul hp0 hq0
  refine ⟨hmonic, fun k hk => ?_⟩
  rw [hdeg] at hk ⊢
  rw [Polynomial.coeff_mul, Finset.mul_sum]
  have hterm_nonneg : ∀ ab ∈ Finset.antidiagonal k,
      0 ≤ (-1 : ℝ) ^ (p.natDegree + q.natDegree - k) * (p.coeff ab.1 * q.coeff ab.2) := by
    intro ab hab
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : ab.1 ≤ p.natDegree
    · by_cases hb : ab.2 ≤ q.natDegree
      · have hexp : p.natDegree + q.natDegree - k =
            (p.natDegree - ab.1) + (q.natDegree - ab.2) := by omega
        rw [hexp, pow_add]
        have h1 : 0 < (-1 : ℝ) ^ (p.natDegree - ab.1) * p.coeff ab.1 := hp.2 ab.1 ha
        have h2 : 0 < (-1 : ℝ) ^ (q.natDegree - ab.2) * q.coeff ab.2 := hq.2 ab.2 hb
        have hrew :
            (-1 : ℝ) ^ (p.natDegree - ab.1) * (-1 : ℝ) ^ (q.natDegree - ab.2) *
              (p.coeff ab.1 * q.coeff ab.2) =
            ((-1 : ℝ) ^ (p.natDegree - ab.1) * p.coeff ab.1) *
              ((-1 : ℝ) ^ (q.natDegree - ab.2) * q.coeff ab.2) := by ring
        rw [hrew]
        exact le_of_lt (mul_pos h1 h2)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hb)]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge ha)]
      simp
  let a0 := min k p.natDegree
  let b0 := k - a0
  have ha0 : a0 ≤ p.natDegree := min_le_right _ _
  have hb0 : b0 ≤ q.natDegree := by omega
  have hab0 : (a0, b0) ∈ Finset.antidiagonal k := by
    rw [Finset.mem_antidiagonal]
    omega
  have hpos0 :
      0 < (-1 : ℝ) ^ (p.natDegree + q.natDegree - k) * (p.coeff a0 * q.coeff b0) := by
    have hexp : p.natDegree + q.natDegree - k =
        (p.natDegree - a0) + (q.natDegree - b0) := by omega
    rw [hexp, pow_add]
    have h1 := hp.2 a0 ha0
    have h2 := hq.2 b0 hb0
    have hrew :
        (-1 : ℝ) ^ (p.natDegree - a0) * (-1 : ℝ) ^ (q.natDegree - b0) *
          (p.coeff a0 * q.coeff b0) =
        ((-1 : ℝ) ^ (p.natDegree - a0) * p.coeff a0) *
          ((-1 : ℝ) ^ (q.natDegree - b0) * q.coeff b0) := by ring
    rw [hrew]
    exact mul_pos h1 h2
  exact Finset.sum_pos' hterm_nonneg ⟨(a0, b0), hab0, hpos0⟩

private lemma real_poly_eval_conj {p : ℝ[X]} {z : ℂ}
    (hz : (p.map (algebraMap ℝ ℂ)).IsRoot z) :
    (p.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ z) := by
  change (p.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) = 0
  have h1 : ∀ q : ℝ[X], (q.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((q.map (algebraMap ℝ ℂ)).eval z) := by
    intro q
    rw [Polynomial.eval_map, Polynomial.eval_map]
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.eval₂_add, map_add, hp₁, hp₂]
    | monomial n a => simp [Polynomial.eval₂_monomial]
  rw [h1 p, hz.eq_zero, map_zero]

/-- Strong induction proving that every monic real polynomial whose complex roots all lie in
`{z : ℂ | 0 < z.re}` has strictly alternating-sign coefficients. -/
theorem alternatingPos_of_all_roots_re_pos (p : ℝ[X]) (hmonic : p.Monic)
    (hroots : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → 0 < z.re) :
    AlternatingPos p := by
  suffices ∀ n : ℕ, ∀ p : ℝ[X], p.natDegree = n → p.Monic →
      (∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → 0 < z.re) → AlternatingPos p from
    this p.natDegree p rfl hmonic hroots
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hdeg hmonic hroots
    by_cases hn : n = 0
    · subst hn
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg
      rw [hp1]
      exact alternatingPos_one
    · have hp_pos : 0 < p.natDegree := by omega
      have hpC_deg : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
        rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
          Polynomial.degree_eq_natDegree hmonic.ne_zero]
        exact_mod_cast hp_pos
      obtain ⟨z, hz⟩ := Complex.exists_root hpC_deg
      have hz_re : 0 < z.re := hroots z hz
      by_cases him : z.im = 0
      · -- Real root case: factor out (X - C z.re)
        have hz_eq : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
        have hroot_r : p.IsRoot z.re := by
          have hev : (p.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ z.re) = 0 := by
            rw [Complex.coe_algebraMap, ← hz_eq]; exact hz.eq_zero
          rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at hev
          exact Complex.ofReal_eq_zero.mp (by simpa using hev)
        obtain ⟨q, hpq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_r
        have hmonic_lin : (X - C z.re : ℝ[X]).Monic := Polynomial.monic_X_sub_C z.re
        have hq_monic : q.Monic := by
          have hlc : (X - C z.re : ℝ[X]).leadingCoeff * q.leadingCoeff = p.leadingCoeff := by
            rw [← Polynomial.leadingCoeff_mul, ← hpq]
          rw [hmonic_lin.leadingCoeff, one_mul, hmonic.leadingCoeff] at hlc
          exact hlc
        have hq_deg : q.natDegree < n := by
          have hmul_deg : p.natDegree = (X - C z.re : ℝ[X]).natDegree + q.natDegree := by
            rw [hpq, Polynomial.natDegree_mul hmonic_lin.ne_zero hq_monic.ne_zero]
          rw [Polynomial.natDegree_X_sub_C] at hmul_deg
          omega
        have hq_roots : ∀ w : ℂ, (q.map (algebraMap ℝ ℂ)).IsRoot w → 0 < w.re := by
          intro w hw
          apply hroots w
          change (p.map (algebraMap ℝ ℂ)).eval w = 0
          rw [hpq, Polynomial.map_mul, Polynomial.eval_mul, hw.eq_zero, mul_zero]
        rw [hpq]
        exact alternatingPos_mul (alternatingPos_X_sub_C hz_re)
          (ih q.natDegree hq_deg q rfl hq_monic hq_roots)
      · -- Complex conjugate root pair case: factor out g = X² - 2·Re(z)·X + |z|²
        let b : ℝ := 2 * z.re
        let c : ℝ := z.re ^ 2 + z.im ^ 2
        let g : ℝ[X] := X ^ 2 - C b * X + C c
        have hg_deg : g.natDegree = 2 := by
          dsimp [g]; compute_degree!
        have hg_monic : g.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg]
          simp [g, Polynomial.coeff_X_pow]
        have hg_map_eval : ∀ w : ℂ, (g.map (algebraMap ℝ ℂ)).eval w =
            (w - z) * (w - starRingEnd ℂ z) := by
          intro w
          simp only [g, b, c, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
            Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, Complex.coe_algebraMap]
          apply Complex.ext <;> simp [pow_two] <;> ring
        have hrem_zero : p %ₘ g = 0 := by
          set rem := p %ₘ g
          have hdiv := Polynomial.modByMonic_add_div p g
          have hrem_deg : rem.degree < g.degree := Polynomial.degree_modByMonic_lt p hg_monic
          have hg_deg' : g.degree = (2 : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]
            rfl
          have hrem_natDeg : rem.natDegree ≤ 1 := by
            by_cases h0 : rem = 0
            · simp [h0]
            · rw [Polynomial.degree_eq_natDegree h0, hg_deg'] at hrem_deg
              have hlt : rem.natDegree < 2 := WithBot.coe_lt_coe.mp hrem_deg
              omega
          have hrem_eq : rem = C (rem.coeff 1) * X + C (rem.coeff 0) := by
            ext k
            rcases k with _ | _ | k
            · simp
            · simp
            · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
              have hgt : rem.natDegree < k + 2 := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
              simp
          have hrem_eval : ∀ w : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot w →
              (g.map (algebraMap ℝ ℂ)).eval w = 0 →
              ((rem.coeff 1 : ℝ) : ℂ) * w + ((rem.coeff 0 : ℝ) : ℂ) = 0 := by
            intro w hpw hgw
            have hmap : (rem.map (algebraMap ℝ ℂ)).eval w +
                (g.map (algebraMap ℝ ℂ)).eval w * ((p /ₘ g).map (algebraMap ℝ ℂ)).eval w =
                (p.map (algebraMap ℝ ℂ)).eval w := by
              have := congr_arg (fun f => (f.map (algebraMap ℝ ℂ)).eval w) hdiv
              simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
                Polynomial.eval_mul] using this
            rw [hgw, zero_mul, add_zero, hpw.eq_zero] at hmap
            rw [hrem_eq] at hmap
            simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
              using hmap
          have hz_eq0 := hrem_eval z hz (by rw [hg_map_eval]; ring)
          have hzc_eq0 := hrem_eval (starRingEnd ℂ z) (real_poly_eval_conj hz)
            (by rw [hg_map_eval]; ring)
          have hdiff : ((rem.coeff 1 : ℝ) : ℂ) * (z - starRingEnd ℂ z) = 0 := by
            linear_combination hz_eq0 - hzc_eq0
          have hz_sub_ne : z - starRingEnd ℂ z ≠ 0 := by
            intro hsub
            have him0 := congr_arg Complex.im hsub
            simp at him0
            exact him (by linarith)
          have hc1 : rem.coeff 1 = 0 := by
            have := (mul_eq_zero.mp hdiff).resolve_right hz_sub_ne
            exact Complex.ofReal_eq_zero.mp this
          have hc0 : rem.coeff 0 = 0 := by
            rw [hc1] at hz_eq0
            simp at hz_eq0
            exact hz_eq0
          rw [hrem_eq, hc1, hc0]
          simp
        let q := p /ₘ g
        have hpq : p = g * q := by
          have hdiv := Polynomial.modByMonic_add_div p g
          rw [hrem_zero, zero_add] at hdiv
          exact hdiv.symm
        have hq_monic : q.Monic := by
          have hlc : g.leadingCoeff * q.leadingCoeff = p.leadingCoeff := by
            rw [← Polynomial.leadingCoeff_mul, ← hpq]
          rw [hg_monic.leadingCoeff, one_mul, hmonic.leadingCoeff] at hlc
          exact hlc
        have hq_deg : q.natDegree < n := by
          have hmul_deg : p.natDegree = g.natDegree + q.natDegree := by
            rw [hpq, Polynomial.natDegree_mul hg_monic.ne_zero hq_monic.ne_zero]
          rw [hg_deg] at hmul_deg
          omega
        have hq_roots : ∀ w : ℂ, (q.map (algebraMap ℝ ℂ)).IsRoot w → 0 < w.re := by
          intro w hw
          apply hroots w
          change (p.map (algebraMap ℝ ℂ)).eval w = 0
          rw [hpq, Polynomial.map_mul, Polynomial.eval_mul, hw.eq_zero, mul_zero]
        have hb_pos : 0 < b := by dsimp [b]; linarith
        have hc_pos : 0 < c := by dsimp [c]; positivity
        rw [hpq]
        exact alternatingPos_mul (alternatingPos_quad hb_pos hc_pos)
          (ih q.natDegree hq_deg q rfl hq_monic hq_roots)

/-- Every coefficient of the characteristic polynomial of a positive-stable real matrix
strictly alternates in sign from the leading term. -/
theorem PosStable.charpoly_coeff_sign_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : PosStable A) (k : ℕ) (hk : k ≤ n) :
    0 < (-1 : ℝ) ^ (n - k) * A.charpoly.coeff k := by
  have halt : AlternatingPos A.charpoly := by
    apply alternatingPos_of_all_roots_re_pos A.charpoly A.charpoly_monic
    intro z hz
    rw [charpoly_map_real_complex] at hz
    exact hA.charpoly_root_re_pos hz
  have hdeg : A.charpoly.natDegree = n := by
    rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have := halt.2 k (by omega)
  rw [hdeg] at this
  exact this

/-- Every positive-stable real matrix has strictly positive determinant. -/
theorem PosStable.det_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : PosStable A) :
    0 < A.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  have h := hA.charpoly_coeff_sign_pos 0 (Nat.zero_le n)
  simp only [Nat.sub_zero] at h
  exact h

end PerturbedCTLN
