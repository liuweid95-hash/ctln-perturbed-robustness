import PerturbedCTLN.Basic

/-!
# Global Perturbed Target-Free Clique Bounds (Paper 4, Section 3)

This module formalizes Section 3 of Paper 4:

1. `nonneg_shift_decomp` (**Lemma 3.2**): Exact entrywise nonnegative shift decomposition
   `Ã = ε̂ I + (1 - ε̂) J + Ê`, where `ε̂ = ε + η` and `Ê ≥ (δ + ε) N ≥ 0`.
2. `perturbed_zero_row_exclusion` (**Lemma 3.3**): Under the zero-row condition
   `2(d - 1)η / (ε + η) ≤ 1 - (ε + η) / (δ + ε)`, every nonzero column of `N` corresponds
   to a nonzero row of `N`, forcing `L ≥ h` (and in particular `L ≥ d` without isolated
   vertices, and `L ≥ 2` for every non-clique support).
3. `c2_pos_of_posStable` (Geneson's `c₂` lemma): Every positive-stable real `d × d` matrix
   (`d ≥ 2`) has strictly positive sum of `2 × 2` principal minors.
4. `global_linear_bound_2A` (**Theorem 3.4 / 2A**): Linear `O(d)` global exclusion bound for
   non-isolated supports, reducing verbatim to Geneson's bound at `η = 0`.
5. `global_unconditional_bound_2B` (**Theorem 3.5 / 2B**): Unconditional all-subset exclusion
   bound valid for all non-clique subsets of size `2 ≤ d ≤ n`.
-/

open Matrix BigOperators

namespace PerturbedCTLN

/-! ### Lemma 3.2: Exact Nonnegative Shift Decomposition -/

/-- Shifted diagonal parameter `ε̂ = ε + η`. -/
def epsHat (p : LegalParams) (η : ℝ) : ℝ :=
  p.ε + η

/-- Entrywise nonnegative shifted residual matrix `Ê`. -/
def EHat {d : ℕ} (p : LegalParams) (N ΔW : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j =>
    if i = j then 0
    else (p.δ + p.ε) * N i j + η - ΔW i j

@[simp] lemma EHat_diag {d : ℕ} (p : LegalParams) (N ΔW : Matrix (Fin d) (Fin d) ℝ)
    (η : ℝ) (i : Fin d) :
    EHat p N ΔW η i i = 0 := by
  simp [EHat]

lemma EHat_off {d : ℕ} (p : LegalParams) (N ΔW : Matrix (Fin d) (Fin d) ℝ)
    (η : ℝ) {i j : Fin d} (hij : i ≠ j) :
    EHat p N ΔW η i j = (p.δ + p.ε) * N i j + η - ΔW i j := by
  simp [EHat, hij]

/-- **Lemma 3.2 (Exact Nonnegative Shift Decomposition):**
For any non-edge matrix `N` and valid perturbation `ΔW` of radius `η ≥ 0`:
1. `Ê` is entrywise nonnegative (`0 ≤ Ê i j`).
2. `Ê` dominates `(δ + ε) N` entrywise (`(δ + ε) N i j ≤ Ê i j`).
3. `perturbedA p N ΔW = ε̂ • 1 + (1 - ε̂) • J + Ê`. -/
theorem nonneg_shift_decomp {d : ℕ} (p : LegalParams)
    (N ΔW : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (hN : IsNonEdgeMatrix N) (hΔ : ValidPerturb ΔW η) :
    (∀ i j, 0 ≤ EHat p N ΔW η i j) ∧
    (∀ i j, (p.δ + p.ε) * N i j ≤ EHat p N ΔW η i j) ∧
    perturbedA p N ΔW =
      epsHat p η • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 - epsHat p η) • allOnes d + EHat p N ΔW η := by
  have hge_N : ∀ i j, (p.δ + p.ε) * N i j ≤ EHat p N ΔW η i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [EHat, hN.1 i]
    · rw [EHat_off p N ΔW η hij]
      have hhi : ΔW i j ≤ η := (abs_le.mp (hΔ.2 i j hij)).2
      linarith
  have hnn : ∀ i j, 0 ≤ EHat p N ΔW η i j := by
    intro i j
    have hN_nn : 0 ≤ N i j := by
      rcases hN.2 i j with h0 | h1 <;> linarith
    have hmul_nn : 0 ≤ (p.δ + p.ε) * N i j := mul_nonneg (le_of_lt p.hδ_add_ε_pos) hN_nn
    exact le_trans hmul_nn (hge_N i j)
  refine ⟨hnn, hge_N, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
  by_cases hij : i = j
  · subst hij
    simp [perturbedA, EHat, epsHat]
  · simp only [perturbedA, EHat, epsHat, hij, ↓reduceIte, Matrix.one_apply_ne hij, mul_zero,
      zero_add]
    ring

lemma EHat_le_two_mul_eta_of_zero {d : ℕ} (p : LegalParams)
    (N ΔW : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (hΔ : ValidPerturb ΔW η) (hη0 : 0 ≤ η) {i j : Fin d} (hNij : N i j = 0) :
    EHat p N ΔW η i j ≤ 2 * η := by
  by_cases hij : i = j
  · subst hij; simp [EHat]; linarith
  · rw [EHat_off p N ΔW η hij, hNij, mul_zero, zero_add]
    have hlo : -η ≤ ΔW i j := (abs_le.mp (hΔ.2 i j hij)).1
    linarith

/-! ### Lemma 3.3: Perturbed Zero-Row Exclusion -/

/-- **Lemma 3.3 (Perturbed Zero-Row Exclusion):**
If `(perturbedA p N ΔW) *ᵥ x = 1` has a strictly positive solution `x > 0` and
`2 (d - 1) η / (ε + η) ≤ 1 - (ε + η) / (δ + ε)`, then every nonzero column `j` of `N`
corresponds to a nonzero row `j` of `N`. -/
theorem perturbed_zero_row_exclusion {d : ℕ} (hd : 2 ≤ d) (p : LegalParams)
    (N ΔW : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (x : Fin d → ℝ)
    (hN : IsNonEdgeMatrix N) (hΔ : ValidPerturb ΔW η)
    (hη0 : 0 ≤ η)
    (hx_pos : ∀ i, 0 < x i)
    (hx : (perturbedA p N ΔW).mulVec x = fun _ => 1)
    (hzrow : 2 * ((d : ℝ) - 1) * η / (p.ε + η) ≤ 1 - (p.ε + η) / (p.δ + p.ε)) :
    ∀ j : Fin d, (∃ i : Fin d, N i j = 1) → (∃ ℓ : Fin d, N j ℓ = 1) := by
  have hdecomp := nonneg_shift_decomp p N ΔW η hN hΔ
  have hE_nn := hdecomp.1
  have hE_ge := hdecomp.2.1
  have hA_eq := hdecomp.2.2
  have hεhat_pos : 0 < epsHat p η := by unfold epsHat; linarith [p.hε_pos]
  have hδε_pos : 0 < p.δ + p.ε := p.hδ_add_ε_pos
  have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty := by
    have : NeZero d := ⟨by omega⟩
    exact Finset.univ_nonempty
  -- Row expansion using the shift decomposition:
  -- 1 = ε̂ * x r + (1 - ε̂) * S + ∑ ℓ, Ê r ℓ * x ℓ.
  let S : ℝ := ∑ ℓ : Fin d, x ℓ
  have hrow_eq : ∀ r : Fin d,
      1 = epsHat p η * x r + (1 - epsHat p η) * S + ∑ ℓ : Fin d, EHat p N ΔW η r ℓ * x ℓ := by
    intro r
    have hmul := congr_fun hx r
    simp only [hA_eq, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, allOnes_apply, mul_one] at hmul
    have hsplit : ∀ ℓ : Fin d,
        (epsHat p η * (1 : Matrix (Fin d) (Fin d) ℝ) r ℓ + (1 - epsHat p η) +
          EHat p N ΔW η r ℓ) * x ℓ =
        (if r = ℓ then epsHat p η * x r else 0) + (1 - epsHat p η) * x ℓ +
          EHat p N ΔW η r ℓ * x ℓ := by
      intro ℓ
      by_cases hrℓ : r = ℓ
      · subst hrℓ; simp; ring
      · simp [Matrix.one_apply_ne hrℓ, hrℓ]; ring
    rw [Finset.sum_congr rfl fun ℓ _ => hsplit ℓ, Finset.sum_add_distrib,
      Finset.sum_add_distrib] at hmul
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum] at hmul
    dsimp [S]
    exact hmul.symm
  -- Pick b maximizing x b = M.
  obtain ⟨b, _, hb_eq⟩ := Finset.exists_mem_eq_sup' hne_fin x
  let M : ℝ := Finset.univ.sup' hne_fin x
  have hxb : x b = M := hb_eq.symm
  have hx_le_M : ∀ ℓ : Fin d, x ℓ ≤ M := fun ℓ => Finset.le_sup' x (Finset.mem_univ ℓ)
  -- Proof by contradiction.
  intro j ⟨i, hNij⟩
  by_contra hno
  push Not at hno
  have hNj_zero : ∀ ℓ : Fin d, N j ℓ = 0 := fun ℓ =>
    (hN.2 j ℓ).resolve_right (hno ℓ)
  -- Row j upper bound: 1 ≤ ε̂ x_j + (1 - ε̂) S + 2 η (S - x_j).
  have hrow_j : 1 ≤ epsHat p η * x j + (1 - epsHat p η) * S + 2 * η * (S - x j) := by
    have hj := hrow_eq j
    have hsum_le : ∑ ℓ : Fin d, EHat p N ΔW η j ℓ * x ℓ ≤ 2 * η * (S - x j) := by
      have hpw : ∀ ℓ : Fin d,
          EHat p N ΔW η j ℓ * x ℓ ≤ if j = ℓ then 0 else 2 * η * x ℓ := by
        intro ℓ
        by_cases hjℓ : j = ℓ
        · subst hjℓ; simp
        · simp only [hjℓ, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right
            (EHat_le_two_mul_eta_of_zero p N ΔW η hΔ hη0 (hNj_zero ℓ))
            (le_of_lt (hx_pos ℓ))
      calc
        ∑ ℓ : Fin d, EHat p N ΔW η j ℓ * x ℓ
            ≤ ∑ ℓ : Fin d, (if j = ℓ then 0 else 2 * η * x ℓ) :=
              Finset.sum_le_sum fun ℓ _ => hpw ℓ
        _ = ∑ ℓ : Fin d, (2 * η * x ℓ - if j = ℓ then 2 * η * x j else 0) := by
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              by_cases hjℓ : j = ℓ
              · subst hjℓ; simp
              · simp [hjℓ]
        _ = 2 * η * (S - x j) := by
              simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
                Finset.mem_univ, ↓reduceIte]
              dsimp [S]; ring
    linarith
  -- Row i strict lower bound: (1 - ε̂) S + (δ + ε) x_j < 1.
  have hrow_i : (1 - epsHat p η) * S + (p.δ + p.ε) * x j < 1 := by
    have hi := hrow_eq i
    have hterm_ge : (p.δ + p.ε) * x j ≤ ∑ ℓ : Fin d, EHat p N ΔW η i ℓ * x ℓ := by
      have hsingle : (p.δ + p.ε) * x j ≤ EHat p N ΔW η i j * x j := by
        have h1 := hE_ge i j
        rw [hNij, mul_one] at h1
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt (hx_pos j))
      have hle_sum : EHat p N ΔW η i j * x j ≤ ∑ ℓ : Fin d, EHat p N ΔW η i ℓ * x ℓ :=
        Finset.single_le_sum (f := fun ℓ => EHat p N ΔW η i ℓ * x ℓ)
          (fun ℓ _ => mul_nonneg (hE_nn i ℓ) (le_of_lt (hx_pos ℓ)))
          (Finset.mem_univ j)
      exact le_trans hsingle hle_sum
    have hdiag_pos : 0 < epsHat p η * x i := mul_pos hεhat_pos (hx_pos i)
    linarith
  -- Row b lower bound: ε̂ M + (1 - ε̂) S ≤ 1.
  have hrow_b : epsHat p η * M + (1 - epsHat p η) * S ≤ 1 := by
    have hb := hrow_eq b
    rw [hxb] at hb
    have hsum_nn : 0 ≤ ∑ ℓ : Fin d, EHat p N ΔW η b ℓ * x ℓ :=
      Finset.sum_nonneg fun ℓ _ => mul_nonneg (hE_nn b ℓ) (le_of_lt (hx_pos ℓ))
    linarith
  -- Bound S - x j ≤ (d - 1) * M.
  have hS_sub_le : S - x j ≤ ((d : ℝ) - 1) * M := by
    have hsplit : S - x j = ∑ ℓ ∈ Finset.univ.erase j, x ℓ := by
      dsimp [S]
      have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
      linarith
    rw [hsplit]
    calc
      ∑ ℓ ∈ Finset.univ.erase j, x ℓ ≤ ∑ _ℓ ∈ Finset.univ.erase j, M :=
        Finset.sum_le_sum fun ℓ _ => hx_le_M ℓ
      _ = ((Finset.univ.erase j).card : ℝ) * M := by simp
      _ = ((d : ℝ) - 1) * M := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  -- Algebraic elimination of S and M:
  have hineq1 : (p.δ + p.ε - epsHat p η) * x j < 2 * η * ((d : ℝ) - 1) * M := by
    have h1 : (p.δ + p.ε - epsHat p η) * x j < 2 * η * (S - x j) := by linarith
    have h2 : 2 * η * (S - x j) ≤ 2 * η * (((d : ℝ) - 1) * M) :=
      mul_le_mul_of_nonneg_left hS_sub_le (by linarith)
    linarith
  have hineq2 : (epsHat p η - 2 * η * ((d : ℝ) - 1)) * M ≤ epsHat p η * x j := by
    have h1 : epsHat p η * M ≤ epsHat p η * x j + 2 * η * (S - x j) := by linarith
    have h2 : 2 * η * (S - x j) ≤ 2 * η * (((d : ℝ) - 1) * M) :=
      mul_le_mul_of_nonneg_left hS_sub_le (by linarith)
    linarith
  -- Clear denominators in hzrow:
  have hzrow_mul :
      2 * ((d : ℝ) - 1) * η * (p.δ + p.ε) ≤ (p.δ + p.ε - epsHat p η) * epsHat p η := by
    have hεhat_eq : epsHat p η = p.ε + η := rfl
    rw [← hεhat_eq] at hzrow
    have h1 : 2 * ((d : ℝ) - 1) * η / epsHat p η ≤ (p.δ + p.ε - epsHat p η) / (p.δ + p.ε) := by
      have hr : 1 - epsHat p η / (p.δ + p.ε) = (p.δ + p.ε - epsHat p η) / (p.δ + p.ε) := by
        rw [sub_div, div_self (ne_of_gt hδε_pos)]
      linarith
    rwa [div_le_div_iff₀ hεhat_pos hδε_pos] at h1
  have hcoef_pos : 0 < epsHat p η - 2 * η * ((d : ℝ) - 1) := by
    have h1 : 2 * ((d : ℝ) - 1) * η * (p.δ + p.ε) < epsHat p η * (p.δ + p.ε) := by
      have : 0 < epsHat p η ^ 2 := sq_pos_of_pos hεhat_pos
      nlinarith
    nlinarith
  -- Multiply hineq1 by (ε̂ - 2η(d-1)) > 0 and compare with hineq2 * (2η(d-1)):
  have hstep_a :
      (epsHat p η - 2 * η * ((d : ℝ) - 1)) * ((p.δ + p.ε - epsHat p η) * x j) <
      (epsHat p η - 2 * η * ((d : ℝ) - 1)) * (2 * η * ((d : ℝ) - 1) * M) :=
    mul_lt_mul_of_pos_left hineq1 hcoef_pos
  have hstep_b :
      2 * η * ((d : ℝ) - 1) * ((epsHat p η - 2 * η * ((d : ℝ) - 1)) * M) ≤
      2 * η * ((d : ℝ) - 1) * (epsHat p η * x j) :=
    mul_le_mul_of_nonneg_left hineq2 (by
      have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith)
  have hcomb :
      (epsHat p η - 2 * η * ((d : ℝ) - 1)) * (p.δ + p.ε - epsHat p η) * x j <
      2 * η * ((d : ℝ) - 1) * epsHat p η * x j := by
    linarith
  have hcancel :
      (epsHat p η - 2 * η * ((d : ℝ) - 1)) * (p.δ + p.ε - epsHat p η) <
      2 * η * ((d : ℝ) - 1) * epsHat p η := by
    nlinarith [hx_pos j]
  -- Simplify hcancel to (δ + ε - ε̂) * ε̂ < 2(d - 1)η(δ + ε), contradicting hzrow_mul.
  nlinarith

/-- Total number of directed non-edges `L = ∑_{i, j} N_{ij}`. -/
def nonEdgeCount {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, N i j

lemma nonEdgeCount_ge_dim_of_no_isolated {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ)
    (hN : IsNonEdgeMatrix N)
    (hno_iso : ∀ j : Fin d, (∃ i : Fin d, N i j = 1) ∨ (∃ ℓ : Fin d, N j ℓ = 1))
    (hzrow : ∀ j : Fin d, (∃ i : Fin d, N i j = 1) → (∃ ℓ : Fin d, N j ℓ = 1)) :
    (d : ℝ) ≤ nonEdgeCount N := by
  have hrow_ge_one : ∀ j : Fin d, (1 : ℝ) ≤ ∑ ℓ : Fin d, N j ℓ := by
    intro j
    have hex : ∃ ℓ : Fin d, N j ℓ = 1 := by
      rcases hno_iso j with hin | hout
      · exact hzrow j hin
      · exact hout
    obtain ⟨ℓ0, hℓ0⟩ := hex
    calc
      (1 : ℝ) = N j ℓ0 := hℓ0.symm
      _ ≤ ∑ ℓ : Fin d, N j ℓ :=
        Finset.single_le_sum (f := fun ℓ => N j ℓ)
          (fun ℓ _ => by rcases hN.2 j ℓ with h0 | h1 <;> linarith)
          (Finset.mem_univ ℓ0)
  calc
    (d : ℝ) = ∑ _j : Fin d, (1 : ℝ) := by simp
    _ ≤ ∑ j : Fin d, ∑ ℓ : Fin d, N j ℓ := Finset.sum_le_sum fun j _ => hrow_ge_one j

lemma nonEdgeCount_ge_two_of_nonclique {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ)
    (hN : IsNonEdgeMatrix N)
    (hnonclique : ∃ i j : Fin d, N i j = 1)
    (hzrow : ∀ j : Fin d, (∃ i : Fin d, N i j = 1) → (∃ ℓ : Fin d, N j ℓ = 1)) :
    (2 : ℝ) ≤ nonEdgeCount N := by
  obtain ⟨i, j, hNij⟩ := hnonclique
  have hij : i ≠ j := by
    intro h; subst h; rw [hN.1 i] at hNij; norm_num at hNij
  obtain ⟨ℓ, hNjℓ⟩ := hzrow j ⟨i, hNij⟩
  have hrow_nn : ∀ r : Fin d, 0 ≤ ∑ c : Fin d, N r c := fun r =>
    Finset.sum_nonneg fun c _ => by rcases hN.2 r c with h0 | h1 <;> linarith
  have hrow_i : (1 : ℝ) ≤ ∑ c : Fin d, N i c := by
    rw [← hNij]
    exact Finset.single_le_sum (f := fun c => N i c)
      (fun c _ => by rcases hN.2 i c with h0 | h1 <;> linarith) (Finset.mem_univ j)
  have hrow_j : (1 : ℝ) ≤ ∑ c : Fin d, N j c := by
    rw [← hNjℓ]
    exact Finset.single_le_sum (f := fun c => N j c)
      (fun c _ => by rcases hN.2 j c with h0 | h1 <;> linarith) (Finset.mem_univ ℓ)
  have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun r _ _ => hrow_nn r)
  rw [Finset.sum_pair hij] at hsum_ge
  unfold nonEdgeCount
  linarith

/-! ### Geneson's `c₂` Positivity Lemma -/

private lemma det_submatrix_pair {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {a b : Fin d} (hab : a ≠ b) :
    (M.submatrix (Subtype.val : ({a, b} : Finset (Fin d)) → Fin d)
      (Subtype.val : ({a, b} : Finset (Fin d)) → Fin d)).det =
      M a a * M b b - M a b * M b a := by
  let s : Finset (Fin d) := {a, b}
  let e : Fin 2 ≃ s :=
    { toFun := fun idx =>
        if idx = 0 then ⟨a, Finset.mem_insert_self a {b}⟩
        else ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
      invFun := fun x => if x.1 = a then 0 else 1
      left_inv := fun idx => by
        fin_cases idx
        · simp
        · simp [hab.symm]
      right_inv := fun x => by
        rcases Finset.mem_insert.mp x.2 with hxa | hxb
        · apply Subtype.ext; simp [hxa]
        · have hxb' : x.1 = b := Finset.mem_singleton.mp hxb
          apply Subtype.ext; simp [hxb', hab.symm] }
  rw [← Matrix.det_submatrix_equiv_self e]
  rw [Matrix.det_fin_two]
  simp [Matrix.submatrix_apply, e]

private lemma sum_powersetCard_two_minors {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard 2,
      (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det =
    ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
      (M p.1 p.1 * M p.2 p.2 - M p.1 p.2 * M p.2 p.1) := by
  symm
  refine Finset.sum_nbij (fun p : Fin d × Fin d => ({p.1, p.2} : Finset (Fin d))) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp.2)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have hlt1 : p₁.1 < p₁.2 := hp₁.2
    have hlt2 : p₂.1 < p₂.2 := hp₂.2
    have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hm3 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin d)) := by
      rw [heq]; exact Finset.mem_insert_self _ _
    have hm4 : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin d)) := by
      rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4
    ext
    · rcases hm1 with h | h <;> rcases hm3 with h' | h' <;> omega
    · rcases hm2 with h | h <;> rcases hm4 with h' | h' <;> omega
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩), rfl⟩
    · refine ⟨(b, a), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩), ?_⟩
      exact Finset.pair_comm b a
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact (det_submatrix_pair M (ne_of_lt hp.2)).symm

/-- **Geneson's `c₂` Positivity Lemma:**
For every positive-stable real `d × d` matrix `M` (`d ≥ 2`), the sum of all `2 × 2` principal
minors is strictly positive. -/
theorem c2_pos_of_posStable {d : ℕ} (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : PosStable M) :
    0 < ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
          (M p.1 p.1 * M p.2 p.2 - M p.1 p.2 * M p.2 p.1) := by
  have hcoeff := hM.charpoly_coeff_sign_pos (d - 2) (by omega)
  have hexp : d - (d - 2) = 2 := by omega
  rw [hexp] at hcoeff
  norm_num at hcoeff
  have hminors := Matrix.charpoly_coeff_eq_sum_minors M 2 (by simp [hd])
  rw [Fintype.card_fin] at hminors
  norm_num at hminors
  rw [← sum_powersetCard_two_minors, ← hminors]
  exact hcoeff

/-! ### Pair-Summation Helpers & Core `c₂` Inequality -/

private lemma card_pairs_lt (d : ℕ) :
    ((Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card : ℝ) =
      (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  have hbij :
      (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card =
      ((Finset.univ : Finset (Fin d)).powersetCard 2).card := by
    have hsum := sum_powersetCard_two_minors (M := (1 : Matrix (Fin d) (Fin d) ℝ))
    have hlhs :
        ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard 2,
          ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix (Subtype.val : s → Fin d)
            (Subtype.val : s → Fin d)).det =
        (((Finset.univ : Finset (Fin d)).powersetCard 2).card : ℝ) := by
      have h1 : ∀ s ∈ (Finset.univ : Finset (Fin d)).powersetCard 2,
          ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix (Subtype.val : s → Fin d)
            (Subtype.val : s → Fin d)).det = 1 := by
        intro s _
        have hsub : (1 : Matrix (Fin d) (Fin d) ℝ).submatrix (Subtype.val : s → Fin d)
            (Subtype.val : s → Fin d) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp
          · have hval : (i : Fin d) ≠ (j : Fin d) := fun h => hij (Subtype.ext h)
            simp [Matrix.submatrix_apply, Matrix.one_apply_ne hij, Matrix.one_apply_ne hval]
        rw [hsub, Matrix.det_one]
      rw [Finset.sum_congr rfl h1]
      simp
    have hrhs :
        ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
          ((1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.1 * (1 : Matrix (Fin d) (Fin d) ℝ) p.2 p.2 -
            (1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2 * (1 : Matrix (Fin d) (Fin d) ℝ) p.2 p.1) =
        ((Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card : ℝ) := by
      have h1 : ∀ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
          (1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.1 * (1 : Matrix (Fin d) (Fin d) ℝ) p.2 p.2 -
            (1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2 * (1 : Matrix (Fin d) (Fin d) ℝ) p.2 p.1 = 1 := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hne : p.1 ≠ p.2 := ne_of_lt hp.2
        simp [hne, hne.symm]
      rw [Finset.sum_congr rfl h1]
      simp
    rw [hlhs, hrhs] at hsum
    exact_mod_cast hsum.symm
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Nat.choose_two_right]
  have heven : 2 ∣ d * (d - 1) := Nat.even_mul_pred_self d |>.two_dvd
  cases d with
  | zero => simp
  | succ m =>
    have hcast : (((m + 1) * m / 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 2 := by
      have h2 : (2 : ℕ) ∣ (m + 1) * m := by simpa using heven
      rw [Nat.cast_div h2 (by norm_num)]
      push_cast
      ring
    simpa [Nat.succ_sub_one] using hcast

private lemma sum_pairs_symm {d : ℕ} (f : Fin d → Fin d → ℝ) (hdiag : ∀ i, f i i = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2), (f p.1 p.2 + f p.2 p.1) =
    ∑ i : Fin d, ∑ j : Fin d, f i j := by
  have hswap :
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2), f p.2 p.1 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1), f p.1 p.2 := by
    refine Finset.sum_nbij (fun p : Fin d × Fin d => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; ext <;> simp_all [Prod.mk.injEq]
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp [hp], rfl⟩
    · intro _ _; rfl
  rw [Finset.sum_add_distrib, hswap]
  have hdisj : Disjoint
      (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2))
      (Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  rw [← Finset.sum_union hdisj]
  have hunion :
      Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2) ∪
        Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1) =
      Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  rw [hunion]
  have hfull :
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2), f p.1 p.2 =
      ∑ p : Fin d × Fin d, f p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin d × Fin d => p.1 ≠ p.2)]
    have hdiag_sum :
        ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => ¬p.1 ≠ p.2), f p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
      rw [hp, hdiag]
    rw [hdiag_sum, add_zero]
  rw [hfull, Fintype.sum_prod_type]

/-- Core `c₂` upper bound linking `PosStable (perturbedA p N ΔW)` to the non-edge count `L`. -/
lemma c2_nonEdgeCount_bound {d : ℕ} (hd : 2 ≤ d) (p : LegalParams)
    (N ΔW : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (hN : IsNonEdgeMatrix N) (hΔ : ValidPerturb ΔW η)
    (hη0 : 0 ≤ η) (hη_lt : η < 1 - p.ε)
    (hPos : PosStable (perturbedA p N ΔW)) :
    ((1 - epsHat p η) / (epsHat p η) ^ 2) * ((p.δ + p.ε) * nonEdgeCount N) <
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((2 - epsHat p η) / epsHat p η) := by
  have hεhat_pos : 0 < epsHat p η := by unfold epsHat; linarith [p.hε_pos]
  have hεhat_lt_one : epsHat p η < 1 := by unfold epsHat; linarith
  have hdecomp := nonneg_shift_decomp p N ΔW η hN hΔ
  have hE_nn := hdecomp.1
  have hE_ge := hdecomp.2.1
  have hA_eq := hdecomp.2.2
  let εh : ℝ := epsHat p η
  let th : ℝ := (1 - εh) / εh
  let M : Matrix (Fin d) (Fin d) ℝ := (1 / εh) • perturbedA p N ΔW
  have hM_pos : PosStable M := hPos.smul_pos (div_pos one_pos hεhat_pos)
  have hc2 : 0 < ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
      (M q.1 q.1 * M q.2 q.2 - M q.1 q.2 * M q.2 q.1) :=
    c2_pos_of_posStable hd M hM_pos
  have hM_diag : ∀ i : Fin d, M i i = 1 + th := by
    intro i
    change (1 / εh) * perturbedA p N ΔW i i = 1 + (1 - εh) / εh
    rw [perturbedA_diag, mul_one, sub_div, div_self (ne_of_gt hεhat_pos)]
    ring
  have hM_off : ∀ {i j : Fin d}, i ≠ j → M i j = th + EHat p N ΔW η i j / εh := by
    intro i j hij
    change (1 / εh) * perturbedA p N ΔW i j = (1 - εh) / εh + EHat p N ΔW η i j / εh
    rw [hA_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij,
      mul_zero, zero_add, allOnes_apply, mul_one]
    change (1 / εh) * (1 - εh + EHat p N ΔW η i j) = (1 - εh) / εh + EHat p N ΔW η i j / εh
    ring
  have hminor_le : ∀ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
      M q.1 q.1 * M q.2 q.2 - M q.1 q.2 * M q.2 q.1 ≤
      (1 + 2 * th) - (th / εh) * (EHat p N ΔW η q.1 q.2 + EHat p N ΔW η q.2 q.1) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hne : q.1 ≠ q.2 := ne_of_lt hq.2
    rw [hM_diag q.1, hM_diag q.2, hM_off hne, hM_off hne.symm]
    have hprod_nn : 0 ≤ (EHat p N ΔW η q.1 q.2 / εh) * (EHat p N ΔW η q.2 q.1 / εh) :=
      mul_nonneg (div_nonneg (hE_nn q.1 q.2) (le_of_lt hεhat_pos))
        (div_nonneg (hE_nn q.2 q.1) (le_of_lt hεhat_pos))
    have hid :
        (1 + th) * (1 + th) -
          (th + EHat p N ΔW η q.1 q.2 / εh) * (th + EHat p N ΔW η q.2 q.1 / εh) =
        (1 + 2 * th) - (th / εh) * (EHat p N ΔW η q.1 q.2 + EHat p N ΔW η q.2 q.1) -
          (EHat p N ΔW η q.1 q.2 / εh) * (EHat p N ΔW η q.2 q.1 / εh) := by
      ring
    linarith
  have hsum_le :
      ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
        (M q.1 q.1 * M q.2 q.2 - M q.1 q.2 * M q.2 q.1) ≤
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + 2 * th) -
        (th / εh) * ∑ i : Fin d, ∑ j : Fin d, EHat p N ΔW η i j := by
    calc
      ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
          (M q.1 q.1 * M q.2 q.2 - M q.1 q.2 * M q.2 q.1)
          ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
              ((1 + 2 * th) - (th / εh) * (EHat p N ΔW η q.1 q.2 + EHat p N ΔW η q.2 q.1)) :=
            Finset.sum_le_sum hminor_le
      _ = ((Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2)).card : ℝ) * (1 + 2 * th) -
            (th / εh) * ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d => q.1 < q.2),
              (EHat p N ΔW η q.1 q.2 + EHat p N ΔW η q.2 q.1) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ = ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + 2 * th) -
            (th / εh) * ∑ i : Fin d, ∑ j : Fin d, EHat p N ΔW η i j := by
            rw [card_pairs_lt d, sum_pairs_symm (fun i j => EHat p N ΔW η i j) (EHat_diag p N ΔW η)]
  have hE_sum_ge : (p.δ + p.ε) * nonEdgeCount N ≤ ∑ i : Fin d, ∑ j : Fin d, EHat p N ΔW η i j := by
    unfold nonEdgeCount
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hE_ge i j
  have hth_div_nn : 0 ≤ th / εh := by
    dsimp [th]
    exact div_nonneg (div_nonneg (by linarith) (le_of_lt hεhat_pos)) (le_of_lt hεhat_pos)
  have hcomb : (th / εh) * ((p.δ + p.ε) * nonEdgeCount N) <
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + 2 * th) := by
    have hmul_le := mul_le_mul_of_nonneg_left hE_sum_ge hth_div_nn
    linarith
  have hth_eq : th / εh = (1 - εh) / εh ^ 2 := by
    dsimp [th]; field_simp [ne_of_gt hεhat_pos]
  have h12th_eq : 1 + 2 * th = (2 - εh) / εh := by
    dsimp [th]
    rw [sub_div, sub_div, div_self (ne_of_gt hεhat_pos)]
    ring
  rw [hth_eq, h12th_eq] at hcomb
  exact hcomb

/-! ### Theorem 3.4 (2A): Linear `O(n)` Global Exclusion for Non-Isolated Supports -/

/-- **Theorem 3.4 / 2A (Linear Global Exclusion for Non-Isolated Supports):**
If a non-clique support of size `d ≥ 2` has no isolated vertices in its non-edge digraph,
satisfies the zero-row condition, and admits a positive-stable fixed point of the perturbed CTLN,
then:
1. `(δ + ε)(1 - ε - η) / (ε + η) < (d - 1)(2 - ε - η) / 2`, and equivalently
2. `q_eff = (δ - η)(1 - ε - η) / (ε + η) < d - 2 - ((d - 3) / 2)(ε + η)`. -/
theorem global_linear_bound_2A {d : ℕ} (hd : 2 ≤ d) (p : LegalParams)
    (N ΔW : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (hN : IsNonEdgeMatrix N) (hΔ : ValidPerturb ΔW η)
    (hη0 : 0 ≤ η) (hη_lt : η < 1 - p.ε)
    (hno_iso : ∀ j : Fin d, (∃ i : Fin d, N i j = 1) ∨ (∃ ℓ : Fin d, N j ℓ = 1))
    (hzrow : 2 * ((d : ℝ) - 1) * η / (p.ε + η) ≤ 1 - (p.ε + η) / (p.δ + p.ε))
    (hfp : ∃ x : Fin d → ℝ, (∀ i, 0 < x i) ∧ (perturbedA p N ΔW).mulVec x = fun _ => 1)
    (hPos : PosStable (perturbedA p N ΔW)) :
    (p.δ + p.ε) * (1 - p.ε - η) / (p.ε + η) < ((d : ℝ) - 1) * (2 - p.ε - η) / 2 ∧
    (p.δ - η) * (1 - p.ε - η) / (p.ε + η) < (d : ℝ) - 2 - ((d : ℝ) - 3) / 2 * (p.ε + η) := by
  obtain ⟨x, hx_pos, hx⟩ := hfp
  have hzr := perturbed_zero_row_exclusion hd p N ΔW η x hN hΔ hη0 hx_pos hx hzrow
  have hL_ge : (d : ℝ) ≤ nonEdgeCount N := nonEdgeCount_ge_dim_of_no_isolated N hN hno_iso hzr
  have hc2 := c2_nonEdgeCount_bound hd p N ΔW η hN hΔ hη0 hη_lt hPos
  have hεhat_pos : 0 < p.ε + η := by linarith [p.hε_pos]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1e_nn : 0 ≤ (1 - (p.ε + η)) / (p.ε + η) ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg _)
  have hmul_L :
      ((1 - (p.ε + η)) / (p.ε + η) ^ 2) * ((p.δ + p.ε) * (d : ℝ)) ≤
      ((1 - (p.ε + η)) / (p.ε + η) ^ 2) * ((p.δ + p.ε) * nonEdgeCount N) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_ge (le_of_lt p.hδ_add_ε_pos)) h1e_nn
  have hstrict :
      ((1 - (p.ε + η)) / (p.ε + η) ^ 2) * ((p.δ + p.ε) * (d : ℝ)) <
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((2 - (p.ε + η)) / (p.ε + η)) := by
    unfold epsHat at hc2
    exact lt_of_le_of_lt hmul_L hc2
  -- Cancel d / (ε + η) > 0 from both sides.
  have hmain : (p.δ + p.ε) * (1 - p.ε - η) / (p.ε + η) < ((d : ℝ) - 1) * (2 - p.ε - η) / 2 := by
    have hfactor : 0 < (d : ℝ) / (p.ε + η) := div_pos hd_pos hεhat_pos
    have hlhs :
        ((1 - (p.ε + η)) / (p.ε + η) ^ 2) * ((p.δ + p.ε) * (d : ℝ)) =
        ((d : ℝ) / (p.ε + η)) * ((p.δ + p.ε) * (1 - p.ε - η) / (p.ε + η)) := by
      field_simp [ne_of_gt hεhat_pos]; ring
    have hrhs :
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((2 - (p.ε + η)) / (p.ε + η)) =
        ((d : ℝ) / (p.ε + η)) * (((d : ℝ) - 1) * (2 - p.ε - η) / 2) := by
      field_simp [ne_of_gt hεhat_pos]; ring
    rw [hlhs, hrhs] at hstrict
    exact lt_of_mul_lt_mul_left hstrict (le_of_lt hfactor)
  refine ⟨hmain, ?_⟩
  have hshift :
      (p.δ + p.ε) * (1 - p.ε - η) / (p.ε + η) =
      (p.δ - η) * (1 - p.ε - η) / (p.ε + η) + (1 - p.ε - η) := by
    field_simp [ne_of_gt hεhat_pos]
    ring
  linarith

/-! ### Theorem 3.5 (2B): Unconditional All-Subset Global Exclusion Bound -/

/-- **Theorem 3.5 / 2B (Unconditional All-Subset Global Exclusion):**
For any `n ≥ 2` and any non-clique subset of size `2 ≤ d ≤ n`, if the zero-row condition holds
at `n` and
`(δ + ε)(1 - ε - η) / (ε + η) ≥ (n(n - 1) / 4)(2 - ε - η)`,
then no valid perturbation of radius `η` allows that subset to support a positive-stable
fixed point. -/
theorem global_unconditional_bound_2B {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) (p : LegalParams)
    (N ΔW : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (hN : IsNonEdgeMatrix N)
    (hnonclique : ∃ i j : Fin d, N i j = 1)
    (hΔ : ValidPerturb ΔW η)
    (hη0 : 0 ≤ η) (hη_lt : η < 1 - p.ε)
    (hzrow_n : 2 * ((n : ℝ) - 1) * η / (p.ε + η) ≤ 1 - (p.ε + η) / (p.δ + p.ε))
    (hbound : ((n : ℝ) * ((n : ℝ) - 1) / 4) * (2 - p.ε - η) ≤
      (p.δ + p.ε) * (1 - p.ε - η) / (p.ε + η)) :
    ¬ ((∃ x : Fin d → ℝ, (∀ i, 0 < x i) ∧ (perturbedA p N ΔW).mulVec x = fun _ => 1) ∧
       PosStable (perturbedA p N ΔW)) := by
  rintro ⟨⟨x, hx_pos, hx⟩, hPos⟩
  have hεhat_pos : 0 < p.ε + η := by linarith [p.hε_pos]
  have hdnR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- The zero-row condition at n implies the zero-row condition at d ≤ n.
  have hzrow_d : 2 * ((d : ℝ) - 1) * η / (p.ε + η) ≤ 1 - (p.ε + η) / (p.δ + p.ε) := by
    have hle : 2 * ((d : ℝ) - 1) * η / (p.ε + η) ≤ 2 * ((n : ℝ) - 1) * η / (p.ε + η) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hεhat_pos)
      nlinarith
    exact le_trans hle hzrow_n
  have hzr := perturbed_zero_row_exclusion hd p N ΔW η x hN hΔ hη0 hx_pos hx hzrow_d
  have hL_ge2 : (2 : ℝ) ≤ nonEdgeCount N := nonEdgeCount_ge_two_of_nonclique N hN hnonclique hzr
  have hc2 := c2_nonEdgeCount_bound hd p N ΔW η hN hΔ hη0 hη_lt hPos
  have h1e_nn : 0 ≤ (1 - (p.ε + η)) / (p.ε + η) ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg _)
  have hmul_2 :
      ((1 - (p.ε + η)) / (p.ε + η) ^ 2) * ((p.δ + p.ε) * 2) ≤
      ((1 - (p.ε + η)) / (p.ε + η) ^ 2) * ((p.δ + p.ε) * nonEdgeCount N) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_ge2 (le_of_lt p.hδ_add_ε_pos)) h1e_nn
  have hstrict :
      ((1 - (p.ε + η)) / (p.ε + η) ^ 2) * ((p.δ + p.ε) * 2) <
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((2 - (p.ε + η)) / (p.ε + η)) := by
    unfold epsHat at hc2
    exact lt_of_le_of_lt hmul_2 hc2
  have hdn_prod : (d : ℝ) * ((d : ℝ) - 1) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    nlinarith
  have h2e_pos : 0 < (2 - (p.ε + η)) / (p.ε + η) :=
    div_pos (by linarith [p.hε_lt_one]) hεhat_pos
  have hstrict_n :
      ((1 - (p.ε + η)) / (p.ε + η) ^ 2) * ((p.δ + p.ε) * 2) <
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((2 - (p.ε + η)) / (p.ε + η)) := by
    have hle :
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * ((2 - (p.ε + η)) / (p.ε + η)) ≤
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((2 - (p.ε + η)) / (p.ε + η)) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h2e_pos)
    exact lt_of_lt_of_le hstrict hle
  -- Cancel 2 / (ε + η) > 0 to contradict hbound.
  have hfactor : 0 < (2 : ℝ) / (p.ε + η) := div_pos two_pos hεhat_pos
  have hlhs :
      ((1 - (p.ε + η)) / (p.ε + η) ^ 2) * ((p.δ + p.ε) * 2) =
      ((2 : ℝ) / (p.ε + η)) * ((p.δ + p.ε) * (1 - p.ε - η) / (p.ε + η)) := by
    field_simp [ne_of_gt hεhat_pos]; ring
  have hrhs :
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((2 - (p.ε + η)) / (p.ε + η)) =
      ((2 : ℝ) / (p.ε + η)) * (((n : ℝ) * ((n : ℝ) - 1) / 4) * (2 - p.ε - η)) := by
    field_simp [ne_of_gt hεhat_pos]; ring
  rw [hlhs, hrhs] at hstrict_n
  have hlt := lt_of_mul_lt_mul_left hstrict_n (le_of_lt hfactor)
  linarith

end PerturbedCTLN
