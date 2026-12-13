# Perturbed CTLN: Global Robust Stability Radii & Quantization Bounds

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25159806.svg)](https://doi.org/10.5281/zenodo.25159806)

Companion Lean 4 (`v4.33.1` + Mathlib `v4.33.1`) formalization, numerical corroboration scripts, benchmark data, and LaTeX manuscript for:

> **Weida Liu**, *Global Robust Stability Radii and Quantization Bounds for Perturbed Combinatorial Threshold-Linear Networks* (v1.1, December 2026).

- **Manuscript (LaTeX source, current)**: [`Paper4_Perturbed_CTLN_v1.1.tex`](Paper4_Perturbed_CTLN_v1.1.tex)
- **Manuscript (compiled PDF, current)**: [`Paper4_Perturbed_CTLN_v1.1.pdf`](Paper4_Perturbed_CTLN_v1.1.pdf) (18 pages; previous archive: [`v1.0.tex`](Paper4_Perturbed_CTLN_v1.0.tex) / [`v1.0.pdf`](Paper4_Perturbed_CTLN_v1.0.pdf))
- **GitHub Repository**: [`https://github.com/liuweid95-hash/ctln-perturbed-robustness`](https://github.com/liuweid95-hash/ctln-perturbed-robustness) (Latest Release [`v1.1.0`](https://github.com/liuweid95-hash/ctln-perturbed-robustness/releases/tag/v1.1.0))
- **Zenodo Archive**: Version DOI (`v1.1.0`) [`10.5281/zenodo.25159806`](https://doi.org/10.5281/zenodo.25159806) | Concept DOI (all versions) [`10.5281/zenodo.25090478`](https://doi.org/10.5281/zenodo.25090478) | `v1.0.0` DOI [`10.5281/zenodo.25090479`](https://doi.org/10.5281/zenodo.25090479)

---

## Imported Foundations vs. New Results & Formalization Scope

This repository clearly separates imported mathematical and library foundations from the new results proved in Paper 4, and explicitly delineates what is machine-checked in Lean 4 versus numerically corroborated in Python:

- **Imported Foundations**:
  - CTLN weight-matrix model, legal parameter regime $q = \delta(1-\varepsilon)/\varepsilon > 1$, and unperturbed target-free clique stability from Curto, Geneson, and Morrison (2024).
  - The second elementary symmetric principal-minor Hurwitz criterion ($c_2 > 0$) framework from Geneson (2026).
  - Canonical quadruped Walk ($C_4$) and Bound/Trot cyclic-union ($n=6$) CPG motifs from Londoño Álvarez, Morrison, and Curto (2026).
  - Lean 4.33.1 & Mathlib `v4.33.1` infrastructure (notably `Matrix.charpoly_coeff_eq_sum_minors`, polynomial algebra, and compactness lemmas).
- **New Results Machine-Checked in Lean 4 (`PerturbedCTLN/`, 3,346 lines)**:
  - All core algebraic, spectral, and exactness theorems of **Theorem 2.1** (local target-free clique Hurwitz, positivity, off-neuron negativity, two-phase hierarchy, and explicit extremal adversarial matrices), **Lemmas 3.2–3.3 & Theorems 3.4–3.5** (exact nonnegative shift decomposition, perturbed zero-row exclusion, $c_2 > 0$ bridge, linear $O(n)$ non-isolated bound, and unconditional all-subset bound), and **Theorem 4.1 & Corollaries 4.2–4.3** ($d=1$, $d=2$, self-contained Wielandt compact-simplex Collatz–Wielandt lower bound for $d \ge 3$, dimension-free $k$-cycle exclusion, bounded in-degree exclusion, exact $C_3$ spectral-crossing threshold on $(\delta-\varepsilon)/2 < \eta < (3+\delta-\varepsilon)/2$, and optimal $\delta = 3\varepsilon$ CPG design law).
  - Verified with `lake build --no-ansi` (**3,395 jobs, 0 errors, 0 warnings, 0 `sorry`**) and `#print axioms` audit (**standard axioms `[propext, Classical.choice, Quot.sound]` only**).
- **Analytic Prose & Numerical Corroboration (Not Formalized in Lean 4)**:
  - The rank-1 determinant formula for $K_d \setminus \{0\to 1\}$ (Proposition 3.1) and logarithmic bit-width translations (Corollaries 5.1–5.3) are elementary analytic derivations in the manuscript.
  - Pure-Python scripts in [`scripts/`](scripts/) provide finite numerical corroboration of the extremal matrix residuals (Table 1), RK4 ODE limit-cycle trajectories (Figure 3), and low-bit quantization / RRAM Gaussian variability benchmarks on quadruped CPGs (Section 5.1, Table 2, Figure 4).

---

## Theorem-to-Lean Module Mapping

All Lean 4 submodules reside under [`PerturbedCTLN/`](PerturbedCTLN/) and are re-exported by [`PerturbedCTLN.lean`](PerturbedCTLN.lean).

| Module | Lines | Paper Results | Key Machine-Checked Theorems (`namespace PerturbedCTLN`) |
| :--- | ---: | :--- | :--- |
| [`PerturbedCTLN.lean`](PerturbedCTLN.lean) | 4 | Root export | Imports all 4 submodules |
| [`PerturbedCTLN/Basic.lean`](PerturbedCTLN/Basic.lean) | 475 | Def. 1.1, stability algebra | `LegalParams`, `ValidPerturb`, `PosStable`, `alternatingPos_of_all_roots_re_pos`, `PosStable.charpoly_coeff_sign_pos`, `PosStable.det_pos`, `PosStable.isUnit_det` |
| [`PerturbedCTLN/CliqueRobustness.lean`](PerturbedCTLN/CliqueRobustness.lean) | 1,152 | Theorem 2.1 | `clique_hurwitz_bound`, `clique_positivity_bound`, `clique_off_neuron_negativity`, `clique_two_phase_hierarchy`, `clique_exactness_witnesses` |
| [`PerturbedCTLN/GlobalPerturbedTFC.lean`](PerturbedCTLN/GlobalPerturbedTFC.lean) | 714 | Lemmas 3.2–3.3, Thms. 3.4–3.5 | `nonneg_shift_decomp`, `perturbed_zero_row_exclusion`, `c2_pos_of_posStable`, `global_linear_bound_2A`, `global_unconditional_bound_2B` |
| [`PerturbedCTLN/CycleCPGRobustness.lean`](PerturbedCTLN/CycleCPGRobustness.lean) | 1,001 | Thm. 4.1, Cors. 4.2–4.3 | `cpg_exclude_size_one`, `cpg_exclude_size_two`, `collatz_wielandt_lower_bound`, `not_posStable_of_pos_rowSum_gt_trace`, `low_indegree_exclusion`, `cycle_cpg_global_exclusion`, `c3_hopf_exactness`, `optimal_cpg_design_law` |
| **Total** | **3,346** | **Thms. 2.1–4.1, Cors. 4.2–4.3** | **7 top-level acceptance theorems + 11 core supporting theorems/lemmas** |

---

## Reproducibility Guide

### 1. Lean 4.33.1 Formalization & Axiom Audit

Toolchain pinned via [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.33.1`), [`lakefile.toml`](lakefile.toml), and [`lake-manifest.json`](lake-manifest.json) (Mathlib `v4.33.1`, commit `0df444a360eaa60ab8c11dca51a86af692955474`).

```bash
# Optional: download precompiled Mathlib oleans to avoid rebuilding Mathlib
lake exe cache get

# Build all PerturbedCTLN modules from scratch (0 errors, 0 warnings, 0 sorry)
lake build --no-ansi

# Audit axioms for all 7 top-level acceptance theorems and 11 core supporting lemmas
lake env lean scripts/check_axioms.lean
```

Every theorem printed by `scripts/check_axioms.lean` depends exclusively on `[propext, Classical.choice, Quot.sound]`.

### 2. Pure-Python Numerical Corroboration & Figure Data Generation

All Python scripts use **only the Python 3 standard library** (zero external dependencies) and deterministic seeds (`random.Random(20261211)`):

```bash
# 1. Read-only numerical corroboration (Table 1 extremal residuals, Lemma 3.3, C_3 Hopf & RK4 ODE)
python3 scripts/verify_all_paper4.py

# 2. Regenerate pgfplots data (data/fig1_clique.dat, fig2_phase.dat, c3_default.dat, c3_optimal.dat)
#    and standalone preview SVGs (figures/fig1..3*.svg)
python3 scripts/generate_figures_and_tables.py

# 3. Run Quadruped Walk (C_4) & Bound/Trot (n=6) low-bit quantization & RRAM Gaussian benchmark
#    (reproduces Table 2, data/quadruped_rram.dat, and figures/fig4_quadruped_rram.svg)
python3 scripts/quadruped_rram_benchmark.py
```

### 3. Compiling the Manuscript

All four figures in [`Paper4_Perturbed_CTLN_v1.1.tex`](Paper4_Perturbed_CTLN_v1.1.tex) are rendered natively via `pgfplots` (`compat=1.18`) directly from [`data/`](data/).

```bash
# Standard TeX Live / arXiv workflow (two passes for cross-references)
pdflatex Paper4_Perturbed_CTLN_v1.1.tex
pdflatex Paper4_Perturbed_CTLN_v1.1.tex

# Alternative single-command build with Tectonic
tectonic Paper4_Perturbed_CTLN_v1.1.tex
```

---

## Repository Structure

```text
.
├── PerturbedCTLN.lean                  # Root Lean 4 module
├── PerturbedCTLN/
│   ├── Basic.lean                      # Core CTLN definitions & positive-stability algebra
│   ├── CliqueRobustness.lean           # Theorem 2.1 & explicit adversarial witnesses
│   ├── GlobalPerturbedTFC.lean         # Lemmas 3.2–3.3 & Theorems 3.4–3.5
│   └── CycleCPGRobustness.lean         # Theorem 4.1 & Corollaries 4.2–4.3 (Wielandt simplex proof)
├── lean-toolchain                      # leanprover/lean4:v4.33.1
├── lakefile.toml                       # Lake package config
├── lake-manifest.json                  # Pinned Mathlib v4.33.1 manifest
├── scripts/
│   ├── check_axioms.lean               # One-shot #print axioms audit for all 18 audited theorems
│   ├── verify_all_paper4.py            # Read-only numerical corroboration (Table 1, Lemma 3.3, C_3)
│   ├── generate_figures_and_tables.py  # Generates data/{fig1,fig2,c3_*}.dat & figures/fig1..3*.svg
│   └── quadruped_rram_benchmark.py     # Quadruped quantization & RRAM Monte Carlo benchmark
├── data/                               # pgfplots .dat files embedded by Paper4_Perturbed_CTLN_v1.1.tex
├── figures/                            # Standalone SVG previews of Figures 1–4
├── Paper4_Perturbed_CTLN_v1.1.tex      # Revised manuscript LaTeX source (v1.1)
├── Paper4_Perturbed_CTLN_v1.1.pdf      # Revised compiled manuscript (v1.1, 18 pages)
├── Paper4_Perturbed_CTLN_v1.0.tex      # Archived v1.0 manuscript source
├── Paper4_Perturbed_CTLN_v1.0.pdf      # Archived v1.0 compiled manuscript (17 pages)
├── LICENSE                             # MIT License
└── README.md
```

---

## License

The Lean 4 formalization, Python scripts, and repository documentation are released under the **MIT License** (see [`LICENSE`](LICENSE)). Cited mathematical results and quadruped gait motifs belong to their respective referenced publications.
