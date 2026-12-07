import Mathlib.Data.Nat.Basic
import Mathlib.Basic.Real.Basic          -- Use Mathlib.Data.Real.Basic on upstream Mathlib4
import Mathlib.Analysis.Real.Sqrt        -- Use Mathlib.Data.Real.Sqrt on upstream Mathlib4
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

import TopologicalEntropicPeriodicTable.SOFTWARE_CORE
import TopologicalEntropicPeriodicTable.PHYSICAL_HARDWARE_SHELL
import TopologicalEntropicPeriodicTable.DYNAMIC_LOOM_KINEMATICS
import TopologicalEntropicPeriodicTable.Space_Time_and_Existence
import TopologicalEntropicPeriodicTable.Topological_Electrodynamics

/-!
Copyright (c) 2026 David Noel Lynch (~3K) & The Unified Field Architecture Group.
Released under Apache 2.0 license as described in the file LICENSE.

# A Topologically Electrodynamic Alpha: ZFPD 3 (`Topologically_Electrodynamic_Alpha.lean`)
Machine-checked formalization of all new definitions, historical/algebraic audits,
dynamical theorems, Discrete Exterior Calculus (DEC) foundations, and falsification
benchmarks introduced in "A Topologically Electrodynamic Alpha: ZFPD 3"
(DOI: 10.5281/zenodo.22777263), deduplicated strictly against the existing
`TopologicalEntropicPeriodicTable` Lean 4 suite.

Zero `s o r r y` placeholders. Zero custom axioms.
-/

set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace KnoWellianTopologicallyElectrodynamicAlpha

open KnoWellianTopologicalElectrodynamics

noncomputable section

-- ============================================================================
-- SECTION 1: SOMMERFELD HIERARCHY, BORN–INFELD & WYLER SCALING AUDITS
-- ============================================================================

/-- CODATA 2022 recommended inverse fine-structure constant `α_obs⁻¹ = 137.035999177(21)`. -/
def alpha_obs_inv_2022 : ℝ := 137.035999177
def sigma_alpha_2022 : ℝ := 2.1e-8

/-- Sommerfeld fine-structure constant `α = e² / (4π ε₀ ℏ c)`. -/
def sommerfeldAlpha (e eps0 hbar c : ℝ) : ℝ :=
  e^2 / (4 * Real.pi * eps0 * hbar * c)

/-- Classical electron radius `r_e = e² / (4π ε₀ m_e c²)`. -/
def classicalElectronRadius (e eps0 m_e c : ℝ) : ℝ :=
  e^2 / (4 * Real.pi * eps0 * m_e * c^2)

/-- Reduced electron Compton wavelength `λbar_C = ℏ / (m_e c)`. -/
def reducedComptonWavelength (hbar m_e c : ℝ) : ℝ :=
  hbar / (m_e * c)

/-- Bohr atomic radius `a_0 = 4π ε₀ ℏ² / (m_e e²)`. -/
def bohrRadius (eps0 hbar m_e e : ℝ) : ℝ :=
  (4 * Real.pi * eps0 * hbar^2) / (m_e * e^2)

/-- Theorem (Section 1.1): Sommerfeld's geometric hierarchy `r_e = α λbar_C = α² a_0`. -/
theorem sommerfeld_length_hierarchy (e eps0 hbar m_e c : ℝ)
    (he : e ≠ 0) (heps : eps0 ≠ 0) (hhbar : hbar ≠ 0) (hm : m_e ≠ 0) (hc : c ≠ 0) :
    let α := sommerfeldAlpha e eps0 hbar c
    let r_e := classicalElectronRadius e eps0 m_e c
    let lam_bar := reducedComptonWavelength hbar m_e c
    let a_0 := bohrRadius eps0 hbar m_e e
    r_e = α * lam_bar ∧ lam_bar = α * a_0 ∧ r_e = α^2 * a_0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp only [sommerfeldAlpha, classicalElectronRadius, reducedComptonWavelength, bohrRadius]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- Born–Infeld nonlinear electrodynamic Lagrangian density (Section 1.2.2):
    `L_BI = b² [1 - √(1 - (E² - c²B²)/b² - (E·cB)²/b⁴)]`. -/
def bornInfeldLagrangian (b E2 B2 EdotB c : ℝ) : ℝ :=
  b^2 * (1 - Real.sqrt (1 - (E2 - c^2 * B2) / b^2 - (EdotB * c)^2 / b^4))

/-- Theorem (Section 1.2.2): Born–Infeld Lagrangian vanishes identically in vacuum (`E = B = 0`). -/
theorem born_infeld_zero_field (b c : ℝ) :
    bornInfeldLagrangian b 0 0 0 c = 0 := by
  dsimp [bornInfeldLagrangian]
  have h_one : (1 : ℝ) - (0 - c^2 * 0) / b^2 - (0 * c)^2 / b^4 = 1 := by ring
  rw [h_one, Real.sqrt_one]
  ring

/-- Theorem (Section 1.2.2): In pure electrostatic fields (`B = 0`), Born–Infeld imposes
    a finite field ceiling `E² ≤ b²` and bounds `0 ≤ L_BI ≤ b²`. -/
theorem born_infeld_electrostatic_bounds (b E2 c : ℝ)
    (hb : 0 < b) (hE2_nonneg : 0 ≤ E2) (hE2_le : E2 ≤ b^2) :
    0 ≤ bornInfeldLagrangian b E2 0 0 c ∧ bornInfeldLagrangian b E2 0 0 c ≤ b^2 := by
  have hb2 : 0 < b^2 := by positivity
  have h_arg_eq : 1 - (E2 - c^2 * 0) / b^2 - (0 * c)^2 / b^4 = 1 - E2 / b^2 := by ring
  have h_div_nonneg : 0 ≤ E2 / b^2 := div_nonneg hE2_nonneg (le_of_lt hb2)
  have h_div_le : E2 / b^2 ≤ 1 := (div_le_one hb2).mpr hE2_le
  have h_arg_le : 1 - E2 / b^2 ≤ 1 := by linarith
  have h_sqrt_nonneg : 0 ≤ Real.sqrt (1 - E2 / b^2) := Real.sqrt_nonneg _
  have h_sqrt_le : Real.sqrt (1 - E2 / b^2) ≤ 1 := by
    calc Real.sqrt (1 - E2 / b^2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h_arg_le
      _ = 1 := Real.sqrt_one
  dsimp [bornInfeldLagrangian]
  rw [h_arg_eq]
  constructor
  · exact mul_nonneg (le_of_lt hb2) (by linarith)
  · nlinarith

/-- Theorem (Section 1.2.2): Weak-field Maxwell envelope `(1/2)(E² - c²B²) ≤ L_BI ≤ E² - c²B²`
    when `E·B = 0` and `0 ≤ E² - c²B² ≤ b²`. -/
theorem born_infeld_weak_field_envelope (b E2 B2 c : ℝ)
    (hb : 0 < b) (h_nonneg : 0 ≤ E2 - c^2 * B2) (h_le : E2 - c^2 * B2 ≤ b^2) :
    (1 / 2 : ℝ) * (E2 - c^2 * B2) ≤ bornInfeldLagrangian b E2 B2 0 c ∧
    bornInfeldLagrangian b E2 B2 0 c ≤ E2 - c^2 * B2 := by
  have hb2 : 0 < b^2 := by positivity
  set u := (E2 - c^2 * B2) / b^2
  have hu_nonneg : 0 ≤ u := div_nonneg h_nonneg (le_of_lt hb2)
  have hu_le : u ≤ 1 := (div_le_one hb2).mpr h_le
  have h_arg_eq : 1 - (E2 - c^2 * B2) / b^2 - (0 * c)^2 / b^4 = 1 - u := by
    dsimp [u]; ring
  have h_sq_s : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hs_nonneg : 0 ≤ Real.sqrt (1 - u) := Real.sqrt_nonneg (1 - u)
  have hs_le : Real.sqrt (1 - u) ≤ 1 := by
    calc Real.sqrt (1 - u) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have h_u_eq : b^2 * u = E2 - c^2 * B2 := by
    dsimp [u]; field_simp
  have h_lag_eq : bornInfeldLagrangian b E2 B2 0 c = b^2 * (1 - Real.sqrt (1 - u)) := by
    dsimp [bornInfeldLagrangian]
    rw [h_arg_eq]
  rw [h_lag_eq, ← h_u_eq]
  constructor
  · have h1 : (1 / 2 : ℝ) * u ≤ 1 - Real.sqrt (1 - u) := by nlinarith
    nlinarith [hb2]
  · have h2 : 1 - Real.sqrt (1 - u) ≤ u := by nlinarith
    nlinarith [hb2]

/-- Wyler's 1969 formula in reduced form: `(16π³/9) * (120 / π)^(1/4)`. -/
def wylerInvAlpha : ℝ :=
  (16 * Real.pi^3 / 9) * Real.sqrt (Real.sqrt (120 / Real.pi))

/-- Wyler's 1969 formula in original SO(5,2) volume-ratio form: `(8π⁴/9) * (1920 / π⁵)^(1/4)`. -/
def wylerInvAlphaSO52 : ℝ :=
  (8 * Real.pi^4 / 9) * Real.sqrt (Real.sqrt (1920 / Real.pi^5))

/-- Theorem (Section 1.3.1): Exact algebraic equivalence of Wyler's two presentations. -/
theorem wyler_forms_equiv : wylerInvAlphaSO52 = wylerInvAlpha := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_inner_eq : (1920 / Real.pi^5) = (120 / Real.pi) * ((2 / Real.pi)^2)^2 := by
    field_simp; ring
  have h_rt1 : Real.sqrt (1920 / Real.pi^5) = Real.sqrt (120 / Real.pi) * (2 / Real.pi)^2 := by
    rw [h_inner_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h_rt2 : Real.sqrt (Real.sqrt (1920 / Real.pi^5)) =
      Real.sqrt (Real.sqrt (120 / Real.pi)) * (2 / Real.pi) := by
    rw [h_rt1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  dsimp [wylerInvAlphaSO52, wylerInvAlpha]
  rw [h_rt2]
  field_simp
  ring

/-- Shared tight bounds on `π`, `π²`, and `π³` derived directly from Mathlib's `pi_gt_d20` / `pi_lt_d20`. -/
private lemma pi_tight_powers :
    ((3.14159265358979323846 : ℝ) < Real.pi ∧ Real.pi < 3.14159265358979323847) ∧
    ((9.869604401089358618 : ℝ) < Real.pi^2 ∧ Real.pi^2 < 9.86960440108935862) ∧
    ((31.0062766802998201753 : ℝ) < Real.pi^3 ∧ Real.pi^3 < 31.0062766802998201757) := by
  have hl := Real.pi_gt_d20
  have hu := Real.pi_lt_d20
  have l2 : (3.14159265358979323846 : ℝ)^2 < Real.pi^2 := by gcongr
  have u2 : Real.pi^2 < (3.14159265358979323847 : ℝ)^2 := by gcongr
  have l3 : (3.14159265358979323846 : ℝ)^3 < Real.pi^3 := by gcongr
  have u3 : Real.pi^3 < (3.14159265358979323847 : ℝ)^3 := by gcongr
  refine ⟨⟨hl, hu⟩,
    ⟨lt_of_le_of_lt (by norm_num) l2, lt_of_lt_of_le u2 (by norm_num)⟩,
    ⟨lt_of_le_of_lt (by norm_num) l3, lt_of_lt_of_le u3 (by norm_num)⟩⟩

/-- Theorem (Section 1.3.1–1.3.2): Machine-verified bounds `137.036079 < α_W⁻¹ < 137.036085`
    and proof that Wyler's value deviates from CODATA 2022 by `> 7.9e-5` (`> 0.58 ppm`,
    thousands of `2.1e-8` standard deviations). -/
theorem validate_wyler_inv_alpha_bounds :
    (137.036079 : ℝ) < wylerInvAlpha ∧
    wylerInvAlpha < 137.036085 ∧
    wylerInvAlpha - alpha_obs_inv_2022 > 7.9e-5 := by
  obtain ⟨⟨h_pi_lb, h_pi_ub⟩, _, ⟨h_pi3_lb, h_pi3_ub⟩⟩ := pi_tight_powers
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_pref_lb : (55.122269653 : ℝ) < 16 * Real.pi^3 / 9 := by linarith
  have h_pref_ub : 16 * Real.pi^3 / 9 < 55.122269655 := by linarith
  have h_rat_lb : (38.19718634 : ℝ) < 120 / Real.pi := by
    rw [lt_div_iff₀ h_pi_pos]
    nlinarith
  have h_rat_ub : 120 / Real.pi < 38.19718635 := by
    rw [div_lt_iff₀ h_pi_pos]
    nlinarith
  have h_rt1_lb : (6.180387 : ℝ) < Real.sqrt (120 / Real.pi) := by
    have h0 : (6.180387 : ℝ)^2 < 38.19718634 := by norm_num
    have h1 := Real.sqrt_lt_sqrt (by norm_num) (by linarith : (6.180387 : ℝ)^2 < 120 / Real.pi)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have h_rt1_ub : Real.sqrt (120 / Real.pi) < 6.1803874 := by
    have h0 : (38.19718635 : ℝ) < 6.1803874^2 := by norm_num
    have h1 := Real.sqrt_lt_sqrt (by positivity) (by linarith : 120 / Real.pi < 6.1803874^2)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have h_rt2_lb : (2.4860384 : ℝ) < Real.sqrt (Real.sqrt (120 / Real.pi)) := by
    have h0 : (2.4860384 : ℝ)^2 < 6.180387 := by norm_num
    have h1 := Real.sqrt_lt_sqrt (by norm_num) (by linarith : (2.4860384 : ℝ)^2 < Real.sqrt (120 / Real.pi))
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have h_rt2_ub : Real.sqrt (Real.sqrt (120 / Real.pi)) < 2.4860385 := by
    have h0 : (6.1803874 : ℝ) < 2.4860385^2 := by norm_num
    have h1 := Real.sqrt_lt_sqrt (by positivity) (by linarith : Real.sqrt (120 / Real.pi) < 2.4860385^2)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hw_lb1 : (55.122269653 : ℝ) * 2.4860384 < (16 * Real.pi^3 / 9) * 2.4860384 :=
    mul_lt_mul_of_pos_right h_pref_lb (by norm_num)
  have hw_lb2 : (16 * Real.pi^3 / 9) * 2.4860384 <
      (16 * Real.pi^3 / 9) * Real.sqrt (Real.sqrt (120 / Real.pi)) :=
    mul_lt_mul_of_pos_left h_rt2_lb (by linarith)
  have hw_ub1 : (16 * Real.pi^3 / 9) * Real.sqrt (Real.sqrt (120 / Real.pi)) <
      (16 * Real.pi^3 / 9) * 2.4860385 :=
    mul_lt_mul_of_pos_left h_rt2_ub (by linarith)
  have hw_ub2 : (16 * Real.pi^3 / 9) * 2.4860385 < 55.122269655 * 2.4860385 :=
    mul_lt_mul_of_pos_right h_pref_ub (by norm_num)
  have hnum_lb : (137.036079 : ℝ) < 55.122269653 * 2.4860384 := by norm_num
  have hnum_ub : (55.122269655 : ℝ) * 2.4860385 < 137.036085 := by norm_num
  dsimp [wylerInvAlpha, alpha_obs_inv_2022]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Robertson–Gilmore Scaling Critique (Section 1.3.2): Volume ratios of manifolds of
    unequal dimension (`d₁ - d₂ ≠ 0`) scale with reference radius `R`. Rescaling `R = 1 ↦ 2`
    breaks any ungrounded geometric ratio. -/
def robertsonGilmoreScaled (base_val R : ℝ) (dim_diff : ℕ) : ℝ :=
  base_val * R ^ dim_diff

theorem robertson_gilmore_scaling_failure (dim_diff : ℕ) (hd : 0 < dim_diff) :
    robertsonGilmoreScaled wylerInvAlpha 2 dim_diff ≠ wylerInvAlpha := by
  have hw := validate_wyler_inv_alpha_bounds
  have hw_pos : 0 < wylerInvAlpha := by linarith [hw.1]
  have h_pow_gt : (1 : ℝ) < (2 : ℝ) ^ dim_diff := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hd)
  dsimp [robertsonGilmoreScaled]
  intro h_eq
  nlinarith

-- ============================================================================
-- SECTION 2: FORMAL AUDITS OF CLOSED-FORM ANSÄTZE & MASTER TOPOLOGICAL EQ
-- ============================================================================

/-- Theorem (Section 2.1): Tight machine-checked audit of the legacy static Cairo heuristic
    `ZFPD_003_InvAlpha = 12π(2 + Φ) + (16/3)ε_KW`. Its true value lies in
    `(137.0261824, 137.0261827)`, leaving a `-0.0098166` (`~71.6 ppm`) deficit below CODATA 2022. -/
theorem audit_legacy_cairo_codata2022_deficit :
    (137.0261824 : ℝ) < KnoWellianSoftware.ZFPD_003_InvAlpha ∧
    KnoWellianSoftware.ZFPD_003_InvAlpha < 137.0261827 ∧
    (-0.0098168 : ℝ) < KnoWellianSoftware.ZFPD_003_InvAlpha - alpha_obs_inv_2022 ∧
    KnoWellianSoftware.ZFPD_003_InvAlpha - alpha_obs_inv_2022 < -0.0098164 := by
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  obtain ⟨⟨hpi_lb, hpi_ub⟩, _, _⟩ := pi_tight_powers
  have hphi_lb : (3.618033985 : ℝ) < 2 + KnoWellianSoftware.Φ := by
    dsimp [KnoWellianSoftware.Φ]; linarith
  have hphi_ub : 2 + KnoWellianSoftware.Φ < 3.618033990 := by
    dsimp [KnoWellianSoftware.Φ]; linarith
  have heps : KnoWellianSoftware.ε_KW = (Real.sqrt 5 - 2) / 2 :=
    KnoWellianSoftware.validate_friction_identity
  have heps_lb : (0.118033985 : ℝ) < KnoWellianSoftware.ε_KW := by rw [heps]; linarith
  have heps_ub : KnoWellianSoftware.ε_KW < 0.118033990 := by rw [heps]; linarith
  have hp1_lb : 12 * (3.14159265358979323846 : ℝ) * 3.618033985 <
      12 * Real.pi * 3.618033985 :=
    mul_lt_mul_of_pos_right (by linarith) (by norm_num)
  have hp2_lb : 12 * Real.pi * 3.618033985 <
      12 * Real.pi * (2 + KnoWellianSoftware.Φ) :=
    mul_lt_mul_of_pos_left hphi_lb (by linarith)
  have hp1_ub : 12 * Real.pi * (2 + KnoWellianSoftware.Φ) <
      12 * Real.pi * 3.618033990 :=
    mul_lt_mul_of_pos_left hphi_ub (by linarith)
  have hp2_ub : 12 * Real.pi * 3.618033990 <
      12 * (3.14159265358979323847 : ℝ) * 3.618033990 :=
    mul_lt_mul_of_pos_right (by linarith) (by norm_num)
  have hnum_lb : (136.39666785 : ℝ) < 12 * (3.14159265358979323846 : ℝ) * 3.618033985 := by
    norm_num
  have hnum_ub : 12 * (3.14159265358979323847 : ℝ) * 3.618033990 < 136.39666805 := by
    norm_num
  have h_t1_lb : (136.39666785 : ℝ) < 12 * Real.pi * (2 + KnoWellianSoftware.Φ) :=
    lt_trans hnum_lb (lt_trans hp1_lb hp2_lb)
  have h_t1_ub : 12 * Real.pi * (2 + KnoWellianSoftware.Φ) < 136.39666805 :=
    lt_trans hp1_ub (lt_trans hp2_ub hnum_ub)
  dsimp [KnoWellianSoftware.ZFPD_003_InvAlpha, alpha_obs_inv_2022]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Eccentricity-modulated baseline polynomial `S_ε = 4π³ + π²√(1 - 4ε²) + π` (Section 2.2). -/
def baseModulatedPoly (eps : ℝ) : ℝ :=
  4 * Real.pi^3 + Real.pi^2 * Real.sqrt (1 - 4 * eps^2) + Real.pi

/-- Theorem (Section 2.3.1): When evaluated with the parent paper's canonical Master Friction
    Seed `ε_KW = Φ - 3/2`, `S_ε` evaluates inside `(136.757349, 136.757360)`, lying `> 0.2786`
    below CODATA 2022 and refuting the claim that `S_ε ≈ 137.035`. -/
theorem audit_base_modulated_poly_canonical_eps :
    (136.757349 : ℝ) < baseModulatedPoly KnoWellianSoftware.ε_KW ∧
    baseModulatedPoly KnoWellianSoftware.ε_KW < 136.757360 ∧
    baseModulatedPoly KnoWellianSoftware.ε_KW - alpha_obs_inv_2022 < -0.2786 := by
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  obtain ⟨⟨hpi_lb, hpi_ub⟩, ⟨hpi2_lb, hpi2_ub⟩, ⟨hpi3_lb, hpi3_ub⟩⟩ := pi_tight_powers
  have heps : KnoWellianSoftware.ε_KW = (Real.sqrt 5 - 2) / 2 :=
    KnoWellianSoftware.validate_friction_identity
  have heps_lb : (0.118033985 : ℝ) < KnoWellianSoftware.ε_KW := by rw [heps]; linarith
  have heps_ub : KnoWellianSoftware.ε_KW < 0.118033990 := by rw [heps]; linarith
  have heps2_lb : (0.013932021 : ℝ) < KnoWellianSoftware.ε_KW^2 := by nlinarith
  have heps2_ub : KnoWellianSoftware.ε_KW^2 < 0.013932023 := by nlinarith
  have h_rad_lb : (0.971736 : ℝ) < Real.sqrt (1 - 4 * KnoWellianSoftware.ε_KW^2) := by
    have h0 : (0.971736 : ℝ)^2 < 1 - 4 * KnoWellianSoftware.ε_KW^2 := by nlinarith
    have h1 := Real.sqrt_lt_sqrt (by norm_num) h0
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have h_rad_ub : Real.sqrt (1 - 4 * KnoWellianSoftware.ε_KW^2) < 0.971737 := by
    have h0 : 1 - 4 * KnoWellianSoftware.ε_KW^2 < (0.971737 : ℝ)^2 := by nlinarith
    have h1 := Real.sqrt_lt_sqrt (by linarith) h0
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hm_lb1 : (9.869604401089358618 : ℝ) * 0.971736 < Real.pi^2 * 0.971736 :=
    mul_lt_mul_of_pos_right hpi2_lb (by norm_num)
  have hm_lb2 : Real.pi^2 * 0.971736 <
      Real.pi^2 * Real.sqrt (1 - 4 * KnoWellianSoftware.ε_KW^2) :=
    mul_lt_mul_of_pos_left h_rad_lb (by linarith)
  have hm_ub1 : Real.pi^2 * Real.sqrt (1 - 4 * KnoWellianSoftware.ε_KW^2) <
      Real.pi^2 * 0.971737 :=
    mul_lt_mul_of_pos_left h_rad_ub (by linarith)
  have hm_ub2 : Real.pi^2 * 0.971737 < (9.86960440108935862 : ℝ) * 0.971737 :=
    mul_lt_mul_of_pos_right hpi2_ub (by norm_num)
  have hnum_m_lb : (9.59064990 : ℝ) < (9.869604401089358618 : ℝ) * 0.971736 := by norm_num
  have hnum_m_ub : (9.86960440108935862 : ℝ) * 0.971737 < 9.59065980 := by norm_num
  have hm_lb : (9.59064990 : ℝ) < Real.pi^2 * Real.sqrt (1 - 4 * KnoWellianSoftware.ε_KW^2) :=
    lt_trans hnum_m_lb (lt_trans hm_lb1 hm_lb2)
  have hm_ub : Real.pi^2 * Real.sqrt (1 - 4 * KnoWellianSoftware.ε_KW^2) < 9.59065980 :=
    lt_trans hm_ub1 (lt_trans hm_ub2 hnum_m_ub)
  dsimp [baseModulatedPoly, alpha_obs_inv_2022]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Full 7-Term Master Topological Equation (Section 2.2) parameterized explicitly by
    `(ε, Φ, λ_ε, α_0)`. -/
def masterTopologicalEq (eps phi_val lam_eps alpha0 : ℝ) : ℝ :=
  baseModulatedPoly eps
  - (1 / (4 * Real.pi * lam_eps)) * ((phi_val - 3 / 2) / (3 / 2))
  - (phi_val - 3 / 2) / lam_eps^2
  - Real.log phi_val / lam_eps^3
  + alpha0^2 / (2 * Real.pi)

/-- Theorem (Section 2.3.1): With canonical `ε_KW`, `Φ`, any positive `λ_ε > 0`, and any
    `|α_0| ≤ 1/137`, the 7-Term Master Topological Equation sits strictly below `136.76`
    (leaving `> 0.27` unexplained deficit vs. CODATA 2022 unless constants are silently redefined). -/
theorem audit_master_topological_eq_canonical_deficit (lam_eps alpha0 : ℝ)
    (h_lam : 0 < lam_eps) (h_a0 : |alpha0| ≤ 1 / 137) :
    masterTopologicalEq KnoWellianSoftware.ε_KW KnoWellianSoftware.Φ lam_eps alpha0 < 136.76 ∧
    alpha_obs_inv_2022 - masterTopologicalEq KnoWellianSoftware.ε_KW KnoWellianSoftware.Φ lam_eps alpha0 > 0.275 := by
  have h_base := audit_base_modulated_poly_canonical_eps
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  have hphi_gt_32 : (3 / 2 : ℝ) < KnoWellianSoftware.Φ := by
    dsimp [KnoWellianSoftware.Φ]; linarith
  have hphi_gt_1 : (1 : ℝ) < KnoWellianSoftware.Φ := by linarith
  have h_log_pos : 0 < Real.log KnoWellianSoftware.Φ := Real.log_pos hphi_gt_1
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_pi_lb : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have h_t4_pos : 0 < (1 / (4 * Real.pi * lam_eps)) * ((KnoWellianSoftware.Φ - 3 / 2) / (3 / 2)) := by
    positivity
  have h_t5_pos : 0 < (KnoWellianSoftware.Φ - 3 / 2) / lam_eps^2 := by positivity
  have h_t6_pos : 0 < Real.log KnoWellianSoftware.Φ / lam_eps^3 := by positivity
  have h_a0_sq : alpha0^2 ≤ (1 / 137 : ℝ)^2 := by
    rw [← sq_abs alpha0]
    nlinarith [abs_nonneg alpha0]
  have h_t7_ub : alpha0^2 / (2 * Real.pi) < 1.0e-5 := by
    rw [div_lt_iff₀ (by positivity)]
    have h2 : (1 / 137 : ℝ)^2 < 1.0e-5 * (2 * 3.14) := by norm_num
    nlinarith
  dsimp [masterTopologicalEq, alpha_obs_inv_2022] at *
  constructor <;> linarith

/-- Radius-scaled geometric polynomial `4π³R³ + π²R² + πR` exposing the Wyler normalization
    arbitrariness (Section 2.3.2). -/
def radialScalingPoly (R : ℝ) : ℝ :=
  4 * Real.pi^3 * R^3 + Real.pi^2 * R^2 + Real.pi * R

/-- Theorem (Section 2.3.2): Setting `R = 1` vs. unit diameter `R = 1/2` collapses
    `4π³R³ + π²R² + πR` from `~137.036` down to `(19.541, 19.542)`. -/
theorem radial_scaling_unit_radius_vs_diameter :
    (137.0363 : ℝ) < radialScalingPoly 1 ∧ radialScalingPoly 1 < 137.0364 ∧
    (19.541 : ℝ) < radialScalingPoly (1 / 2) ∧ radialScalingPoly (1 / 2) < 19.542 := by
  obtain ⟨⟨hpi_lb, hpi_ub⟩, ⟨hpi2_lb, hpi2_ub⟩, ⟨hpi3_lb, hpi3_ub⟩⟩ := pi_tight_powers
  dsimp [radialScalingPoly]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Theorem (Section 2.3.4): Under on-shell QED renormalization (`Π(0) = 0`), vacuum
    polarization vanishes identically at zero momentum transfer `q² = 0`, so `α(0) = α_KUT`. -/
def onShellQEDCoupling (alpha0 pi_q2 : ℝ) : ℝ := alpha0 / (1 - pi_q2)

theorem qed_zero_momentum_vanishing_screening (alpha0 : ℝ) :
    onShellQEDCoupling alpha0 0 = alpha0 := by
  dsimp [onShellQEDCoupling]
  norm_num

-- ============================================================================
-- SECTION 3: EVEN SUBALGEBRA, SPIN TRIVECTORS & HOBART–DERRICK EVASION
-- ============================================================================

/-- Predicate isolating the 8-dimensional even subalgebra `Cℓ⁺(1,3) ≃ ℂ⁴` inside
    `Clifford16` (`P α_P ⊕ F_6 ⊕ Q α_0123`, Section 3.2.4). -/
def IsEvenClifford16 (x : Clifford16) : Prop :=
  x.a0 = 0 ∧ x.a1 = 0 ∧ x.a2 = 0 ∧ x.a3 = 0 ∧
  x.t0 = 0 ∧ x.t1 = 0 ∧ x.t2 = 0 ∧ x.t3 = 0

/-- Theorem (Section 3.2.4): The 8-component Dirac bispinor subspace `Cℓ⁺(1,3)` is
    algebraically closed under `Clifford16` multiplication. -/
theorem even_subalgebra_mul_closed (x y : Clifford16)
    (hx : IsEvenClifford16 x) (hy : IsEvenClifford16 y) :
    IsEvenClifford16 (x * y) := by
  rcases hx with ⟨hxa0, hxa1, hxa2, hxa3, hxt0, hxt1, hxt2, hxt3⟩
  rcases hy with ⟨hya0, hya1, hya2, hya3, hyt0, hyt1, hyt2, hyt3⟩
  change IsEvenClifford16 (cliffMul x y)
  dsimp only [IsEvenClifford16, cliffMul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hxa0, hxa1, hxa2, hxa3, hxt0, hxt1, hxt2, hxt3,
         hya0, hya1, hya2, hya3, hyt0, hyt1, hyt2, hyt3]; ring)

/-- Directed spatial spin tri-vector generator `n₁ α_023 + n₂ α_031 + n₃ α_012` (Section 3.1.3). -/
def spinTrivector (n1 n2 n3 : ℝ) : Clifford16 :=
  n1 • alpha_023 + n2 • alpha_031 + n3 • alpha_012

/-- Theorem (Section 3.1.3): Every unit spatial spin tri-vector (`n₁² + n₂² + n₃² = 1`)
    squares identically to `-α_P`, providing a physical real replacement for `i = √(-1)`. -/
theorem unit_spin_trivector_squares_neg_one (n1 n2 n3 : ℝ)
    (h_unit : n1^2 + n2^2 + n3^2 = 1) :
    spinTrivector n1 n2 n3 * spinTrivector n1 n2 n3 = -alpha_P := by
  dsimp only [spinTrivector]
  change cliffMul
      (cliffAdd (cliffAdd (cliffSmul n1 alpha_023) (cliffSmul n2 alpha_031)) (cliffSmul n3 alpha_012))
      (cliffAdd (cliffAdd (cliffSmul n1 alpha_023) (cliffSmul n2 alpha_031)) (cliffSmul n3 alpha_012)) =
    cliffNeg alpha_P
  dsimp only [cliffMul, cliffAdd, cliffSmul, cliffNeg, mkG16, alpha_023, alpha_031, alpha_012, alpha_P]
  ext <;> simp only [] <;> first | ring1 | linear_combination -h_unit

/-- Real spatial spin rotor `exp(n·α_0ij θ) = cos(θ) α_P + sin(θ) (n₁ α_023 + n₂ α_031 + n₃ α_012)`. -/
def expSpinTrivector (n1 n2 n3 theta : ℝ) : Clifford16 :=
  (Real.cos theta) • alpha_P + (Real.sin theta) • spinTrivector n1 n2 n3

/-- Theorem (Section 3.1.3): Real spin-trivector exponentials satisfy exact angle addition. -/
theorem expSpinTrivector_add (n1 n2 n3 th1 th2 : ℝ) (h_unit : n1^2 + n2^2 + n3^2 = 1) :
    expSpinTrivector n1 n2 n3 th1 * expSpinTrivector n1 n2 n3 th2 =
      expSpinTrivector n1 n2 n3 (th1 + th2) := by
  dsimp only [expSpinTrivector, spinTrivector]
  change cliffMul
      (cliffAdd (cliffSmul (Real.cos th1) alpha_P)
        (cliffSmul (Real.sin th1) (cliffAdd (cliffAdd (cliffSmul n1 alpha_023) (cliffSmul n2 alpha_031)) (cliffSmul n3 alpha_012))))
      (cliffAdd (cliffSmul (Real.cos th2) alpha_P)
        (cliffSmul (Real.sin th2) (cliffAdd (cliffAdd (cliffSmul n1 alpha_023) (cliffSmul n2 alpha_031)) (cliffSmul n3 alpha_012)))) =
      cliffAdd (cliffSmul (Real.cos (th1 + th2)) alpha_P)
        (cliffSmul (Real.sin (th1 + th2)) (cliffAdd (cliffAdd (cliffSmul n1 alpha_023) (cliffSmul n2 alpha_031)) (cliffSmul n3 alpha_012)))
  rw [Real.cos_add, Real.sin_add]
  dsimp only [cliffMul, cliffAdd, cliffSmul, mkG16, alpha_P, alpha_023, alpha_031, alpha_012]
  ext <;> simp only [] <;> first | ring1 | linear_combination -(Real.sin th1 * Real.sin th2) * h_unit
/-- Real composite `i`-Turn operator `T_i^real = exp(α_0123 · π/2) * exp(n·α_0ij · π/2)`. -/
def realCompositeITurn (n1 n2 n3 : ℝ) : Clifford16 :=
  expAlpha0123 (Real.pi / 2) * expSpinTrivector n1 n2 n3 (Real.pi / 2)

/-- Theorem (Section 3.1.3): `T_i^real` maps `(n₁ α_023 + n₂ α_031 + n₃ α_012)` directly
    into the real spatial vector `n₁ α_1 + n₂ α_2 + n₃ α_3` without abstract complex scalars. -/
theorem real_composite_iTurn_eval (n1 n2 n3 : ℝ) :
    realCompositeITurn n1 n2 n3 = n1 • alpha_1 + n2 • alpha_2 + n3 • alpha_3 := by
  dsimp only [realCompositeITurn]
  rw [real_iTurn_quarter]
  dsimp only [expSpinTrivector, spinTrivector]
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  change cliffMul alpha_0123
      (cliffAdd (cliffSmul 0 alpha_P)
        (cliffSmul 1 (cliffAdd (cliffAdd (cliffSmul n1 alpha_023) (cliffSmul n2 alpha_031)) (cliffSmul n3 alpha_012)))) =
    cliffAdd (cliffAdd (cliffSmul n1 alpha_1) (cliffSmul n2 alpha_2)) (cliffSmul n3 alpha_3)
  dsimp only [cliffMul, cliffAdd, cliffSmul, mkG16, alpha_0123, alpha_P,
    alpha_023, alpha_031, alpha_012, alpha_1, alpha_2, alpha_3]
  ext <;> ring

/-- `+P E` turning curvature `κ_curv = |P E| / |E × B|` (Section 3.2.2). -/
def pVotTurningCurvature (P E_norm ExB_norm : ℝ) : ℝ :=
  (|P| * E_norm) / ExB_norm

/-- Theorem (Section 3.2.2): Under local photon equipartition (`|E × B| = |E|² > 0`),
    the turning curvature simplifies to `κ_curv = |P| / |E|`. -/
theorem equipartition_turning_curvature (P E_norm : ℝ) (hE : E_norm ≠ 0) :
    pVotTurningCurvature P E_norm (E_norm^2) = |P| / E_norm := by
  dsimp [pVotTurningCurvature]
  field_simp

/-- 3D spatial rescaling energy for a standard scalar field (`E_2` gradient, `E_0` potential):
    `E_scalar(λ) = λ⁻¹ E_2 + λ⁻³ E_0` (Section 3.2.3). -/
def scalarRescaledEnergy (E2 E0 lam : ℝ) : ℝ :=
  E2 / lam + E0 / lam^3

/-- First radial derivative `dE_scalar / dλ` at `λ = 1`. -/
def scalarDerrickSlopeAtOne (E2 E0 : ℝ) : ℝ :=
  -(E2 + 3 * E0)

/-- Theorem (Section 3.2.3 — Hobart–Derrick No-Go Theorem in 3+1D):
    Any non-trivial 3D scalar field (`E_2 > 0`, `E_0 ≥ 0`) has strictly negative scaling
    slope at `λ = 1`, forbidding static finite-energy scalar solitons. -/
theorem hobart_derrick_no_go_3D (E2 E0 : ℝ) (hE2 : 0 < E2) (hE0 : 0 ≤ E0) :
    scalarDerrickSlopeAtOne E2 E0 < 0 := by
  dsimp [scalarDerrickSlopeAtOne]
  linarith

/-- Multivector soliton rescaled energy incorporating higher-grade Poincaré / Skyrme
    stress energy (`E_stress` scaling linearly in `λ`):
    `E_MV(λ) = λ⁻¹ E_2 + λ E_stress + λ⁻³ E_0` (Sections 3.2.3 & 7.3.2). -/
def multivectorRescaledEnergy (E2 E_stress E0 lam : ℝ) : ℝ :=
  E2 / lam + lam * E_stress + E0 / lam^3

/-- First and second scaling derivatives of `E_MV(λ)` at equilibrium `λ = 1`. -/
def mvDerrickFirstDeriv (E2 E_stress E0 : ℝ) : ℝ :=
  -E2 + E_stress - 3 * E0

def mvDerrickSecondDeriv (E2 E0 : ℝ) : ℝ :=
  2 * E2 + 12 * E0

/-- Theorem (Sections 3.2.3 & 7.3.2 — Derrick Evasion & Virial Stability):
    When Poincaré multivector stress balances gradient and potential pressure
    (`E_stress = E_2 + 3 E_0`), `dE/dλ|_{λ=1} = 0` and `d²E/dλ²|_{λ=1} = 2E_2 + 12E_0 > 0`. -/
theorem derrick_evasion_virial_equilibrium (E2 E_stress E0 : ℝ)
    (hE2 : 0 < E2) (hE0 : 0 ≤ E0) (h_bal : E_stress = E2 + 3 * E0) :
    mvDerrickFirstDeriv E2 E_stress E0 = 0 ∧ 0 < mvDerrickSecondDeriv E2 E0 := by
  dsimp [mvDerrickFirstDeriv, mvDerrickSecondDeriv]
  rw [h_bal]
  constructor <;> linarith

/-- Torus curve minimal crossing number `c(p,q) = min(p(q-1), q(p-1))` and Gauss linking `p*q`
    (Section 3.3.1). -/
def torusCrossingNumber (p q : ℕ) : ℕ :=
  min (p * (q - 1)) (q * (p - 1))

theorem lepton_12_is_unknot_vs_hadron_32 :
    torusCrossingNumber 1 2 = 0 ∧ (1 : ℕ) * 2 = 2 ∧
    torusCrossingNumber 3 2 = 3 ∧ (3 : ℕ) * 2 = 6 := by
  decide

-- ============================================================================
-- SECTION 4: CIRCULAR PHOTON `F_L`, HORIZON ANOMALY & WILLIAMSON CHARGE BOUND
-- ============================================================================

/-- Left-circularly polarized plane-wave photon propagating along `+z` (`θ = k(z - t)`)
    in `Clifford16`: `F_L^+ = F_1 [(α_10 - α_31) cos θ - (α_20 + α_23) sin θ]` (Section 4.1.1). -/
def circularPhotonPlusZ (F1 theta : ℝ) : Clifford16 :=
  mkG16 0 0 0 0 0
    (F1 * Real.cos theta) (-F1 * Real.sin theta) 0
    (F1 * Real.sin theta) (F1 * Real.cos theta) 0
    0 0 0 0 0

/-- Left-circularly polarized plane-wave photon propagating along `-z` (`θ = k(z + t)`):
    `F_L^- = F_1 [(α_10 + α_31) cos θ + (α_23 - α_20) sin θ]`. -/
def circularPhotonMinusZ (F1 theta : ℝ) : Clifford16 :=
  mkG16 0 0 0 0 0
    (F1 * Real.cos theta) (-F1 * Real.sin theta) 0
    (-F1 * Real.sin theta) (-F1 * Real.cos theta) 0
    0 0 0 0 0

/-- Theorem (Section 4.1.1): Both `F_L^+` and `F_L^-` have identically vanishing rest-mass
    (`P = Q = 0`), null electromagnetic invariants (`E² = B² = F_1²`, `E·B = 0`), and
    pure light-speed energy-momentum density `½ F_L F_L† = F_1² (α_P ± α_30)`. -/
theorem circular_photon_null_energy_momentum (F1 theta : ℝ) :
    let Fp := circularPhotonPlusZ F1 theta
    let Fm := circularPhotonMinusZ F1 theta
    (Fp.p = 0 ∧ Fp.q = 0) ∧
    (1 / 2 : ℝ) • (Fp * dag Fp) = (F1^2) • (alpha_P + alpha_30) ∧
    (1 / 2 : ℝ) • (Fm * dag Fm) = (F1^2) • (alpha_P - alpha_30) := by
  dsimp only [circularPhotonPlusZ, circularPhotonMinusZ]
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · change cliffSmul (1 / 2) (cliffMul (mkG16 0 0 0 0 0 (F1 * Real.cos theta) (-F1 * Real.sin theta) 0 (F1 * Real.sin theta) (F1 * Real.cos theta) 0 0 0 0 0 0)
        (dag (mkG16 0 0 0 0 0 (F1 * Real.cos theta) (-F1 * Real.sin theta) 0 (F1 * Real.sin theta) (F1 * Real.cos theta) 0 0 0 0 0 0))) =
      cliffSmul (F1^2) (cliffAdd alpha_P alpha_30)
    dsimp only [cliffSmul, cliffMul, cliffAdd, dag, mkG16, alpha_P, alpha_30]
    have h_trig := Real.cos_sq_add_sin_sq theta
    ext <;> simp only [] <;> first | ring1 | linear_combination (F1^2) * h_trig
  · change cliffSmul (1 / 2) (cliffMul (mkG16 0 0 0 0 0 (F1 * Real.cos theta) (-F1 * Real.sin theta) 0 (-F1 * Real.sin theta) (-F1 * Real.cos theta) 0 0 0 0 0 0)
        (dag (mkG16 0 0 0 0 0 (F1 * Real.cos theta) (-F1 * Real.sin theta) 0 (-F1 * Real.sin theta) (-F1 * Real.cos theta) 0 0 0 0 0 0))) =
      cliffSmul (F1^2) (cliffSub alpha_P alpha_30)
    dsimp only [cliffSmul, cliffMul, cliffSub, dag, mkG16, alpha_P, alpha_30]
    have h_trig := Real.cos_sq_add_sin_sq theta
    ext <;> simp only [] <;> first | ring1 | linear_combination (F1^2) * h_trig | linear_combination -(F1^2) * h_trig

/-- Theorem (Section 4.1.1): The circularly polarized photon `F_L^+` with dispersion `ω = k`
    and phase `θ = k(z - t)` satisfies the exact free-space Clifford-Maxwell equation `D_4 F_L = 0`. -/
theorem circular_photon_solves_D4_plusZ (F1 k theta : ℝ) :
    let d0 := mkG16 0 0 0 0 0 (k * F1 * Real.sin theta) (k * F1 * Real.cos theta) 0
                    (-k * F1 * Real.cos theta) (k * F1 * Real.sin theta) 0 0 0 0 0 0
    let d1 := cliffZero
    let d2 := cliffZero
    let d3 := mkG16 0 0 0 0 0 (-k * F1 * Real.sin theta) (-k * F1 * Real.cos theta) 0
                    (k * F1 * Real.cos theta) (-k * F1 * Real.sin theta) 0 0 0 0 0 0
    applyD4 d0 d1 d2 d3 = 0 := by
  dsimp only [applyD4]
  change cliffSub (cliffSub (cliffSub (cliffMul alpha_0 _) (cliffMul alpha_1 cliffZero))
      (cliffMul alpha_2 cliffZero)) (cliffMul alpha_3 _) = cliffZero
  dsimp only [cliffSub, cliffMul, cliffZero, mkG16, alpha_0, alpha_1, alpha_2, alpha_3]
  ext <;> ring

/-- Theorem (Section 4.1.1): The counter-propagating circular photon `F_L^-` (`θ = k(z + t)`)
    also satisfies `D_4 F_L^- = 0`. -/
theorem circular_photon_solves_D4_minusZ (F1 k theta : ℝ) :
    let d0 := mkG16 0 0 0 0 0 (-k * F1 * Real.sin theta) (-k * F1 * Real.cos theta) 0
                    (-k * F1 * Real.cos theta) (k * F1 * Real.sin theta) 0 0 0 0 0 0
    let d1 := cliffZero
    let d2 := cliffZero
    let d3 := mkG16 0 0 0 0 0 (-k * F1 * Real.sin theta) (-k * F1 * Real.cos theta) 0
                    (-k * F1 * Real.cos theta) (k * F1 * Real.sin theta) 0 0 0 0 0 0
    applyD4 d0 d1 d2 d3 = 0 := by
  dsimp only [applyD4]
  change cliffSub (cliffSub (cliffSub (cliffMul alpha_0 _) (cliffMul alpha_1 cliffZero))
      (cliffMul alpha_2 cliffZero)) (cliffMul alpha_3 _) = cliffZero
  dsimp only [cliffSub, cliffMul, cliffZero, mkG16, alpha_0, alpha_1, alpha_2, alpha_3]
  ext <;> ring

/-- Theorem (Section 4.2.3): First-order horizon boundary-matching anomalous magnetic
    moment `a_e ≈ α_KUT / (2π)` lies in `(0.00116140, 0.00116142)`. -/
theorem schwinger_anomaly_kut_bounds :
    (0.00116140 : ℝ) < (1 / KnoWellianExistence.alpha_inv_KUT) / (2 * Real.pi) ∧
    (1 / KnoWellianExistence.alpha_inv_KUT) / (2 * Real.pi) < 0.00116142 := by
  obtain ⟨⟨h_pi_lb, h_pi_ub⟩, _, _⟩ := pi_tight_powers
  have ha := KnoWellianExistence.validate_alpha_inv_KUT_bounds
    (by linarith : (3.1415926535 : ℝ) < Real.pi)
    (by linarith : Real.pi < 3.1415926536)
  have h1 : 2 * (3.14159265358979323846 : ℝ) * 137.03599928 <
      2 * Real.pi * 137.03599928 :=
    mul_lt_mul_of_pos_right (by linarith) (by norm_num)
  have h2 : 2 * Real.pi * 137.03599928 <
      2 * Real.pi * KnoWellianExistence.alpha_inv_KUT :=
    mul_lt_mul_of_pos_left ha.1 (by linarith)
  have h3 : 2 * Real.pi * KnoWellianExistence.alpha_inv_KUT <
      2 * Real.pi * 137.03599935 :=
    mul_lt_mul_of_pos_left ha.2.1 (by linarith)
  have h4 : 2 * Real.pi * 137.03599935 <
      2 * (3.14159265358979323847 : ℝ) * 137.03599935 :=
    mul_lt_mul_of_pos_right (by linarith) (by norm_num)
  have hn1 : (861.022577 : ℝ) < 2 * (3.14159265358979323846 : ℝ) * 137.03599928 := by norm_num
  have hn2 : 2 * (3.14159265358979323847 : ℝ) * 137.03599935 < 861.022578 := by norm_num
  have hden_lb : (861.022577 : ℝ) < 2 * Real.pi * KnoWellianExistence.alpha_inv_KUT :=
    lt_trans hn1 (lt_trans h1 h2)
  have hden_ub : 2 * Real.pi * KnoWellianExistence.alpha_inv_KUT < 861.022578 :=
    lt_trans h3 (lt_trans h4 hn2)
  have hden_pos : 0 < 2 * Real.pi * KnoWellianExistence.alpha_inv_KUT := by linarith
  have h_eq : (1 / KnoWellianExistence.alpha_inv_KUT) / (2 * Real.pi) =
      1 / (2 * Real.pi * KnoWellianExistence.alpha_inv_KUT) := by ring
  rw [h_eq]
  constructor
  · rw [lt_div_iff₀ hden_pos]; linarith
  · rw [div_lt_iff₀ hden_pos]; linarith

/-- Uniform-sphere electrostatic energy density `u_E = (η_E * (2πℏc/λ_C)) / ((4/3)π R_box³)`
    (Section 4.3.1). -/
def uniformSphereElectricEnergyDensity (hbar c lambda_C R_box eta_E : ℝ) : ℝ :=
  (eta_E * (2 * Real.pi * hbar * c / lambda_C)) / ((4 / 3 : ℝ) * Real.pi * R_box^3)

/-- Squared radial electric field `E² = 2 u_E / ε₀`. -/
def uniformSphereElectricFieldSq (hbar c eps0 lambda_C R_box eta_E : ℝ) : ℝ :=
  (2 * uniformSphereElectricEnergyDensity hbar c lambda_C R_box eta_E) / eps0

/-- Squared effective Gauss charge `q_eff² = (4π ε₀ r_eff²)² E²`. -/
def uniformSphereChargeSq (hbar c eps0 lambda_C R_box r_eff eta_E : ℝ) : ℝ :=
  (4 * Real.pi * eps0 * r_eff^2)^2 * uniformSphereElectricFieldSq hbar c eps0 lambda_C R_box eta_E

/-- Theorem (Section 4.3.1): Evaluating the uniform-sphere trial ansatz at `η_E = 1/2`,
    `R_box = λ_C / 2`, and `r_eff = λ_C / (4π)` cancels `λ_C` identically and gives
    Williamson's exact analytical charge bound `q_min² = (3 / (4π²)) ε₀ ℏ c`. -/
theorem williamson_uniform_sphere_charge_sq (hbar c eps0 lambda_C : ℝ)
    (heps : eps0 ≠ 0) (hl : lambda_C ≠ 0) :
    uniformSphereChargeSq hbar c eps0 lambda_C (lambda_C / 2) (lambda_C / (4 * Real.pi)) (1 / 2) =
      (3 / (4 * Real.pi^2)) * eps0 * hbar * c := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp [uniformSphereChargeSq, uniformSphereElectricFieldSq, uniformSphereElectricEnergyDensity]
  field_simp
  ring

/-- Williamson's analytical upper bound on the inverse fine-structure constant:
    `α_min⁻¹ = 16π³ / 3` (Section 1.4.2 & 4.3.1). -/
def williamsonAlphaMinInv : ℝ := 16 * Real.pi^3 / 3

/-- Theorem (Section 4.3.1): Converting `q_min²` into `α_min⁻¹ = 4π ε₀ ℏ c / q_min²` yields
    exact `16π³ / 3` independent of `ε₀, ℏ, c, λ_C`. -/
theorem williamson_alpha_min_inv_exact (hbar c eps0 lambda_C : ℝ)
    (hhbar : hbar ≠ 0) (hc : c ≠ 0) (heps : eps0 ≠ 0) (hl : lambda_C ≠ 0) :
    (4 * Real.pi * eps0 * hbar * c) /
      uniformSphereChargeSq hbar c eps0 lambda_C (lambda_C / 2) (lambda_C / (4 * Real.pi)) (1 / 2) =
      williamsonAlphaMinInv := by
  rw [williamson_uniform_sphere_charge_sq hbar c eps0 lambda_C heps hl]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp [williamsonAlphaMinInv]
  field_simp
  norm_num

/-- Theorem (Sections 1.4.2, 4.3.1 & 7.3.1): `165.3668 < α_min⁻¹ < 165.3669`, sitting
    `+28.3308` above CODATA 2022 before radial profile concentration. -/
theorem validate_alpha_min_inv_bounds :
    (165.3668 : ℝ) < williamsonAlphaMinInv ∧
    williamsonAlphaMinInv < 165.3669 ∧
    williamsonAlphaMinInv - alpha_obs_inv_2022 > 28.3308 := by
  obtain ⟨_, _, ⟨hpi3_lb, hpi3_ub⟩⟩ := pi_tight_powers
  dsimp [williamsonAlphaMinInv, alpha_obs_inv_2022]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Theorem (Section 4.3.2): Concentrating field energy inward (`R_core < R_box`) strictly
    increases `q_eff²`, lowers `α⁻¹`, and diverges (`q_eff² > M`) as `R_core → 0` without a UV floor. -/
theorem profile_concentration_lowers_alpha_inv (hbar c eps0 lambda_C R1 R2 r_eff eta_E : ℝ)
    (hh : 0 < hbar) (hc : 0 < c) (heps : 0 < eps0) (hl : 0 < lambda_C)
    (hr : 0 < r_eff) (heta : 0 < eta_E) (hR1 : 0 < R1) (hR12 : R1 < R2) :
    uniformSphereChargeSq hbar c eps0 lambda_C R2 r_eff eta_E <
      uniformSphereChargeSq hbar c eps0 lambda_C R1 r_eff eta_E := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR2 : 0 < R2 := by linarith
  have h_pow : R1^3 < R2^3 := pow_lt_pow_left₀ hR12 (le_of_lt hR1) (by decide)
  have h_eq : ∀ R : ℝ, R ≠ 0 →
      uniformSphereChargeSq hbar c eps0 lambda_C R r_eff eta_E =
      (48 * Real.pi^2 * eps0 * eta_E * hbar * c * r_eff^4) / (lambda_C * R^3) := by
    intro R hR
    dsimp [uniformSphereChargeSq, uniformSphereElectricFieldSq, uniformSphereElectricEnergyDensity]
    field_simp
    ring
  rw [h_eq R2 (ne_of_gt hR2), h_eq R1 (ne_of_gt hR1)]
  have h_num_pos : 0 < 48 * Real.pi^2 * eps0 * eta_E * hbar * c * r_eff^4 := by positivity
  exact div_lt_div_of_pos_left h_num_pos (by positivity) (mul_lt_mul_of_pos_left h_pow hl)

theorem continuum_core_collapse_divergence (hbar c eps0 lambda_C r_eff eta_E M : ℝ)
    (hh : 0 < hbar) (hc : 0 < c) (heps : 0 < eps0) (hl : 0 < lambda_C)
    (hr : 0 < r_eff) (heta : 0 < eta_E) (hM : 0 < M) :
    ∃ R_core : ℝ, 0 < R_core ∧
      M < uniformSphereChargeSq hbar c eps0 lambda_C R_core r_eff eta_E := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  set K := (48 * Real.pi^2 * eps0 * eta_E * hbar * c * r_eff^4) / lambda_C
  have hK_pos : 0 < K := by positivity
  set R_core := min (1 / 2) (Real.sqrt (K / (M + 1)) / 2)
  have hR_pos : 0 < R_core := by
    apply lt_min (by norm_num)
    exact div_pos (Real.sqrt_pos.mpr (div_pos hK_pos (by linarith))) (by norm_num)
  refine ⟨R_core, hR_pos, ?_⟩
  have hR_le_half : R_core ≤ 1 / 2 := min_le_left _ _
  have hR_le_rt : R_core ≤ Real.sqrt (K / (M + 1)) / 2 := min_le_right _ _
  have hR3_le_R2 : R_core^3 < R_core^2 := by
    have h1 : R_core < 1 := by linarith
    nlinarith [sq_pos_of_pos hR_pos]
  have hR2_le : R_core^2 ≤ (K / (M + 1)) / 4 := by
    have h1 : 0 ≤ R_core := le_of_lt hR_pos
    have h2 : R_core^2 ≤ (Real.sqrt (K / (M + 1)) / 2)^2 := pow_le_pow_left₀ h1 hR_le_rt 2
    have h3 : (Real.sqrt (K / (M + 1)) / 2)^2 = (K / (M + 1)) / 4 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt (div_pos hK_pos (by linarith)))]
      norm_num
    linarith
  have hR3_lt : R_core^3 < K / (M + 1) := by
    have h1 : (K / (M + 1)) / 4 < K / (M + 1) := by linarith [div_pos hK_pos (by linarith : 0 < M + 1)]
    linarith
  have h_eq : uniformSphereChargeSq hbar c eps0 lambda_C R_core r_eff eta_E = K / R_core^3 := by
    dsimp [K, uniformSphereChargeSq, uniformSphereElectricFieldSq, uniformSphereElectricEnergyDensity]
    field_simp
    ring
  rw [h_eq, lt_div_iff₀ (pow_pos hR_pos 3)]
  have h_mul : M * R_core^3 < (M + 1) * R_core^3 := by nlinarith [pow_pos hR_pos 3]
  have h_km : (M + 1) * R_core^3 < K := by
    calc (M + 1) * R_core^3 < (M + 1) * (K / (M + 1)) := mul_lt_mul_of_pos_left hR3_lt (by linarith)
      _ = K := by field_simp
  linarith

-- ============================================================================
-- SECTION 5: DISCRETE EXTERIOR CALCULUS (DEC), VARIATIONAL ZFPD 3 & RG FLOW
-- ============================================================================

/-- Recursive finite-dimensional cochain summation avoiding extra BigOperators imports. -/
def finSum : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, f => f 0 + finSum n (fun i => f i.succ)

theorem finSum_zero (n : ℕ) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [finSum]; rw [zero_add, ih]

theorem finSum_add (n : ℕ) (f g : Fin n → ℝ) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => dsimp [finSum]; rw [ih]; ring

theorem finSum_neg (n : ℕ) (f : Fin n → ℝ) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => dsimp [finSum]; rw [ih]; ring

theorem finSum_smul (n : ℕ) (c : ℝ) (f : Fin n → ℝ) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => dsimp [finSum]; rw [ih]; ring

theorem finSum_comm (n m : ℕ) (f : Fin n → Fin m → ℝ) :
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j)) := by
  induction n with
  | zero => simp [finSum, finSum_zero]
  | succ n ih =>
    dsimp [finSum]
    rw [ih, ← finSum_add]

/-- Matrix-vector application on finite DEC cochains `C^k → C^{k+1}`. -/
def decApply {m n : ℕ} (M : Fin m → Fin n → ℝ) (v : Fin n → ℝ) : Fin m → ℝ :=
  fun i => finSum n (fun j => M i j * v j)

/-- Metric Hodge-weighted discrete codifferential `δ_{k+1} = -★_k⁻¹ d_kᵀ ★_{k+1}`
    (Section 5.1.2). -/
def decCodiff {n_k n_k1 : ℕ}
    (star_k : Fin n_k → ℝ) (star_k1 : Fin n_k1 → ℝ)
    (d_k : Fin n_k1 → Fin n_k → ℝ) (w : Fin n_k1 → ℝ) : Fin n_k → ℝ :=
  fun j => -(star_k j)⁻¹ * finSum n_k1 (fun i => d_k i j * (star_k1 i * w i))

/-- Finite 4D Discrete Exterior Calculus Cellular Complex `K_Cairo` with positive
    Hodge star weights and nilpotent coboundary operators (`d_{k+1} ∘ d_k = 0`). -/
structure DEC4Complex where
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ
  star0 : Fin n0 → ℝ
  star1 : Fin n1 → ℝ
  star2 : Fin n2 → ℝ
  star3 : Fin n3 → ℝ
  star4 : Fin n4 → ℝ
  h_star0 : ∀ i, 0 < star0 i
  h_star1 : ∀ i, 0 < star1 i
  h_star2 : ∀ i, 0 < star2 i
  h_star3 : ∀ i, 0 < star3 i
  h_star4 : ∀ i, 0 < star4 i
  d0 : Fin n1 → Fin n0 → ℝ
  d1 : Fin n2 → Fin n1 → ℝ
  d2 : Fin n3 → Fin n2 → ℝ
  d3 : Fin n4 → Fin n3 → ℝ
  h_dd01 : ∀ (i : Fin n2) (m : Fin n0), finSum n1 (fun j => d1 i j * d0 j m) = 0
  h_dd12 : ∀ (i : Fin n3) (m : Fin n1), finSum n2 (fun j => d2 i j * d1 j m) = 0
  h_dd23 : ∀ (i : Fin n4) (m : Fin n2), finSum n3 (fun j => d3 i j * d2 j m) = 0

/-- 5-grade inhomogeneous cochain multivector `G_DEC = (P, A_4, F_6, T_4, Q)`. -/
@[ext]
structure DECCochain16 (K : DEC4Complex) where
  c0 : Fin K.n0 → ℝ
  c1 : Fin K.n1 → ℝ
  c2 : Fin K.n2 → ℝ
  c3 : Fin K.n3 → ℝ
  c4 : Fin K.n4 → ℝ

def DEC4Complex.delta1 (K : DEC4Complex) (w : Fin K.n1 → ℝ) : Fin K.n0 → ℝ :=
  decCodiff K.star0 K.star1 K.d0 w

def DEC4Complex.delta2 (K : DEC4Complex) (w : Fin K.n2 → ℝ) : Fin K.n1 → ℝ :=
  decCodiff K.star1 K.star2 K.d1 w

def DEC4Complex.delta3 (K : DEC4Complex) (w : Fin K.n3 → ℝ) : Fin K.n2 → ℝ :=
  decCodiff K.star2 K.star3 K.d2 w

def DEC4Complex.delta4 (K : DEC4Complex) (w : Fin K.n4 → ℝ) : Fin K.n3 → ℝ :=
  decCodiff K.star3 K.star4 K.d3 w

/-- General Lemma: Nilpotency `d_k ∘ d_{k-1} = 0` implies exact codifferential nilpotency
    `δ_k ∘ δ_{k+1} = 0` for any positive Hodge star weights. -/
theorem dec_codiff_nilpotent {n_km1 n_k n_kp1 : ℕ}
    (s_km1 : Fin n_km1 → ℝ) (s_k : Fin n_k → ℝ) (s_kp1 : Fin n_kp1 → ℝ)
    (hs_k : ∀ j, 0 < s_k j)
    (d_km1 : Fin n_k → Fin n_km1 → ℝ) (d_k : Fin n_kp1 → Fin n_k → ℝ)
    (h_dd : ∀ (i : Fin n_kp1) (m : Fin n_km1), finSum n_k (fun j => d_k i j * d_km1 j m) = 0)
    (w : Fin n_kp1 → ℝ) :
    decCodiff s_km1 s_k d_km1 (decCodiff s_k s_kp1 d_k w) = fun _ => 0 := by
  funext m
  dsimp only [decCodiff]
  have h_inner :
      finSum n_k (fun j => d_km1 j m * (s_k j * (-(s_k j)⁻¹ * finSum n_kp1 (fun i => d_k i j * (s_kp1 i * w i))))) =
      finSum n_k (fun j => -(d_km1 j m * finSum n_kp1 (fun i => d_k i j * (s_kp1 i * w i)))) := by
    congr 1
    funext j
    have hsk_ne : s_k j ≠ 0 := ne_of_gt (hs_k j)
    calc
      d_km1 j m * (s_k j * (-(s_k j)⁻¹ * finSum n_kp1 (fun i => d_k i j * (s_kp1 i * w i))))
        = -(d_km1 j m * ((s_k j * (s_k j)⁻¹) * finSum n_kp1 (fun i => d_k i j * (s_kp1 i * w i)))) := by ring
      _ = -(d_km1 j m * (1 * finSum n_kp1 (fun i => d_k i j * (s_kp1 i * w i)))) := by rw [mul_inv_cancel₀ hsk_ne]
      _ = -(d_km1 j m * finSum n_kp1 (fun i => d_k i j * (s_kp1 i * w i))) := by ring
  rw [h_inner, finSum_neg]
  have h_pull :
      finSum n_k (fun j => d_km1 j m * finSum n_kp1 (fun i => d_k i j * (s_kp1 i * w i))) =
      finSum n_k (fun j => finSum n_kp1 (fun i => d_km1 j m * (d_k i j * (s_kp1 i * w i)))) := by
    congr 1
    funext j
    exact (finSum_smul n_kp1 (d_km1 j m) (fun i => d_k i j * (s_kp1 i * w i))).symm
  rw [h_pull, finSum_comm]
  have h_each_zero :
      finSum n_kp1 (fun i => finSum n_k (fun j => d_km1 j m * (d_k i j * (s_kp1 i * w i)))) =
      finSum n_kp1 (fun _ => 0) := by
    congr 1
    funext i
    have h_factor :
        finSum n_k (fun j => d_km1 j m * (d_k i j * (s_kp1 i * w i))) =
        (s_kp1 i * w i) * finSum n_k (fun j => d_k i j * d_km1 j m) := by
      rw [← finSum_smul]
      congr 1
      funext j
      ring
    rw [h_factor, h_dd i m, mul_zero]
  rw [h_each_zero, finSum_zero, neg_zero, mul_zero]

/-- Theorem (Section 5.3.2 — Exact Discrete Ward–Takahashi 4-Current Conservation):
    For any discrete 2-cochain field `F ∈ C²(K_Cairo)`, the effective 4-current `J_eff = δ_2 F`
    is identically conserved (`δ_1 J_eff = 0`) to exact precision. -/
theorem dec_ward_current_conservation (K : DEC4Complex) (F : Fin K.n2 → ℝ) :
    K.delta1 (K.delta2 F) = fun _ => 0 :=
  dec_codiff_nilpotent K.star0 K.star1 K.star2 K.h_star1 K.d0 K.d1 K.h_dd01 F

/-- Discrete Cairo Dirac–Kähler Operator `D_DEC = d - δ` acting on `DECCochain16 K`
    (Section 5.1.2). -/
def DEC4Complex.diracKaehler (K : DEC4Complex) (G : DECCochain16 K) : DECCochain16 K where
  c0 := fun j => -(K.delta1 G.c1 j)
  c1 := fun j => decApply K.d0 G.c0 j - K.delta2 G.c2 j
  c2 := fun j => decApply K.d1 G.c1 j - K.delta3 G.c3 j
  c3 := fun j => decApply K.d2 G.c2 j - K.delta4 G.c4 j
  c4 := fun j => decApply K.d3 G.c3 j

/-- Negative Discrete Hodge–d'Alembertian `-Δ_Hodge = -(d δ + δ d)` on `DECCochain16 K`. -/
def DEC4Complex.negHodgeLaplacian (K : DEC4Complex) (G : DECCochain16 K) : DECCochain16 K where
  c0 := fun j => -(K.delta1 (decApply K.d0 G.c0) j)
  c1 := fun j => -(decApply K.d0 (K.delta1 G.c1) j + K.delta2 (decApply K.d1 G.c1) j)
  c2 := fun j => -(decApply K.d1 (K.delta2 G.c2) j + K.delta3 (decApply K.d2 G.c2) j)
  c3 := fun j => -(decApply K.d2 (K.delta3 G.c3) j + K.delta4 (decApply K.d3 G.c3) j)
  c4 := fun j => -(decApply K.d3 (K.delta4 G.c4) j)

private lemma decApply_sub {m n : ℕ} (M : Fin m → Fin n → ℝ) (u v : Fin n → ℝ) :
    decApply M (fun j => u j - v j) = fun i => decApply M u i - decApply M v i := by
  funext i
  dsimp only [decApply]
  have h1 : (fun j => M i j * (u j - v j)) = (fun j => M i j * u j + -(M i j * v j)) := by
    funext j; ring
  rw [h1, finSum_add, finSum_neg]
  ring

private lemma decApply_neg {m n : ℕ} (M : Fin m → Fin n → ℝ) (u : Fin n → ℝ) :
    decApply M (fun j => -u j) = fun i => -decApply M u i := by
  funext i
  dsimp only [decApply]
  have h1 : (fun j => M i j * (-u j)) = (fun j => -(M i j * u j)) := by funext j; ring
  rw [h1, finSum_neg]

private lemma decCodiff_sub {n_k n_k1 : ℕ}
    (s_k : Fin n_k → ℝ) (s_k1 : Fin n_k1 → ℝ)
    (d_k : Fin n_k1 → Fin n_k → ℝ) (u v : Fin n_k1 → ℝ) :
    decCodiff s_k s_k1 d_k (fun i => u i - v i) =
      fun j => decCodiff s_k s_k1 d_k u j - decCodiff s_k s_k1 d_k v j := by
  funext j
  dsimp only [decCodiff]
  have h1 : (fun i => d_k i j * (s_k1 i * (u i - v i))) =
      (fun i => d_k i j * (s_k1 i * u i) + -(d_k i j * (s_k1 i * v i))) := by
    funext i; ring
  rw [h1, finSum_add, finSum_neg]
  ring

private lemma decApply_dd_zero {n_km1 n_k n_kp1 : ℕ}
    (d_km1 : Fin n_k → Fin n_km1 → ℝ) (d_k : Fin n_kp1 → Fin n_k → ℝ)
    (h_dd : ∀ (i : Fin n_kp1) (m : Fin n_km1), finSum n_k (fun j => d_k i j * d_km1 j m) = 0)
    (u : Fin n_km1 → ℝ) :
    decApply d_k (decApply d_km1 u) = fun _ => 0 := by
  funext i
  dsimp only [decApply]
  have h_pull :
      finSum n_k (fun j => d_k i j * finSum n_km1 (fun m => d_km1 j m * u m)) =
      finSum n_k (fun j => finSum n_km1 (fun m => d_k i j * (d_km1 j m * u m))) := by
    congr 1
    funext j
    exact (finSum_smul n_km1 (d_k i j) (fun m => d_km1 j m * u m)).symm
  rw [h_pull, finSum_comm]
  have h_zero :
      finSum n_km1 (fun m => finSum n_k (fun j => d_k i j * (d_km1 j m * u m))) =
      finSum n_km1 (fun _ => 0) := by
    congr 1
    funext m
    have h_fac :
        finSum n_k (fun j => d_k i j * (d_km1 j m * u m)) =
        u m * finSum n_k (fun j => d_k i j * d_km1 j m) := by
      rw [← finSum_smul]
      congr 1
      funext j
      ring
    rw [h_fac, h_dd i m, mul_zero]
  rw [h_zero, finSum_zero]

/-- Theorem (Section 5.1.2 — Discrete Hodge–d'Alembertian Wave Identity):
    On any `DEC4Complex`, squaring the Discrete Cairo Dirac–Kähler operator `D_DEC = d - δ`
    cancels all cross-terms identically and yields the negative discrete Hodge–d'Alembertian
    `D_DEC² G = -(d δ + δ d) G`. -/
theorem dec_diracKaehler_squared (K : DEC4Complex) (G : DECCochain16 K) :
    K.diracKaehler (K.diracKaehler G) = K.negHodgeLaplacian G := by
  have h_dd01 := decApply_dd_zero K.d0 K.d1 K.h_dd01 G.c0
  have h_dd12 := decApply_dd_zero K.d1 K.d2 K.h_dd12 G.c1
  have h_dd23 := decApply_dd_zero K.d2 K.d3 K.h_dd23 G.c2
  have h_del12 := dec_codiff_nilpotent K.star0 K.star1 K.star2 K.h_star1 K.d0 K.d1 K.h_dd01 G.c2
  have h_del23 := dec_codiff_nilpotent K.star1 K.star2 K.star3 K.h_star2 K.d1 K.d2 K.h_dd12 G.c3
  have h_del34 := dec_codiff_nilpotent K.star2 K.star3 K.star4 K.h_star3 K.d2 K.d3 K.h_dd23 G.c4
  ext j
  · dsimp only [DEC4Complex.diracKaehler, DEC4Complex.negHodgeLaplacian,
      DEC4Complex.delta1, DEC4Complex.delta2]
    rw [decCodiff_sub]
    have h0 := congrFun h_del12 j
    linarith
  · dsimp only [DEC4Complex.diracKaehler, DEC4Complex.negHodgeLaplacian,
      DEC4Complex.delta1, DEC4Complex.delta2, DEC4Complex.delta3]
    rw [decApply_neg, decCodiff_sub]
    have h0 := congrFun h_del23 j
    linarith
  · dsimp only [DEC4Complex.diracKaehler, DEC4Complex.negHodgeLaplacian,
      DEC4Complex.delta2, DEC4Complex.delta3, DEC4Complex.delta4]
    rw [decApply_sub, decCodiff_sub]
    have h_d := congrFun h_dd01 j
    have h_del := congrFun h_del34 j
    linarith
  · dsimp only [DEC4Complex.diracKaehler, DEC4Complex.negHodgeLaplacian,
      DEC4Complex.delta3, DEC4Complex.delta4]
    rw [decApply_sub]
    have h_d := congrFun h_dd12 j
    linarith
  · dsimp only [DEC4Complex.diracKaehler, DEC4Complex.negHodgeLaplacian,
      DEC4Complex.delta4]
    rw [decApply_sub]
    have h_d := congrFun h_dd23 j
    linarith

/-- Concrete 2D Cairo Pentagonal Cell Complex witness (5 vertices, 5 oriented boundary edges,
    1 pentagonal face) verifying `d₁ ∘ d₀ = 0` under positive Cairo metric weights. -/
def pentagonD0 (e v : Fin 5) : ℝ :=
  if v = e then -1 else if v.val = (e.val + 1) % 5 then 1 else 0

def pentagonD1 (_ : Fin 1) (_ : Fin 5) : ℝ := 1

theorem pentagon_dd01_zero (i : Fin 1) (m : Fin 5) :
    finSum 5 (fun j => pentagonD1 i j * pentagonD0 j m) = 0 := by
  dsimp [finSum, pentagonD1, pentagonD0]
  rcases m with ⟨m, hm⟩
  match m with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | 3 => norm_num
  | 4 => norm_num

/-- Concrete `DEC4Complex` instance for a single pentagonal 2-cell with Cairo area weight
    `Λ_CQL = (2 + Φ) ℓ_KW²`. -/
def pentagonCairoDEC (cellArea : ℝ) (hA : 0 < cellArea) : DEC4Complex where
  n0 := 5
  n1 := 5
  n2 := 1
  n3 := 0
  n4 := 0
  star0 := fun _ => 1
  star1 := fun _ => 1
  star2 := fun _ => cellArea
  star3 := fun i => Fin.elim0 i
  star4 := fun i => Fin.elim0 i
  h_star0 := fun _ => by norm_num
  h_star1 := fun _ => by norm_num
  h_star2 := fun _ => hA
  h_star3 := fun i => Fin.elim0 i
  h_star4 := fun i => Fin.elim0 i
  d0 := pentagonD0
  d1 := pentagonD1
  d2 := fun i => Fin.elim0 i
  d3 := fun i => Fin.elim0 i
  h_dd01 := pentagon_dd01_zero
  h_dd12 := fun i => Fin.elim0 i
  h_dd23 := fun i => Fin.elim0 i

/-- Derived Cairo unit cell area `Λ_CQL = (2 + Φ) ℓ_KW²` (Section 5.1.3). -/
def cairoUnitCellArea_calc : ℝ :=
  (2 + KnoWellianSoftware.Φ) * KnoWellianHardware.K_01_LengthPixel^2

/-- Theorem (Section 5.1.3): `(2 + Φ) ℓ_KW²` sits inside `(9.444e-70, 9.446e-70) m²`,
    consistent with `K_71_CairoUnitCellArea = 9.444827e-70`. -/
theorem validate_cairo_unit_cell_area_bounds :
    (9.444e-70 : ℝ) < cairoUnitCellArea_calc ∧ cairoUnitCellArea_calc < 9.446e-70 := by
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  have hphi_lb : (3.61803398 : ℝ) < 2 + KnoWellianSoftware.Φ := by
    dsimp [KnoWellianSoftware.Φ]; linarith
  have hphi_ub : 2 + KnoWellianSoftware.Φ < 3.61803400 := by
    dsimp [KnoWellianSoftware.Φ]; linarith
  dsimp [cairoUnitCellArea_calc, KnoWellianHardware.K_01_LengthPixel]
  constructor <;> nlinarith

/-- Cairo lattice Golden-Ratio shear `σ_shear = ε_KW · Φ` (Section 5.1.1). -/
def cairoShear : ℝ := KnoWellianSoftware.ε_KW * KnoWellianSoftware.Φ

/-- Theorem (Section 5.1.1): `σ_shear = (3 - √5) / 4 ∈ (0.190983, 0.190984)`. -/
theorem cairo_shear_identity_and_bounds :
    cairoShear = (3 - Real.sqrt 5) / 4 ∧
    (0.190983 : ℝ) < cairoShear ∧ cairoShear < 0.190984 := by
  have h5 : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have h_id : cairoShear = (3 - Real.sqrt 5) / 4 := by
    dsimp [cairoShear, KnoWellianSoftware.ε_KW, KnoWellianSoftware.Φ]
    linear_combination (1 / 4) * h5
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  refine ⟨h_id, ?_, ?_⟩ <;> linarith

/-- Cairo Nyquist spatial cutoff `k_Nyquist = 2π / ℓ_KW` and Event-Point volume `V_E = ℓ_KW³`
    (Section 5.1.4). -/
def cairoNyquistCutoff : ℝ := (2 * Real.pi) / KnoWellianHardware.K_01_LengthPixel
def cairoEventPointVolume : ℝ := KnoWellianHardware.K_01_LengthPixel^3
def cairoVacuumImpedance : ℝ :=
  Real.sqrt (KnoWellianHardware.K_33_PermeabilityFreeSpace / KnoWellianHardware.K_32_PermittivityFreeSpace)

/-- Theorem (Sections 5.1.3–5.1.4): Derived Nyquist cutoff (`~3.889e35 rad/m`), Event-Point
    volume (`~4.218e-105 m³`), and macroscopic vacuum impedance (`~376.7303 Ω`). -/
theorem validate_cairo_uv_and_impedance_scales :
    ((3.888e35 : ℝ) < cairoNyquistCutoff ∧ cairoNyquistCutoff < 3.890e35) ∧
    ((4.217e-105 : ℝ) < cairoEventPointVolume ∧ cairoEventPointVolume < 4.219e-105) ∧
    ((376.7303 : ℝ) < cairoVacuumImpedance ∧ cairoVacuumImpedance < 376.7304) := by
  obtain ⟨⟨hpi_lb, hpi_ub⟩, _, _⟩ := pi_tight_powers
  have hk_pos : 0 < KnoWellianHardware.K_01_LengthPixel := KnoWellianHardware.validate_length_pixel_positive
  have h_nyq : (3.888e35 : ℝ) < cairoNyquistCutoff ∧ cairoNyquistCutoff < 3.890e35 := by
    dsimp [cairoNyquistCutoff, KnoWellianHardware.K_01_LengthPixel]
    constructor
    · rw [lt_div_iff₀ (by norm_num)]; linarith
    · rw [div_lt_iff₀ (by norm_num)]; linarith
  have h_vol : (4.217e-105 : ℝ) < cairoEventPointVolume ∧ cairoEventPointVolume < 4.219e-105 := by
    dsimp [cairoEventPointVolume, KnoWellianHardware.K_01_LengthPixel]
    constructor <;> norm_num
  have h_imp : (376.7303 : ℝ) < cairoVacuumImpedance ∧ cairoVacuumImpedance < 376.7304 := by
    dsimp [cairoVacuumImpedance, KnoWellianHardware.K_33_PermeabilityFreeSpace,
           KnoWellianHardware.K_32_PermittivityFreeSpace]
    constructor
    · have h0 : (376.7303 : ℝ)^2 < 1.25663706e-6 / 8.8541878e-12 := by norm_num
      have h1 := Real.sqrt_lt_sqrt (by norm_num) h0
      rwa [Real.sqrt_sq (by norm_num)] at h1
    · have h0 : (1.25663706e-6 : ℝ) / 8.8541878e-12 < 376.7304^2 := by norm_num
      have h1 := Real.sqrt_lt_sqrt (by positivity) h0
      rwa [Real.sqrt_sq (by norm_num)] at h1
  exact ⟨h_nyq, h_vol, h_imp⟩

/-- Master Variational Definition of ZFPD 3 (Section 5.2.1):
    `α_KUT⁻¹ = (4π ℏ_KUT c_KUT) / (Φ_E)²` where `Φ_E = ∮ E_eq · dA = q_eff / √ε₀`. -/
def zfpd3VariationalAlphaInv (hbar_KUT c_KUT fluxE_vot : ℝ) : ℝ :=
  (4 * Real.pi * hbar_KUT * c_KUT) / fluxE_vot^2

/-- Theorem (Section 5.2.1): Converting `vot` flux `Φ_E = q_eff / √ε₀` recovers exact
    dimensionless `4π ε₀ ℏ c / q_eff²` and yields `16π³ / 3` on Williamson's uniform-sphere ansatz. -/
theorem zfpd3_recovers_si_and_williamson_bound
    (hbar c eps0 q_eff lambda_C : ℝ)
    (hh : 0 < hbar) (hc : 0 < c) (heps : 0 < eps0) (hq : q_eff ≠ 0) (hl : lambda_C ≠ 0) :
    zfpd3VariationalAlphaInv hbar c (q_eff / Real.sqrt eps0) =
      (4 * Real.pi * eps0 * hbar * c) / q_eff^2 ∧
    zfpd3VariationalAlphaInv hbar c
      (Real.sqrt (uniformSphereChargeSq hbar c eps0 lambda_C (lambda_C / 2) (lambda_C / (4 * Real.pi)) (1 / 2) / eps0)) =
      williamsonAlphaMinInv := by
  have heps_ne : eps0 ≠ 0 := ne_of_gt heps
  have hrt_sq : (Real.sqrt eps0)^2 = eps0 := Real.sq_sqrt (le_of_lt heps)
  constructor
  · dsimp [zfpd3VariationalAlphaInv]
    rw [div_pow, hrt_sq]
    field_simp
  · rw [williamson_uniform_sphere_charge_sq hbar c eps0 lambda_C heps_ne hl]
    have hpi : 0 < Real.pi := Real.pi_pos
    have h_nonneg : 0 ≤ (3 / (4 * Real.pi^2)) * eps0 * hbar * c / eps0 := by positivity
    dsimp [zfpd3VariationalAlphaInv, williamsonAlphaMinInv]
    rw [Real.sq_sqrt h_nonneg]
    field_simp
    norm_num

/-- Augmented Lagrangian Functional `L_FEM` (Section 5.2.2) enforcing linear continuity
    (`R₁ = 0`), force-free self-equilibrium (`R₂ = 0`), and `(1,2)` winding (`Lk = 1`). -/
def augmentedLagrangianFEM (E_total inner1 inner2 R1_norm R2_norm Lk rho_pen mu_top : ℝ) : ℝ :=
  E_total + inner1 + inner2 + (rho_pen / 2) * (R1_norm^2 + R2_norm^2) + mu_top * (Lk - 1)^2

/-- Theorem (Section 7.2.2 — Zero-Dial Penalty Independence): On any feasible converged
    `(1,2)` soliton (`R₁ = 0`, `R₂ = 0`, `Lk = 1`), `L_FEM` equals `E_total` identically,
    independent of penalty weights `ρ_pen` and `μ_top`. -/
theorem augmented_lagrangian_penalty_independence (E_total rho_pen mu_top : ℝ) :
    augmentedLagrangianFEM E_total 0 0 0 0 1 rho_pen mu_top = E_total := by
  dsimp [augmentedLagrangianFEM]
  ring

private lemma pow_strict_mono_pos' {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ n : ℕ, 0 < n → a ^ n < b ^ n
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ => by simpa using hab
  | n + 2, _ => by
    have ih := pow_strict_mono_pos' ha hab (n + 1) (Nat.succ_pos n)
    have hb_pos : 0 < b := by linarith
    have hb_pow_pos : 0 < b ^ (n + 1) := pow_pos hb_pos (n + 1)
    have h1 : a ^ (n + 1) * a < b ^ (n + 1) * a := mul_lt_mul_of_pos_right ih ha
    have h2 : b ^ (n + 1) * a < b ^ (n + 1) * b := mul_lt_mul_of_pos_left hab hb_pow_pos
    have ha_eq : a ^ (n + 2) = a ^ (n + 1) * a := by ring
    have hb_eq : b ^ (n + 2) = b ^ (n + 1) * b := by ring
    linarith

/-- Theorem (Section 5.3.4 — UV/IR Renormalization Group Scale Separation):
    Planck-scale lattice anisotropy decays across the 23-decade bridge `ℓ_KW / λ_C`
    with `(ℓ_KW / λ_C) ^ |λ_RG| < 1.0e-10`. -/
theorem rg_uv_lattice_attenuation :
    (KnoWellianHardware.K_01_LengthPixel / KnoWellianHardware.K_15_ComptonWavelength) ^
      (|ZFPD_060_RG_Eigenvalue|) < 1.0e-10 := by
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  have hphi_lb : (1.618033 : ℝ) < KnoWellianSoftware.Φ := by
    dsimp [KnoWellianSoftware.Φ]; linarith
  have hphi_pos : 0 < KnoWellianSoftware.Φ := by linarith
  have h_e47 : (9953 / 10000 : ℝ) < Real.exp (-47 / 10000) := by
    have h := Real.add_one_lt_exp (show (-47 / 10000 : ℝ) ≠ 0 by norm_num)
    linarith
  have h_e47_inv : Real.exp (47 / 10000 : ℝ) < 10000 / 9953 := by
    have h1 : (9953 / 10000 : ℝ) < (Real.exp (47 / 10000 : ℝ))⁻¹ := by
      have h_neg : -(47 / 10000 : ℝ) = -47 / 10000 := by ring
      rw [← Real.exp_neg, h_neg]
      exact h_e47
    have h2 := (lt_inv_comm₀ (by norm_num) (Real.exp_pos (47 / 10000))).mp h1
    norm_num at h2
    exact h2
  have h_p10 : (Real.exp (47 / 10000 : ℝ))^10 < (10000 / 9953 : ℝ)^10 :=
    pow_strict_mono_pos' (Real.exp_pos _) h_e47_inv 10 (by decide)
  have h_n10 : (10000 / 9953 : ℝ)^10 < 1.04824 := by norm_num
  have h_p100 : ((Real.exp (47 / 10000 : ℝ))^10)^10 < (1.04824 : ℝ)^10 :=
    pow_strict_mono_pos' (by positivity) (lt_trans h_p10 h_n10) 10 (by decide)
  have h_n100 : (1.04824 : ℝ)^10 < 1.60191 := by norm_num
  have h_exp_47_eq : Real.exp (47 / 100 : ℝ) = ((Real.exp (47 / 10000 : ℝ))^10)^10 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have h_log_gt_47 : (0.47 : ℝ) < Real.log KnoWellianSoftware.Φ := by
    rw [show (0.47 : ℝ) = 47 / 100 by norm_num, Real.lt_log_iff_exp_lt hphi_pos, h_exp_47_eq]
    linarith
  have heps : KnoWellianSoftware.ε_KW = (Real.sqrt 5 - 2) / 2 :=
    KnoWellianSoftware.validate_friction_identity
  have heps_lb : (0.118033 : ℝ) < KnoWellianSoftware.ε_KW := by rw [heps]; linarith
  have hpi_ub : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h_div_lb : (0.0375 : ℝ) < KnoWellianSoftware.ε_KW / Real.pi := by
    rw [lt_div_iff₀ hpi_pos]; nlinarith
  have h_rg_neg := (validate_rg_eigenvalue_negative_and_bounded).1
  have h_abs_rg_eq : |ZFPD_060_RG_Eigenvalue| =
      Real.log KnoWellianSoftware.Φ * (1 + KnoWellianSoftware.ε_KW / Real.pi) := by
    rw [abs_of_neg h_rg_neg]
    dsimp [ZFPD_060_RG_Eigenvalue]
    ring
  have h_abs_rg_lb : (0.487 : ℝ) < |ZFPD_060_RG_Eigenvalue| := by
    rw [h_abs_rg_eq]
    nlinarith
  -- Upper bound on Real.exp 53 < 1.222e23 < (6.66e-24)⁻¹
  have h_e200 : (199 / 200 : ℝ) < Real.exp (-1 / 200) := by
    have h := Real.add_one_lt_exp (show (-1 / 200 : ℝ) ≠ 0 by norm_num)
    linarith
  have h_e200_inv : Real.exp (1 / 200 : ℝ) < 200 / 199 := by
    have h1 : (199 / 200 : ℝ) < (Real.exp (1 / 200 : ℝ))⁻¹ := by
      have h_neg : -(1 / 200 : ℝ) = -1 / 200 := by ring
      rw [← Real.exp_neg, h_neg]
      exact h_e200
    have h2 := (lt_inv_comm₀ (by norm_num) (Real.exp_pos (1 / 200))).mp h1
    norm_num at h2
    exact h2
  have h_q10 : (Real.exp (1 / 200 : ℝ))^10 < (200 / 199 : ℝ)^10 :=
    pow_strict_mono_pos' (Real.exp_pos _) h_e200_inv 10 (by decide)
  have h_m10 : (200 / 199 : ℝ)^10 < 1.051404 := by norm_num
  have h_q100 : ((Real.exp (1 / 200 : ℝ))^10)^10 < (1.051404 : ℝ)^10 :=
    pow_strict_mono_pos' (by positivity) (lt_trans h_q10 h_m10) 10 (by decide)
  have h_m100 : (1.051404 : ℝ)^10 < 1.651205 := by norm_num
  have h_q200 : (((Real.exp (1 / 200 : ℝ))^10)^10)^2 < (1.651205 : ℝ)^2 :=
    pow_strict_mono_pos' (by positivity) (lt_trans h_q100 h_m100) 2 (by decide)
  have h_m200 : (1.651205 : ℝ)^2 < 2.726478 := by norm_num
  have h_exp1_eq : Real.exp 1 = (((Real.exp (1 / 200 : ℝ))^10)^10)^2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have h_exp1_ub : Real.exp 1 < 2.726478 := by
    rw [h_exp1_eq]
    exact lt_trans h_q200 h_m200
  have h_exp4_ub : Real.exp 4 < 55.2597 := by
    have h1 : (Real.exp 1)^4 < (2.726478 : ℝ)^4 :=
      pow_strict_mono_pos' (Real.exp_pos 1) h_exp1_ub 4 (by decide)
    have h2 : Real.exp 4 = (Real.exp 1)^4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h3 : (2.726478 : ℝ)^4 < 55.2597 := by norm_num
    linarith
  have h_exp16_ub : Real.exp 16 < 9324685 := by
    have h1 : (Real.exp 4)^4 < (55.2597 : ℝ)^4 :=
      pow_strict_mono_pos' (Real.exp_pos 4) h_exp4_ub 4 (by decide)
    have h2 : Real.exp 16 = (Real.exp 4)^4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h3 : (55.2597 : ℝ)^4 < 9324685 := by norm_num
    linarith
  have h_exp48_ub : Real.exp 48 < 8.1078e20 := by
    have h1 : (Real.exp 16)^3 < (9324685 : ℝ)^3 :=
      pow_strict_mono_pos' (Real.exp_pos 16) h_exp16_ub 3 (by decide)
    have h2 : Real.exp 48 = (Real.exp 16)^3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h3 : (9324685 : ℝ)^3 < 8.1078e20 := by norm_num
    linarith
  have h_exp5_ub : Real.exp 5 < 150.665 := by
    have h1 : (Real.exp 1)^5 < (2.726478 : ℝ)^5 :=
      pow_strict_mono_pos' (Real.exp_pos 1) h_exp1_ub 5 (by decide)
    have h2 : Real.exp 5 = (Real.exp 1)^5 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h3 : (2.726478 : ℝ)^5 < 150.665 := by norm_num
    linarith
  have h_exp53_ub : Real.exp 53 < 1.222e23 := by
    have h_add : Real.exp 53 = Real.exp 48 * Real.exp 5 := by
      rw [show (53 : ℝ) = 48 + 5 by norm_num, Real.exp_add]
    rw [h_add]
    have h1 : Real.exp 48 * Real.exp 5 < 8.1078e20 * 150.665 :=
      mul_lt_mul' (le_of_lt h_exp48_ub) h_exp5_ub (le_of_lt (Real.exp_pos 5)) (by positivity)
    have h2 : (8.1078e20 : ℝ) * 150.665 < 1.222e23 := by norm_num
    linarith
  set r := KnoWellianHardware.K_01_LengthPixel / KnoWellianHardware.K_15_ComptonWavelength
  have hr_pos : 0 < r := by
    dsimp [r, KnoWellianHardware.K_01_LengthPixel, KnoWellianHardware.K_15_ComptonWavelength]
    norm_num
  have hr_lt_exp_neg53 : r < Real.exp (-53) := by
    rw [Real.exp_neg, lt_inv_comm₀ hr_pos (Real.exp_pos 53)]
    have hr_inv_gt : (1.50e23 : ℝ) < r⁻¹ := by
      dsimp [r, KnoWellianHardware.K_01_LengthPixel, KnoWellianHardware.K_15_ComptonWavelength]
      norm_num
    linarith
  have h_log_r_lt : Real.log r < -53 := by
    rw [Real.log_lt_iff_lt_exp hr_pos]
    exact hr_lt_exp_neg53
  -- Lower bound on Real.exp 25 > 1.0e10 => Real.exp (-25) < 1.0e-10
  have h_e18 : (9 / 8 : ℝ) < Real.exp (1 / 8) := by
    have h := Real.add_one_lt_exp (show (1 / 8 : ℝ) ≠ 0 by norm_num)
    linarith
  have h_e8 : (2.565 : ℝ) < Real.exp 1 := by
    have h1 : (9 / 8 : ℝ)^8 < (Real.exp (1 / 8))^8 :=
      pow_strict_mono_pos' (by norm_num) h_e18 8 (by decide)
    have h2 : Real.exp 1 = (Real.exp (1 / 8))^8 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h3 : (2.565 : ℝ) < (9 / 8 : ℝ)^8 := by norm_num
    linarith
  have h_e5_lb : (111 : ℝ) < Real.exp 5 := by
    have h1 : (2.565 : ℝ)^5 < (Real.exp 1)^5 :=
      pow_strict_mono_pos' (by norm_num) h_e8 5 (by decide)
    have h2 : Real.exp 5 = (Real.exp 1)^5 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h3 : (111 : ℝ) < (2.565 : ℝ)^5 := by norm_num
    linarith
  have h_e25_lb : (1.0e10 : ℝ) < Real.exp 25 := by
    have h1 : (111 : ℝ)^5 < (Real.exp 5)^5 :=
      pow_strict_mono_pos' (by norm_num) h_e5_lb 5 (by decide)
    have h2 : Real.exp 25 = (Real.exp 5)^5 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h3 : (1.0e10 : ℝ) < (111 : ℝ)^5 := by norm_num
    linarith
  have h_exp_neg25_lt : Real.exp (-25) < 1.0e-10 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 25) (by norm_num)]
    have h_inv : (1.0e-10 : ℝ)⁻¹ = 1.0e10 := by norm_num
    rw [h_inv]
    exact h_e25_lb
  rw [Real.rpow_def_of_pos hr_pos]
  have h_arg_lt : Real.log r * |ZFPD_060_RG_Eigenvalue| < -25 := by
    nlinarith
  exact lt_trans (Real.exp_lt_exp.mpr h_arg_lt) h_exp_neg25_lt

-- ============================================================================
-- SECTION 6: COLLIDER SCALES, QED RUNNING & INVARIANT 4D ASH DENSITY
-- ============================================================================

/-- Current LEP/PETRA/SLAC collider point-like electron bound `R_e < 10⁻¹⁹ m` (Section 6.1.1). -/
def lepElectronRadiusLimit : ℝ := 1.0e-19

/-- Theorem (Section 6.1.1–6.1.2): The 3D Cairo Event-Point floor `ℓ_KW` sits sixteen orders
    of magnitude below the `10⁻¹⁹ m` collider bound, which itself sits six orders below `λbar_C`. -/
theorem collider_pointlike_scale_hierarchy :
    KnoWellianHardware.K_01_LengthPixel < lepElectronRadiusLimit ∧
    lepElectronRadiusLimit < KnoWellianHardware.K_15_ComptonWavelength / (2 * Real.pi) := by
  obtain ⟨⟨_, hpi_ub⟩, _, _⟩ := pi_tight_powers
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  dsimp [KnoWellianHardware.K_01_LengthPixel, lepElectronRadiusLimit,
         KnoWellianHardware.K_15_ComptonWavelength]
  constructor
  · norm_num
  · rw [lt_div_iff₀ (by positivity)]
    linarith

/-- One-loop QED running coupling above threshold (Section 6.2.1):
    `α(q²) = α_0 / [1 - (α_0 / (3π)) * coeff * ln(q² / m_e²)]`. -/
def qedRunningAlpha (alpha0 q2 m_e2 coeff : ℝ) : ℝ :=
  alpha0 / (1 - (alpha0 / (3 * Real.pi)) * coeff * Real.log (q2 / m_e2))

/-- Theorem (Section 6.2.1): At `q² = m_e²`, `ln(1) = 0` and running recovers `α_0`. -/
theorem qed_running_at_threshold (alpha0 m_e2 coeff : ℝ) (hm : m_e2 ≠ 0) :
    qedRunningAlpha alpha0 m_e2 m_e2 coeff = alpha0 := by
  dsimp [qedRunningAlpha]
  rw [div_self hm, Real.log_one]
  ring

/-- Theorem (Section 6.2.1): Above threshold (`q² > m_e²`, `0 < Π < 1`), vacuum polarization
    screening increases the effective coupling (`α(q²) > α_0`). -/
theorem qed_running_increases_above_threshold (alpha0 q2 m_e2 coeff : ℝ)
    (ha : 0 < alpha0) (hm : 0 < m_e2) (hq : m_e2 < q2) (hc : 0 < coeff)
    (h_sub : (alpha0 / (3 * Real.pi)) * coeff * Real.log (q2 / m_e2) < 1) :
    alpha0 < qedRunningAlpha alpha0 q2 m_e2 coeff := by
  have h_log : 0 < Real.log (q2 / m_e2) := Real.log_pos ((one_lt_div hm).mpr hq)
  have h_pi : 0 < Real.pi := Real.pi_pos
  have h_vac_pos : 0 < (alpha0 / (3 * Real.pi)) * coeff * Real.log (q2 / m_e2) := by positivity
  set vac := (alpha0 / (3 * Real.pi)) * coeff * Real.log (q2 / m_e2)
  have h_den_pos : 0 < 1 - vac := by linarith
  have h_den_lt : 1 - vac < 1 := by linarith
  dsimp [qedRunningAlpha]
  rw [lt_div_iff₀ h_den_pos]
  nlinarith

/-- Theorem (Section 6.2.1 — Avoidance of the QED Landau Pole Below the Nyquist Cutoff):
    For `0 < α₀ < 1/137` and total Standard Model charged-fermion sum `0 ≤ Σ Q_f² ≤ 8`,
    the 1-loop screening term remains strictly `< 1` up to the Planck Nyquist cutoff
    `(k_Nyquist · λbar_C)² = (λ_C / ℓ_KW)²`, preventing any Landau pole divergence. -/
theorem no_landau_pole_below_nyquist (alpha0 coeff : ℝ)
    (ha_pos : 0 < alpha0) (ha_ub : alpha0 < 1 / 137)
    (hc_nonneg : 0 ≤ coeff) (hc_ub : coeff ≤ 8) :
    let q2_ratio_nyquist := (KnoWellianHardware.K_15_ComptonWavelength / KnoWellianHardware.K_01_LengthPixel)^2
    (alpha0 / (3 * Real.pi)) * coeff * Real.log q2_ratio_nyquist < 1 := by
  dsimp only
  have h_e18 : (9 / 8 : ℝ) < Real.exp (1 / 8) := by
    have h := Real.add_one_lt_exp (show (1 / 8 : ℝ) ≠ 0 by norm_num)
    linarith
  have h_e8 : (2.565 : ℝ) < Real.exp 1 := by
    have h1 : (9 / 8 : ℝ)^8 < (Real.exp (1 / 8))^8 :=
      pow_strict_mono_pos' (by norm_num) h_e18 8 (by decide)
    have hm : (1 : ℝ) = ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) := by norm_num
    rw [hm, Real.exp_nat_mul]
    linarith [(by norm_num : (2.565 : ℝ) < (9 / 8 : ℝ)^8)]
  have h_e5_lb : (111 : ℝ) < Real.exp 5 := by
    have h1 : (2.565 : ℝ)^5 < (Real.exp 1)^5 :=
      pow_strict_mono_pos' (by norm_num) h_e8 5 (by decide)
    have hm : (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 := by norm_num
    rw [hm, Real.exp_nat_mul]
    linarith [(by norm_num : (111 : ℝ) < (2.565 : ℝ)^5)]
  have h_e25_lb : (1.68e10 : ℝ) < Real.exp 25 := by
    have h1 : (111 : ℝ)^5 < (Real.exp 5)^5 :=
      pow_strict_mono_pos' (by norm_num) h_e5_lb 5 (by decide)
    have hm : (25 : ℝ) = ((5 : ℕ) : ℝ) * 5 := by norm_num
    rw [hm, Real.exp_nat_mul]
    linarith [(by norm_num : (1.68e10 : ℝ) < (111 : ℝ)^5)]
  have h_e100_lb : (7.96e40 : ℝ) < Real.exp 100 := by
    have h1 : (1.68e10 : ℝ)^4 < (Real.exp 25)^4 :=
      pow_strict_mono_pos' (by norm_num) h_e25_lb 4 (by decide)
    have hm : (100 : ℝ) = ((4 : ℕ) : ℝ) * 25 := by norm_num
    rw [hm, Real.exp_nat_mul]
    linarith [(by norm_num : (7.96e40 : ℝ) < (1.68e10 : ℝ)^4)]
  have h_e15_lb : (1.36e6 : ℝ) < Real.exp 15 := by
    have h1 : (111 : ℝ)^3 < (Real.exp 5)^3 :=
      pow_strict_mono_pos' (by norm_num) h_e5_lb 3 (by decide)
    have hm : (15 : ℝ) = ((3 : ℕ) : ℝ) * 5 := by norm_num
    rw [hm, Real.exp_nat_mul]
    linarith [(by norm_num : (1.36e6 : ℝ) < (111 : ℝ)^3)]
  have h_e115_lb : (1.0e47 : ℝ) < Real.exp 115 := by
    have h_add : Real.exp 115 = Real.exp 100 * Real.exp 15 := by
      rw [show (115 : ℝ) = 100 + 15 by norm_num, Real.exp_add]
    rw [h_add]
    have h1 : (7.96e40 : ℝ) * 1.36e6 < Real.exp 100 * Real.exp 15 :=
      mul_lt_mul' (le_of_lt h_e100_lb) h_e15_lb (by positivity) (by positivity)
    linarith [(by norm_num : (1.0e47 : ℝ) < (7.96e40 : ℝ) * 1.36e6)]
  set q2 := (KnoWellianHardware.K_15_ComptonWavelength / KnoWellianHardware.K_01_LengthPixel)^2
  have hq2_pos : 0 < q2 := by
    dsimp [q2, KnoWellianHardware.K_15_ComptonWavelength, KnoWellianHardware.K_01_LengthPixel]
    norm_num
  have hq2_ub : q2 < 2.26e46 := by
    dsimp [q2, KnoWellianHardware.K_15_ComptonWavelength, KnoWellianHardware.K_01_LengthPixel]
    norm_num
  have h_log_ub : Real.log q2 < 115 := by
    rw [Real.log_lt_iff_lt_exp hq2_pos]
    linarith
  have h_log_nonneg : 0 ≤ Real.log q2 := by
    apply Real.log_nonneg
    dsimp [q2, KnoWellianHardware.K_15_ComptonWavelength, KnoWellianHardware.K_01_LengthPixel]
    norm_num
  have hpi_lb : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1 : (alpha0 / (3 * Real.pi)) * coeff * Real.log q2 ≤ ((1 / 137 : ℝ) / (3 * 3.14159)) * 8 * 115 := by
    have ha_div : alpha0 / (3 * Real.pi) ≤ (1 / 137 : ℝ) / (3 * 3.14159) := by
      have h_a1 : alpha0 / (3 * Real.pi) < (1 / 137) / (3 * Real.pi) :=
        div_lt_div_of_pos_right ha_ub (by positivity)
      have h_a2 : (1 / 137 : ℝ) / (3 * Real.pi) < (1 / 137) / (3 * 3.14159) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      linarith
    have h_div_nonneg : 0 ≤ alpha0 / (3 * Real.pi) := by positivity
    have h_c_nonneg : 0 ≤ (alpha0 / (3 * Real.pi)) * coeff := by positivity
    have h_p1 : (alpha0 / (3 * Real.pi)) * coeff ≤ ((1 / 137 : ℝ) / (3 * 3.14159)) * 8 :=
      mul_le_mul ha_div hc_ub hc_nonneg (by positivity)
    exact mul_le_mul h_p1 (le_of_lt h_log_ub) h_log_nonneg (by positivity)
  linarith [(by norm_num : ((1 / 137 : ℝ) / (3 * 3.14159)) * 8 * 115 < 1)]

/-- Lorentz-invariant 4-dimensional spacetime actualization density `ρ̇_Ash = ν_KW / V_E = c / ℓ_KW⁴`
    (Section 6.3.3). -/
def lorentzInvariantAshDensity (c_val l_KW : ℝ) : ℝ := c_val / l_KW^4

theorem ash_density_lorentz_invariance (N_events c_val dt dx dy dz det_Lambda : ℝ)
    (h_det : det_Lambda = 1) (h_vol : c_val * dt * dx * dy * dz ≠ 0) :
    N_events / (det_Lambda * (c_val * dt * dx * dy * dz)) =
      N_events / (c_val * dt * dx * dy * dz) := by
  rw [h_det, one_mul]

-- ============================================================================
-- SECTION 7 & 8: AMR SCALE GAP, MDL COMPRESSION & EPISTEMIC FALSIFICATION
-- ============================================================================

/-- Theorem (Section 7.1.1 — The 23-Decade AMR Bottleneck): A uniform 3D grid at Planck
    resolution across a single Compton wavelength requires `> 10⁶⁹` cells. -/
theorem uniform_planck_grid_cells_exceed_1e69 :
    (KnoWellianHardware.K_15_ComptonWavelength / KnoWellianHardware.K_01_LengthPixel)^3 > 1.0e69 := by
  dsimp [KnoWellianHardware.K_15_ComptonWavelength, KnoWellianHardware.K_01_LengthPixel]
  norm_num

/-- Rissanen's Minimum Description Length (MDL) and Bayesian Information Criterion (BIC)
    scores for model selection (Section 7.2.1). -/
def mdlTotal (L_H L_D_given_H : ℝ) : ℝ := L_H + L_D_given_H

def bicScore (k_eff N residuals_sq : ℝ) : ℝ := k_eff * Real.log N + residuals_sq

/-- Theorem (Section 7.2.1 — Kolmogorov Compression of Dynamical DEC Solvers):
    A fixed-complexity dynamical generator (`L_H_dyn` independent of observable count `N`)
    strictly outperforms per-constant algebraic curve fits (`L_H_fit(N) = N * c_fit`) for all
    `N > L_H_dyn / c_fit` at equal empirical residual cost. -/
theorem dynamical_model_beats_per_constant_fit (L_H_dyn c_fit L_res N : ℝ)
    (hc : 0 < c_fit) (hN : L_H_dyn / c_fit < N) :
    mdlTotal L_H_dyn L_res < mdlTotal (N * c_fit) L_res := by
  dsimp [mdlTotal]
  have h1 : L_H_dyn < N * c_fit := (div_lt_iff₀ hc).mp hN
  linarith

/-- Gate 0 computational falsification gate for AMR-FEM execution (Section 8.1.1 & Table 8.1):
    converged `Lk = 1` flux eigenvalue must fall inside `137.036 ± 0.001`. -/
def passesGate0Flux (alpha_inv_FEM : ℝ) : Prop :=
  137.035 ≤ alpha_inv_FEM ∧ alpha_inv_FEM ≤ 137.037

/-- Experimental falsification thresholds from Section 8.2–8.4 (`δσ/σ < 10⁻⁶`, `Δθ < 10⁻¹²`). -/
def mollerAsymmetryFalsificationCutoff : ℝ := 1.0e-6
def vacuumDeflectionFalsificationCutoff : ℝ := 1.0e-12

/-- Bayes-factor epistemic decision classification (`ln B₁₀ > 10` strong confirmation;
    `ln B₁₀ < -10` decisive refutation, Section 8.6). -/
inductive BayesDecision
  | StrongConfirmation
  | Inconclusive
  | DecisiveRefutation
  deriving DecidableEq, Repr

def classifyBayesEvidence (lnB10 : ℝ) : BayesDecision :=
  if 10 < lnB10 then BayesDecision.StrongConfirmation
  else if lnB10 < -10 then BayesDecision.DecisiveRefutation
  else BayesDecision.Inconclusive

theorem bayes_decision_partition (lnB10 : ℝ) :
    (10 < lnB10 → classifyBayesEvidence lnB10 = BayesDecision.StrongConfirmation) ∧
    (lnB10 < -10 → classifyBayesEvidence lnB10 = BayesDecision.DecisiveRefutation) ∧
    (-10 ≤ lnB10 ∧ lnB10 ≤ 10 → classifyBayesEvidence lnB10 = BayesDecision.Inconclusive) := by
  refine ⟨fun h => ?_, fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · simp [classifyBayesEvidence, h]
  · have h_not : ¬ (10 < lnB10) := by linarith
    simp [classifyBayesEvidence, h_not, h]
  · have h_n1 : ¬ (10 < lnB10) := by linarith
    have h_n2 : ¬ (lnB10 < -10) := by linarith
    simp [classifyBayesEvidence, h_n1, h_n2]

end
end KnoWellianTopologicallyElectrodynamicAlpha
