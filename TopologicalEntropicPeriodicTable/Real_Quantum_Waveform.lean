import Mathlib.Data.Nat.Basic
import Mathlib.Basic.Real.Basic          -- Use Mathlib.Data.Real.Basic on upstream Mathlib4
import Mathlib.Analysis.Real.Sqrt        -- Use Mathlib.Data.Real.Sqrt on upstream Mathlib4
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

import TopologicalEntropicPeriodicTable.SOFTWARE_CORE
import TopologicalEntropicPeriodicTable.PHYSICAL_HARDWARE_SHELL
import TopologicalEntropicPeriodicTable.Space_Time_and_Existence
import TopologicalEntropicPeriodicTable.Topological_Electrodynamics
import TopologicalEntropicPeriodicTable.Topologically_Electrodynamic_Alpha
import TopologicalEntropicPeriodicTable.Exorcising_Abstract_Imaginary

/-!
Copyright (c) 2026 David Noel Lynch (~3K) & The Unified Field Architecture Group.
Released under Apache 2.0 license as described in the file LICENSE.

# Exorcising the Abstract Imaginary from the Quantum Waveform Equation (`Real_Quantum_Waveform.lean`)
Machine-checked formalization of the algebraic, spinor, kinematic, hydrodynamic,
symplectic-numerical, and multiparticle theorems introduced in:
  "Exorcising the Abstract Imaginary from the Quantum Waveform Equation:
   Unlocking Schrödinger's Box via Covariant Real Clifford Multivector Geometry"
  Master Archive DOI: 10.5281/zenodo.22777669

Zero `s o r r y` placeholders. Zero custom axioms.
-/

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace KnoWellianRealQuantumWaveform

open KnoWellianTopologicalElectrodynamics
open KnoWellianTopologicallyElectrodynamicAlpha
open KnoWellianExorcisingImaginary

noncomputable section

private theorem c_zero_def : (0 : Clifford16) = cliffZero := rfl
private theorem c_add_def (x y : Clifford16) : x + y = cliffAdd x y := rfl
private theorem c_sub_def (x y : Clifford16) : x - y = cliffSub x y := rfl
private theorem c_neg_def (x : Clifford16)   : -x    = cliffNeg x   := rfl
private theorem c_smul_def (r : ℝ) (x : Clifford16) : r • x = cliffSmul r x := rfl
private theorem c_mul_def (x y : Clifford16) : x * y = cliffMul x y := rfl

private lemma alpha_P_mul' (x : Clifford16) : alpha_P * x = x := by
  rw [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_P]; ext <;> ring

private lemma mul_alpha_P' (x : Clifford16) : x * alpha_P = x := by
  rw [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_P]; ext <;> ring

private lemma cliff_mul_add_left' (a b c : Clifford16) : a * (b + c) = a * b + a * c := by
  simp only [c_mul_def, c_add_def]; dsimp only [cliffMul, cliffAdd]; ext <;> ring

private lemma cliff_mul_sub_left' (a b c : Clifford16) : a * (b - c) = a * b - a * c := by
  simp only [c_mul_def, c_sub_def]; dsimp only [cliffMul, cliffSub]; ext <;> ring

private lemma cliff_mul_add_right' (a b c : Clifford16) : (a + b) * c = a * c + b * c := by
  simp only [c_mul_def, c_add_def]; dsimp only [cliffMul, cliffAdd]; ext <;> ring

private lemma cliff_mul_sub_right' (a b c : Clifford16) : (a - b) * c = a * c - b * c := by
  simp only [c_mul_def, c_sub_def]; dsimp only [cliffMul, cliffSub]; ext <;> ring

private lemma cliff_mul_smul_left' (r : ℝ) (a b : Clifford16) : (r • a) * b = r • (a * b) := by
  simp only [c_mul_def, c_smul_def]; dsimp only [cliffMul, cliffSmul]; ext <;> ring

private lemma cliff_mul_smul_right' (r : ℝ) (a b : Clifford16) : a * (r • b) = r • (a * b) := by
  simp only [c_mul_def, c_smul_def]; dsimp only [cliffMul, cliffSmul]; ext <;> ring

private lemma cliff_neg_mul' (a b : Clifford16) : (-a) * b = -(a * b) := by
  simp only [c_mul_def, c_neg_def]; dsimp only [cliffMul, cliffNeg]; ext <;> ring

private lemma cliff_smul_smul' (r s : ℝ) (x : Clifford16) : r • (s • x) = (r * s) • x := by
  simp only [c_smul_def]; dsimp only [cliffSmul]; ext <;> ring

private lemma cliffMul_p_comm (x y : Clifford16) : (x * y).p = (y * x).p := by
  rw [c_mul_def, c_mul_def]; dsimp only [cliffMul]; ring

private lemma dag_smul (r : ℝ) (x : Clifford16) : dag (r • x) = r • dag x := by
  rw [c_smul_def, c_smul_def]; dsimp only [dag, cliffSmul]; ext <;> ring

private lemma applyD4_eval'' (d0 d1 d2 d3 : Clifford16) :
    applyD4 d0 d1 d2 d3 =
      ⟨ d0.a0 + d1.a1 + d2.a2 + d3.a3,
        d0.p  + d1.e1 + d2.e2 + d3.e3,
       -d0.e1 - d1.p  - d2.b12 + d3.b31,
       -d0.e2 + d1.b12 - d2.p  - d3.b23,
       -d0.e3 - d1.b31 + d2.b23 - d3.p,
       -d0.a1 - d1.a0 - d2.t3 + d3.t2,
       -d0.a2 + d1.t3 - d2.a0 - d3.t1,
       -d0.a3 - d1.t2 + d2.t1 - d3.a0,
        d0.t1 + d1.t0 - d2.a3 + d3.a2,
        d0.t2 + d1.a3 + d2.t0 - d3.a1,
        d0.t3 - d1.a2 + d2.a1 + d3.t0,
        d0.q  - d1.b23 - d2.b31 - d3.b12,
        d0.b23 - d1.q  - d2.e3 + d3.e2,
        d0.b31 + d1.e3 - d2.q  - d3.e1,
        d0.b12 - d1.e2 + d2.e1 - d3.q,
        d0.t0 + d1.t1 + d2.t2 + d3.t3⟩ := by
  dsimp only [applyD4]
  change cliffSub (cliffSub (cliffSub (cliffMul alpha_0 d0) (cliffMul alpha_1 d1))
    (cliffMul alpha_2 d2)) (cliffMul alpha_3 d3) = _
  dsimp only [cliffSub, cliffMul, mkG16, alpha_0, alpha_1, alpha_2, alpha_3]
  ext <;> ring

-- ============================================================================
-- SECTION 1: SCHRÖDINGER'S QUADRATURE & REAL 4TH-ORDER FACTORIZATION
-- ============================================================================

/-- Canonical spatial spin-plane bi-vector `α_{21} ≡ -α_{12} = α_2 α_1` (Sections 2.4 & 7.1). -/
def alpha_21 : Clifford16 := ⟨0,0,0,0,0,0,0,0, 0,0,-1, 0,0,0,0,0⟩

theorem alpha_21_invariants :
    alpha_21 = alpha_2 * alpha_1 ∧
    alpha_21 * alpha_21 = -alpha_P ∧
    dag alpha_21 = -alpha_21 ∧
    alpha_21 * dag alpha_21 = alpha_P := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [c_mul_def, c_neg_def]
     dsimp only [cliffMul, cliffNeg, dag, mkG16, alpha_21, alpha_12, alpha_2, alpha_1, alpha_P]
     ext <;> norm_num)

/-- Right-multiplication endomorphism `R_{α_{21}}(x) = x · α_{21}` replacing scalar `i`. -/
def rightAction21 (x : Clifford16) : Clifford16 := x * alpha_21

theorem rightAction21_sq (x : Clifford16) :
    rightAction21 (rightAction21 x) = -x := by
  dsimp only [rightAction21]
  rw [clifford16_mul_assoc, (alpha_21_invariants).2.1]
  simp only [c_mul_def, c_neg_def]
  dsimp only [cliffMul, cliffNeg, mkG16, alpha_P]
  ext <;> ring

/-- Real spin-plane exponential rotor `exp(α_{21} θ) = cos(θ) α_P + sin(θ) α_{21}`. -/
def expAlpha21 (theta : ℝ) : Clifford16 :=
  (Real.cos theta) • alpha_P + (Real.sin theta) • alpha_21

theorem expAlpha21_zero : expAlpha21 0 = alpha_P := by
  dsimp only [expAlpha21]
  rw [Real.cos_zero, Real.sin_zero]
  simp only [c_add_def, c_smul_def]
  dsimp only [cliffAdd, cliffSmul, mkG16, alpha_P, alpha_21]
  ext <;> norm_num

theorem expAlpha21_add (th1 th2 : ℝ) :
    expAlpha21 th1 * expAlpha21 th2 = expAlpha21 (th1 + th2) := by
  dsimp only [expAlpha21]
  rw [Real.cos_add, Real.sin_add]
  simp only [c_mul_def, c_add_def, c_smul_def]
  dsimp only [cliffMul, cliffAdd, cliffSmul, mkG16, alpha_P, alpha_21]
  ext <;> ring

theorem expAlpha21_dag (theta : ℝ) :
    dag (expAlpha21 theta) = expAlpha21 (-theta) := by
  dsimp only [expAlpha21]
  rw [Real.cos_neg, Real.sin_neg]
  simp only [c_add_def, c_smul_def]
  dsimp only [dag, cliffAdd, cliffSmul, mkG16, alpha_P, alpha_21]
  ext <;> ring

theorem expAlpha21_norm_one (theta : ℝ) :
    expAlpha21 theta * dag (expAlpha21 theta) = alpha_P := by
  rw [expAlpha21_dag, expAlpha21_add, add_neg_cancel, expAlpha21_zero]

private lemma expAlpha21_comm_alpha21 (theta : ℝ) :
    expAlpha21 theta * alpha_21 = alpha_21 * expAlpha21 theta := by
  dsimp only [expAlpha21]
  simp only [c_add_def, c_mul_def, c_smul_def]
  dsimp only [cliffAdd, cliffMul, cliffSmul, mkG16, alpha_P, alpha_21]
  ext <;> ring

/-- Theorem (Section 2.4.1 — Quadrature Crisis Resolution):
    Rotating a real spatial amplitude `φ(x)` inside the `α_{21}` spin plane preserves
    exact local energy/*vot* density `φ(x)² α_P` at all phases `θ` without zero-crossing loss. -/
theorem schrodinger_quadrature_norm_invariant (phi theta : ℝ) :
    (phi • expAlpha21 theta) * dag (phi • expAlpha21 theta) = (phi^2) • alpha_P := by
  rw [dag_smul, cliff_mul_smul_left', cliff_mul_smul_right', cliff_smul_smul',
      expAlpha21_norm_one]
  congr 1; ring

/-- Theorem (Section 2.2.3 — Real Clifford Factorization of Schrödinger's 1926 4th-Order PDE):
    `(H + ħ ∂_t R_{21})(H - ħ ∂_t R_{21}) x = H² x + ħ² ∂_t² x`. -/
theorem schrodinger_fourth_order_factorization
    (hbar : ℝ) (H2_x dt2_x H_dt_x : Clifford16) :
    (H2_x - hbar • rightAction21 H_dt_x) +
      hbar • rightAction21 (H_dt_x - hbar • rightAction21 dt2_x) =
    H2_x + (hbar^2) • dt2_x := by
  dsimp only [rightAction21]
  rw [cliff_mul_sub_right', cliff_mul_smul_left']
  have hsq : (dt2_x * alpha_21) * alpha_21 = -dt2_x := rightAction21_sq dt2_x
  rw [hsq]
  simp only [c_add_def, c_sub_def, c_smul_def, c_neg_def]
  dsimp only [cliffAdd, cliffSub, cliffSmul, cliffNeg]
  ext <;> ring

-- ============================================================================
-- SECTION 2: REST-FRAME SPLIT (G_even = G_3^+ ⊕ G_3^-), BIJECTIONS & PAULI
-- ============================================================================

/-- Rest-frame temporal parity involution `x ↦ α_0 x α_0` (Section 5.3.1 & App. A.1.2). -/
def restParity (x : Clifford16) : Clifford16 := alpha_0 * x * alpha_0

/-- 4D Spatial Quaternion Sub-Algebra `G_3^+ = span{α_P, α_23, α_31, α_12} ≅ ℍ`. -/
def IsG3Plus (x : Clifford16) : Prop :=
  x.a0 = 0 ∧ x.a1 = 0 ∧ x.a2 = 0 ∧ x.a3 = 0 ∧
  x.e1 = 0 ∧ x.e2 = 0 ∧ x.e3 = 0 ∧
  x.t0 = 0 ∧ x.t1 = 0 ∧ x.t2 = 0 ∧ x.t3 = 0 ∧ x.q = 0

/-- 4D Relativistic Boost & Chiral Sector `G_3^- = span{α_10, α_20, α_30, α_0123}`. -/
def IsG3Minus (x : Clifford16) : Prop :=
  x.p = 0 ∧ x.a0 = 0 ∧ x.a1 = 0 ∧ x.a2 = 0 ∧ x.a3 = 0 ∧
  x.b23 = 0 ∧ x.b31 = 0 ∧ x.b12 = 0 ∧
  x.t0 = 0 ∧ x.t1 = 0 ∧ x.t2 = 0 ∧ x.t3 = 0

/-- 2D Spin-Projected Schrödinger Sub-Plane `G_{2,spin}^+ = span{α_P, α_21}`. -/
def IsG2Spin (x : Clifford16) : Prop :=
  IsG3Plus x ∧ x.b23 = 0 ∧ x.b31 = 0

private lemma alpha0_left_eval (x : Clifford16) :
    alpha_0 * x = ⟨x.a0, x.p, -x.e1, -x.e2, -x.e3, -x.a1, -x.a2, -x.a3,
                   x.t1, x.t2, x.t3, x.q, x.b23, x.b31, x.b12, x.t0⟩ := by
  rw [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_0]; ext <;> ring

private lemma right_alpha0_eval (x : Clifford16) :
    x * alpha_0 = ⟨x.a0, x.p, x.e1, x.e2, x.e3, x.a1, x.a2, x.a3,
                   x.t1, x.t2, x.t3, -x.q, x.b23, x.b31, x.b12, -x.t0⟩ := by
  rw [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_0]; ext <;> ring

theorem restParity_G3Plus (x : Clifford16) (hx : IsG3Plus x) :
    restParity x = x := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  dsimp only [restParity]
  rw [alpha0_left_eval, right_alpha0_eval]
  ext <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> ring

theorem restParity_G3Minus (x : Clifford16) (hx : IsG3Minus x) :
    restParity x = -x := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  dsimp only [restParity]
  rw [alpha0_left_eval, right_alpha0_eval, c_neg_def]
  dsimp only [cliffNeg]
  ext <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> ring

theorem G3Plus_dag_eq_rev (x : Clifford16) (hx : IsG3Plus x) :
    dag x = cliffRev x := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  dsimp only [dag, cliffRev]
  ext <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> ring

theorem even_splits_G3Plus_G3Minus (x : Clifford16) (hx : IsEvenClifford16 x) :
    ∃ xp xm : Clifford16, IsG3Plus xp ∧ IsG3Minus xm ∧ x = xp + xm := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨⟨x.p, 0, 0, 0, 0, 0, 0, 0, x.b23, x.b31, x.b12, 0, 0, 0, 0, 0⟩,
          ⟨0, 0, 0, 0, 0, x.e1, x.e2, x.e3, 0, 0, 0, 0, 0, 0, 0, x.q⟩,
          ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [c_add_def]; dsimp only [cliffAdd]
    ext <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7] <;> ring

theorem G3Plus_mul_closed (x y : Clifford16) (hx : IsG3Plus x) (hy : IsG3Plus y) :
    IsG3Plus (x * y) := by
  rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11⟩
  rcases hy with ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11⟩
  change IsG3Plus (cliffMul x y)
  dsimp only [IsG3Plus, cliffMul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11,
                hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11]; ring)

theorem G3Plus_right_alpha21_closed (x : Clifford16) (hx : IsG3Plus x) :
    IsG3Plus (x * alpha_21) := by
  apply G3Plus_mul_closed x alpha_21 hx
  dsimp only [IsG3Plus, alpha_21]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem alpha_i0_swaps_G3Plus_G3Minus (x y : Clifford16) (hx : IsG3Plus x) (hy : IsG3Minus y) :
    (IsG3Minus (alpha_10 * x) ∧ IsG3Minus (alpha_20 * x) ∧ IsG3Minus (alpha_30 * x)) ∧
    (IsG3Plus (alpha_10 * y) ∧ IsG3Plus (alpha_20 * y) ∧ IsG3Plus (alpha_30 * y)) := by
  rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11⟩
  rcases hy with ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (rw [c_mul_def]
     dsimp only [IsG3Minus, IsG3Plus, cliffMul, mkG16, alpha_10, alpha_20, alpha_30]
     refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
       (simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11,
                   hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11]; ring))

/-- Canonical bijection `ℂ¹ ↔ G_{2,spin}^+`: `u + i v ↦ u α_P + v α_{21}`. -/
def schrodingerToG2Spin (u v : ℝ) : Clifford16 :=
  u • alpha_P + v • alpha_21

/-- Canonical bijection `ℂ² ↔ G_3^+`: `(x₁ + i y₁, x₂ + i y₂) ↦ (x₁ + y₁ α_{21}) + α_{31} (x₂ + y₂ α_{21})`. -/
def pauliSpinorToG3Plus (x1 y1 x2 y2 : ℝ) : Clifford16 :=
  (x1 • alpha_P + y1 • alpha_21) + alpha_31 * (x2 • alpha_P + y2 • alpha_21)

/-- Canonical bijection `ℂ⁴ ↔ G_even`: `(χ_A, χ_B) ↦ χ_A + χ_B α_{30}`. -/
def diracBispinorToGEven (x1 y1 x2 y2 x3 y3 x4 y4 : ℝ) : Clifford16 :=
  pauliSpinorToG3Plus x1 y1 x2 y2 + pauliSpinorToG3Plus x3 y3 x4 y4 * alpha_30

theorem pauliSpinorToG3Plus_eval (x1 y1 x2 y2 : ℝ) :
    pauliSpinorToG3Plus x1 y1 x2 y2 =
      ⟨x1, 0, 0, 0, 0, 0, 0, 0, -y2, x2, -y1, 0, 0, 0, 0, 0⟩ := by
  dsimp only [pauliSpinorToG3Plus]
  simp only [c_add_def, c_mul_def, c_smul_def]
  dsimp only [cliffAdd, cliffMul, cliffSmul, mkG16, alpha_P, alpha_21, alpha_31]
  ext <;> ring

theorem pauliSpinorToG3Plus_isG3Plus (x1 y1 x2 y2 : ℝ) :
    IsG3Plus (pauliSpinorToG3Plus x1 y1 x2 y2) := by
  rw [pauliSpinorToG3Plus_eval]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem diracBispinorToGEven_eval (x1 y1 x2 y2 x3 y3 x4 y4 : ℝ) :
    diracBispinorToGEven x1 y1 x2 y2 x3 y3 x4 y4 =
      ⟨x1, 0, 0, 0, 0, x4, y4, x3, -y2, x2, -y1, 0, 0, 0, 0, y3⟩ := by
  dsimp only [diracBispinorToGEven]
  rw [pauliSpinorToG3Plus_eval, pauliSpinorToG3Plus_eval]
  simp only [c_add_def, c_mul_def]
  dsimp only [cliffAdd, cliffMul, mkG16, alpha_30]
  ext <;> ring

/-- Theorem (Section 5.3.2 & App. A.3.1): Scalar `i` multiplication on `ℂ²` is
    identically right-multiplication by `α_{21}` on `G_3^+`. -/
theorem pauliSpinor_i_eq_right_alpha21 (x1 y1 x2 y2 : ℝ) :
    pauliSpinorToG3Plus x1 y1 x2 y2 * alpha_21 =
    pauliSpinorToG3Plus (-y1) x1 (-y2) x2 := by
  rw [pauliSpinorToG3Plus_eval, pauliSpinorToG3Plus_eval]
  simp only [c_mul_def]
  dsimp only [cliffMul, alpha_21]
  ext <;> ring

/-- Covariant Real Pauli Spin Operators `σ̂_k(χ_+) = α_{k0} χ_+ α_{30}` (Section 7.4.3 & App. A.3.1). -/
def realSigma1 (x : Clifford16) : Clifford16 := alpha_10 * x * alpha_30
def realSigma2 (x : Clifford16) : Clifford16 := alpha_20 * x * alpha_30
def realSigma3 (x : Clifford16) : Clifford16 := alpha_30 * x * alpha_30

private lemma realSigma1_G3Plus_eval (x : Clifford16) (hx : IsG3Plus x) :
    realSigma1 x = ⟨x.b31, 0, 0, 0, 0, 0, 0, 0, x.b12, x.p, x.b23, 0, 0, 0, 0, 0⟩ := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  dsimp only [realSigma1]
  simp only [c_mul_def]
  dsimp only [cliffMul, mkG16, alpha_10, alpha_30]
  ext <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> ring

private lemma realSigma2_G3Plus_eval (x : Clifford16) (hx : IsG3Plus x) :
    realSigma2 x = ⟨-x.b23, 0, 0, 0, 0, 0, 0, 0, -x.p, x.b12, x.b31, 0, 0, 0, 0, 0⟩ := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  dsimp only [realSigma2]
  simp only [c_mul_def]
  dsimp only [cliffMul, mkG16, alpha_20, alpha_30]
  ext <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> ring

private lemma realSigma3_G3Plus_eval (x : Clifford16) (hx : IsG3Plus x) :
    realSigma3 x = ⟨x.p, 0, 0, 0, 0, 0, 0, 0, -x.b23, -x.b31, x.b12, 0, 0, 0, 0, 0⟩ := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  dsimp only [realSigma3]
  simp only [c_mul_def]
  dsimp only [cliffMul, mkG16, alpha_30]
  ext <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> ring

private lemma realSigma_isG3Plus (x : Clifford16) (hx : IsG3Plus x) :
    IsG3Plus (realSigma1 x) ∧ IsG3Plus (realSigma2 x) ∧ IsG3Plus (realSigma3 x) := by
  rw [realSigma1_G3Plus_eval x hx, realSigma2_G3Plus_eval x hx, realSigma3_G3Plus_eval x hx]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Theorem (App. A.3.1 & B.5.1 — Triple Real Pauli Equivalence):
    On `G_3^+`, `α_{k0} x α_{30}`, `-α_k x α_3`, and `α_{ij} x α_{21}` are identical. -/
theorem realSigma_triple_equivalence (x : Clifford16) (hx : IsG3Plus x) :
    (realSigma1 x = -alpha_1 * x * alpha_3 ∧ realSigma1 x = alpha_23 * x * alpha_21) ∧
    (realSigma2 x = -alpha_2 * x * alpha_3 ∧ realSigma2 x = alpha_31 * x * alpha_21) ∧
    (realSigma3 x = -alpha_3 * x * alpha_3 ∧ realSigma3 x = alpha_12 * x * alpha_21) := by
  have h1 := realSigma1_G3Plus_eval x hx
  have h2 := realSigma2_G3Plus_eval x hx
  have h3 := realSigma3_G3Plus_eval x hx
  rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h1]; simp only [c_mul_def, c_neg_def]; dsimp only [cliffMul, cliffNeg, mkG16, alpha_1, alpha_3]
    ext <;> simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11] <;> ring
  · rw [h1]; simp only [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_23, alpha_21]
    ext <;> simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11] <;> ring
  · rw [h2]; simp only [c_mul_def, c_neg_def]; dsimp only [cliffMul, cliffNeg, mkG16, alpha_2, alpha_3]
    ext <;> simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11] <;> ring
  · rw [h2]; simp only [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_31, alpha_21]
    ext <;> simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11] <;> ring
  · rw [h3]; simp only [c_mul_def, c_neg_def]; dsimp only [cliffMul, cliffNeg, mkG16, alpha_3]
    ext <;> simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11] <;> ring
  · rw [h3]; simp only [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_12, alpha_21]
    ext <;> simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11] <;> ring

theorem realSigma_involutive (x : Clifford16) (hx : IsG3Plus x) :
    realSigma1 (realSigma1 x) = x ∧
    realSigma2 (realSigma2 x) = x ∧
    realSigma3 (realSigma3 x) = x := by
  have hs := realSigma_isG3Plus x hx
  rw [realSigma1_G3Plus_eval (realSigma1 x) hs.1, realSigma1_G3Plus_eval x hx,
      realSigma2_G3Plus_eval (realSigma2 x) hs.2.1, realSigma2_G3Plus_eval x hx,
      realSigma3_G3Plus_eval (realSigma3 x) hs.2.2, realSigma3_G3Plus_eval x hx]
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> ring)

private lemma realSigma_smul (r : ℝ) (x : Clifford16) :
    realSigma1 (r • x) = r • realSigma1 x ∧
    realSigma2 (r • x) = r • realSigma2 x ∧
    realSigma3 (r • x) = r • realSigma3 x := by
  dsimp only [realSigma1, realSigma2, realSigma3]
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [cliff_mul_smul_right', cliff_mul_smul_left'])

/-- Theorem (App. A.3.1): Real Pauli operators satisfy `[σ̂_a/2, σ̂_b/2](x) = ε_{abc} (σ̂_c(x)/2) · α_{21}`
    on `G_3^+` without complex matrices. -/
theorem realSigma_su2_commutator (x : Clifford16) (hx : IsG3Plus x) :
    ((1 / 2 : ℝ) • realSigma1 ((1 / 2 : ℝ) • realSigma2 x) -
     (1 / 2 : ℝ) • realSigma2 ((1 / 2 : ℝ) • realSigma1 x) =
       ((1 / 2 : ℝ) • realSigma3 x) * alpha_21) ∧
    ((1 / 2 : ℝ) • realSigma2 ((1 / 2 : ℝ) • realSigma3 x) -
     (1 / 2 : ℝ) • realSigma3 ((1 / 2 : ℝ) • realSigma2 x) =
       ((1 / 2 : ℝ) • realSigma1 x) * alpha_21) ∧
    ((1 / 2 : ℝ) • realSigma3 ((1 / 2 : ℝ) • realSigma1 x) -
     (1 / 2 : ℝ) • realSigma1 ((1 / 2 : ℝ) • realSigma3 x) =
       ((1 / 2 : ℝ) • realSigma2 x) * alpha_21) := by
  have hs := realSigma_isG3Plus x hx
  have hm1 := fun y => (realSigma_smul (1 / 2 : ℝ) y).1
  have hm2 := fun y => (realSigma_smul (1 / 2 : ℝ) y).2.1
  have hm3 := fun y => (realSigma_smul (1 / 2 : ℝ) y).2.2
  rw [hm1 (realSigma2 x), hm2 (realSigma1 x), hm2 (realSigma3 x),
      hm3 (realSigma2 x), hm3 (realSigma1 x), hm1 (realSigma3 x)]
  rw [realSigma1_G3Plus_eval (realSigma2 x) hs.2.1,
      realSigma2_G3Plus_eval (realSigma1 x) hs.1,
      realSigma2_G3Plus_eval (realSigma3 x) hs.2.2,
      realSigma3_G3Plus_eval (realSigma2 x) hs.2.1,
      realSigma3_G3Plus_eval (realSigma1 x) hs.1,
      realSigma1_G3Plus_eval (realSigma3 x) hs.2.2,
      realSigma1_G3Plus_eval x hx,
      realSigma2_G3Plus_eval x hx,
      realSigma3_G3Plus_eval x hx]
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [c_sub_def, c_mul_def, c_smul_def]
     dsimp only [cliffSub, cliffMul, cliffSmul, alpha_21]
     ext <;> ring)

theorem realSigma3_eigenstates :
    realSigma3 alpha_P = alpha_P ∧
    realSigma3 alpha_21 = alpha_21 ∧
    realSigma3 alpha_31 = -alpha_31 ∧
    realSigma3 (-alpha_23) = -(-alpha_23) := by
  dsimp only [realSigma3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [c_mul_def, c_neg_def]
     dsimp only [cliffMul, cliffNeg, mkG16, alpha_30, alpha_P, alpha_21, alpha_31, alpha_23]
     ext <;> norm_num)

/-- Theorem (App. A.3.2): Exact `ℂ⁴ ↔ G_even` equivalence for Dirac `γ⁰`, `γ^k`, and `γ⁵`. -/
theorem dirac_bispinor_gamma_equiv (x1 y1 x2 y2 x3 y3 x4 y4 : ℝ) :
    let chiA := pauliSpinorToG3Plus x1 y1 x2 y2
    let chiB := pauliSpinorToG3Plus x3 y3 x4 y4
    let psi  := diracBispinorToGEven x1 y1 x2 y2 x3 y3 x4 y4
    (restParity psi = chiA - chiB * alpha_30) ∧
    (-alpha_1 * psi * alpha_0 = realSigma1 chiB - realSigma1 chiA * alpha_30) ∧
    (-alpha_2 * psi * alpha_0 = realSigma2 chiB - realSigma2 chiA * alpha_30) ∧
    (-alpha_3 * psi * alpha_0 = realSigma3 chiB - realSigma3 chiA * alpha_30) ∧
    (realGamma5 psi = chiB + chiA * alpha_30) := by
  intro chiA chiB psi
  have hA := pauliSpinorToG3Plus_isG3Plus x1 y1 x2 y2
  have hB := pauliSpinorToG3Plus_isG3Plus x3 y3 x4 y4
  dsimp only [chiA, chiB, psi]
  rw [realSigma1_G3Plus_eval _ hB, realSigma1_G3Plus_eval _ hA,
      realSigma2_G3Plus_eval _ hB, realSigma2_G3Plus_eval _ hA,
      realSigma3_G3Plus_eval _ hB, realSigma3_G3Plus_eval _ hA,
      diracBispinorToGEven_eval, pauliSpinorToG3Plus_eval, pauliSpinorToG3Plus_eval]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [restParity]
    rw [alpha0_left_eval, right_alpha0_eval]
    simp only [c_sub_def, c_mul_def]
    dsimp only [cliffSub, cliffMul, mkG16, alpha_30]
    ext <;> ring
  · rw [right_alpha0_eval]
    simp only [c_sub_def, c_mul_def, c_neg_def]
    dsimp only [cliffSub, cliffMul, cliffNeg, mkG16, alpha_1, alpha_30]
    ext <;> ring
  · rw [right_alpha0_eval]
    simp only [c_sub_def, c_mul_def, c_neg_def]
    dsimp only [cliffSub, cliffMul, cliffNeg, mkG16, alpha_2, alpha_30]
    ext <;> ring
  · rw [right_alpha0_eval]
    simp only [c_sub_def, c_mul_def, c_neg_def]
    dsimp only [cliffSub, cliffMul, cliffNeg, mkG16, alpha_3, alpha_30]
    ext <;> ring
  · dsimp only [realGamma5]
    simp only [c_add_def, c_mul_def]
    dsimp only [cliffAdd, cliffMul, mkG16, alpha_30, alpha_0123, alpha_12]
    ext <;> ring

-- ============================================================================
-- SECTION 3: HESTENES POLAR ROTOR, BILINEAR COVARIANTS & REAL PHOTON F_L
-- ============================================================================

theorem cliffRev_mul (x y : Clifford16) :
    cliffRev (x * y) = cliffRev y * cliffRev x := by
  simp only [c_mul_def]; dsimp only [cliffRev, cliffMul]; ext <;> ring

private lemma cliffRev_smul (r : ℝ) (x : Clifford16) :
    cliffRev (r • x) = r • cliffRev x := by
  simp only [c_smul_def]; dsimp only [cliffRev, cliffSmul]; ext <;> ring

private lemma cliffRev_expAlpha0123 (th : ℝ) :
    cliffRev (expAlpha0123 th) = expAlpha0123 th := by
  dsimp only [expAlpha0123]
  simp only [c_add_def, c_smul_def]
  dsimp only [cliffRev, cliffAdd, cliffSmul, mkG16, alpha_P, alpha_0123]
  ext <;> ring

/-- Hestenes polar rotor spinor `ψ_real = √ρ_vot exp(α_{0123} β/2) R` (Section 5.2.3 & App. A.4). -/
def hestenesRotorSpinor (rho_sqrt beta : ℝ) (R : Clifford16) : Clifford16 :=
  rho_sqrt • (expAlpha0123 (beta / 2) * R)

/-- Relativistic Dirac vector probability current `J_Dirac = ψ_real α_0 ψ̃_real`. -/
def diracVectorCurrent (psi : Clifford16) : Clifford16 :=
  psi * alpha_0 * cliffRev psi

/-- Theorem (App. A.4): For `R R̃ = α_P`, `ψ_real ψ̃_real = ρ_vot exp(α_{0123} β)`. -/
theorem hestenes_scalar_pseudoscalar_invariant (rho_sqrt beta : ℝ) (R : Clifford16)
    (hR : R * cliffRev R = alpha_P) :
    let psi := hestenesRotorSpinor rho_sqrt beta R
    psi * cliffRev psi = (rho_sqrt^2) • expAlpha0123 beta := by
  dsimp only [hestenesRotorSpinor]
  rw [cliffRev_smul, cliffRev_mul, cliffRev_expAlpha0123,
      cliff_mul_smul_left', cliff_mul_smul_right', cliff_smul_smul']
  have h_mid : (expAlpha0123 (beta / 2) * R) * (cliffRev R * expAlpha0123 (beta / 2)) =
      expAlpha0123 beta := by
    rw [clifford16_mul_assoc, ← clifford16_mul_assoc R (cliffRev R) (expAlpha0123 (beta / 2)),
        hR, alpha_P_mul', expAlpha0123_add]
    congr 1; ring
  rw [h_mid]; congr 1; ring

theorem even_mul_odd_is_odd (x y : Clifford16)
    (hx : IsEvenClifford16 x) (hy : IsOddClifford16 y) :
    IsOddClifford16 (x * y) := by
  rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩
  rcases hy with ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩
  change IsOddClifford16 (cliffMul x y)
  dsimp only [IsOddClifford16, cliffMul]
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
             hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7,
             mul_zero, zero_mul, add_zero, zero_add,
             sub_zero, zero_sub, neg_zero, sub_self,
             and_self, and_true, true_and]

theorem odd_mul_even_is_odd (x y : Clifford16)
    (hx : IsOddClifford16 x) (hy : IsEvenClifford16 y) :
    IsOddClifford16 (x * y) := by
  rcases hx with ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩
  rcases hy with ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩
  change IsOddClifford16 (cliffMul x y)
  dsimp only [IsOddClifford16, cliffMul]
  simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
             hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7,
             mul_zero, zero_mul, add_zero, zero_add,
             sub_zero, zero_sub, neg_zero, sub_self,
             and_self, and_true, true_and]

private lemma expAlpha0123_mul_odd_cancel (th : ℝ) (v : Clifford16) (hv : IsOddClifford16 v) :
    expAlpha0123 th * v * expAlpha0123 th = v := by
  have h_anti := alpha0123_anticommutes_odd v hv
  have h_swap : expAlpha0123 th * v = v * expAlpha0123 (-th) := by
    dsimp only [expAlpha0123]
    rw [cliff_mul_add_right', cliff_mul_smul_left', cliff_mul_smul_left',
        alpha_P_mul', h_anti, cliff_mul_add_left', cliff_mul_smul_right',
        cliff_mul_smul_right', mul_alpha_P', Real.cos_neg, Real.sin_neg]
    simp only [c_add_def, c_smul_def, c_neg_def]
    dsimp only [cliffAdd, cliffSmul, cliffNeg]
    ext <;> ring
  rw [h_swap, clifford16_mul_assoc, expAlpha0123_add, neg_add_cancel]
  have h_zero : expAlpha0123 0 = alpha_P := by
    dsimp only [expAlpha0123]
    rw [Real.cos_zero, Real.sin_zero]
    simp only [c_add_def, c_smul_def]
    dsimp only [cliffAdd, cliffSmul, mkG16, alpha_P, alpha_0123]
    ext <;> norm_num
  rw [h_zero, mul_alpha_P']

/-- Theorem (App. A.4): The chiral Yvon–Takabayashi angle `β` cancels identically from the
    Dirac vector current `J_Dirac = ρ_vot R α_0 R̃`. -/
theorem hestenes_dirac_current_beta_independent (rho_sqrt beta : ℝ) (R : Clifford16)
    (hR_even : IsEvenClifford16 R) :
    diracVectorCurrent (hestenesRotorSpinor rho_sqrt beta R) =
    (rho_sqrt^2) • (R * alpha_0 * cliffRev R) := by
  have h_a0_odd : IsOddClifford16 alpha_0 := by
    unfold IsOddClifford16 alpha_0 mkG16; norm_num
  have h_Rrev_even : IsEvenClifford16 (cliffRev R) := by
    rcases hR_even with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only [IsEvenClifford16, cliffRev]
    refine ⟨h0, h1, h2, h3, ?_, ?_, ?_, ?_⟩ <;> linarith
  have h_v_odd : IsOddClifford16 (R * alpha_0 * cliffRev R) :=
    odd_mul_even_is_odd (R * alpha_0) (cliffRev R)
      (even_mul_odd_is_odd R alpha_0 hR_even h_a0_odd) h_Rrev_even
  dsimp only [diracVectorCurrent, hestenesRotorSpinor]
  rw [cliffRev_smul, cliffRev_mul, cliffRev_expAlpha0123,
      cliff_mul_smul_left', cliff_mul_smul_left', cliff_mul_smul_right', cliff_smul_smul']
  have h_assoc' :
      ((expAlpha0123 (beta / 2) * R) * alpha_0) * (cliffRev R * expAlpha0123 (beta / 2)) =
      (expAlpha0123 (beta / 2) * (R * alpha_0 * cliffRev R)) * expAlpha0123 (beta / 2) := by
    rw [← clifford16_mul_assoc ((expAlpha0123 (beta / 2) * R) * alpha_0) (cliffRev R) (expAlpha0123 (beta / 2)),
        clifford16_mul_assoc (expAlpha0123 (beta / 2) * R) alpha_0 (cliffRev R),
        clifford16_mul_assoc (expAlpha0123 (beta / 2)) R (alpha_0 * cliffRev R),
        ← clifford16_mul_assoc R alpha_0 (cliffRev R)]
  rw [h_assoc', expAlpha0123_mul_odd_cancel (beta / 2) (R * alpha_0 * cliffRev R) h_v_odd]
  congr 1; ring

/-- Theorem (App. A.4): On `G_3^+`, `χ_+ χ_+†` collapses purely to positive-definite Grade-0
    Born/*vot* density `(x_p² + x_23² + x_31² + x_12²) α_P ≥ 0`. -/
theorem G3Plus_born_vot_norm_nonneg (x : Clifford16) (hx : IsG3Plus x) :
    x * dag x = (x.p^2 + x.b23^2 + x.b31^2 + x.b12^2) • alpha_P ∧
    0 ≤ (x * dag x).p := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have h_eq : x * dag x = (x.p^2 + x.b23^2 + x.b31^2 + x.b12^2) • alpha_P := by
    simp only [c_mul_def, c_smul_def]
    dsimp only [cliffMul, cliffSmul, dag, mkG16, alpha_P]
    ext <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> ring
  refine ⟨h_eq, ?_⟩
  rw [h_eq]
  dsimp only [cliffSmul, mkG16, alpha_P]
  change 0 ≤ (x.p^2 + x.b23^2 + x.b31^2 + x.b12^2) * 1
  positivity

/-- Doppler-boosted real circularly polarized photon waveform `F_L` (Section 7.2.2). -/
def realPhotonFL (F0 R_boost theta : ℝ) : Clifford16 :=
  ((F0 * R_boost) • (alpha_10 + alpha_31)) * expAlpha0123 (-theta)

theorem realPhotonFL_trigonometric_expansion (F0 R_boost theta : ℝ) :
    realPhotonFL F0 R_boost theta =
      (F0 * R_boost) • (Real.cos theta • (alpha_10 + alpha_31) +
        Real.sin theta • (alpha_23 - alpha_20)) := by
  dsimp only [realPhotonFL, expAlpha0123]
  rw [Real.cos_neg, Real.sin_neg]
  simp only [c_mul_def, c_add_def, c_sub_def, c_smul_def]
  dsimp only [cliffMul, cliffAdd, cliffSub, cliffSmul, mkG16,
    alpha_10, alpha_31, alpha_23, alpha_20, alpha_P, alpha_0123]
  ext <;> ring

theorem realPhotonFL_massless_P_Q_zero (F0 R_boost theta : ℝ) :
    (realPhotonFL F0 R_boost theta).p = 0 ∧
    (realPhotonFL F0 R_boost theta).q = 0 := by
  rw [realPhotonFL_trigonometric_expansion]
  simp only [c_add_def, c_sub_def, c_smul_def]
  dsimp only [cliffAdd, cliffSub, cliffSmul, mkG16, alpha_10, alpha_31, alpha_23, alpha_20]
  constructor <;> ring

/-- Theorem (Section 7.2.3): With `θ = k' z + ω' t` and `ω' = k'`, the real photon
    `F_L` satisfies `D_4 F_L = 0` identically. -/
theorem realPhotonFL_solves_D4_incomingZ (F1 k theta : ℝ) :
    let d0 := (k * F1) • (-Real.sin theta • (alpha_10 + alpha_31) +
        Real.cos theta • (alpha_23 - alpha_20))
    let d3 := (k * F1) • (-Real.sin theta • (alpha_10 + alpha_31) +
        Real.cos theta • (alpha_23 - alpha_20))
    applyD4 d0 cliffZero cliffZero d3 = 0 := by
  intro d0 d3
  rw [applyD4_eval'']
  dsimp only [d0, d3]
  simp only [c_add_def, c_sub_def, c_smul_def, c_zero_def]
  dsimp only [cliffAdd, cliffSub, cliffSmul, cliffZero, mkG16,
    alpha_10, alpha_31, alpha_23, alpha_20]
  ext <;> ring

-- ============================================================================
-- SECTION 4: EXACT REAL DIRAC–HESTENES → PAULI (g=2) → SCHRÖDINGER REDUCTION
-- ============================================================================

private lemma a0_mul_a0_left (z : Clifford16) : alpha_0 * (alpha_0 * z) = z := by
  have h : alpha_0 * alpha_0 = alpha_P := by
    simp only [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_0, alpha_P]; ext <;> norm_num
  rw [← clifford16_mul_assoc, h, alpha_P_mul']

private lemma a0_mul_a1_left (z : Clifford16) : alpha_0 * (alpha_1 * z) = -(alpha_10 * z) := by
  have h : alpha_0 * alpha_1 = -alpha_10 := by
    simp only [c_mul_def, c_neg_def]; dsimp only [cliffMul, cliffNeg, mkG16, alpha_0, alpha_1, alpha_10]
    ext <;> norm_num
  rw [← clifford16_mul_assoc, h, cliff_neg_mul']

private lemma a0_mul_a2_left (z : Clifford16) : alpha_0 * (alpha_2 * z) = -(alpha_20 * z) := by
  have h : alpha_0 * alpha_2 = -alpha_20 := by
    simp only [c_mul_def, c_neg_def]; dsimp only [cliffMul, cliffNeg, mkG16, alpha_0, alpha_2, alpha_20]
    ext <;> norm_num
  rw [← clifford16_mul_assoc, h, cliff_neg_mul']

private lemma a0_mul_a3_left (z : Clifford16) : alpha_0 * (alpha_3 * z) = -(alpha_30 * z) := by
  have h : alpha_0 * alpha_3 = -alpha_30 := by
    simp only [c_mul_def, c_neg_def]; dsimp only [cliffMul, cliffNeg, mkG16, alpha_0, alpha_3, alpha_30]
    ext <;> norm_num
  rw [← clifford16_mul_assoc, h, cliff_neg_mul']

/-- Theorem (App. C.1.1 — Rest-Frame Left `α_0` Projection). -/
theorem dirac_left_alpha0_split
    (hbar c m_e q phi A1 A2 A3 : ℝ)
    (psi dt_psi d1_psi d2_psi d3_psi : Clifford16) :
    alpha_0 * (
      (hbar / c) • (alpha_0 * dt_psi * alpha_21) -
      hbar • (alpha_1 * d1_psi * alpha_21 + alpha_2 * d2_psi * alpha_21 +
              alpha_3 * d3_psi * alpha_21) -
      (m_e * c) • (psi * alpha_0) -
      q • ((phi / c) • (alpha_0 * psi) + A1 • (alpha_1 * psi) +
           A2 • (alpha_2 * psi) + A3 • (alpha_3 * psi))) =
      (hbar / c) • (dt_psi * alpha_21) +
      alpha_10 * (hbar • (d1_psi * alpha_21) + (q * A1) • psi) +
      alpha_20 * (hbar • (d2_psi * alpha_21) + (q * A2) • psi) +
      alpha_30 * (hbar • (d3_psi * alpha_21) + (q * A3) • psi) -
      (m_e * c) • (alpha_0 * psi * alpha_0) -
      (q * phi / c) • psi := by
  simp only [cliff_mul_sub_left', cliff_mul_add_left', cliff_mul_smul_right']
  rw [clifford16_mul_assoc alpha_0 dt_psi alpha_21,
      clifford16_mul_assoc alpha_1 d1_psi alpha_21,
      clifford16_mul_assoc alpha_2 d2_psi alpha_21,
      clifford16_mul_assoc alpha_3 d3_psi alpha_21,
      a0_mul_a0_left, a0_mul_a1_left, a0_mul_a2_left, a0_mul_a3_left,
      a0_mul_a0_left, a0_mul_a1_left, a0_mul_a2_left, a0_mul_a3_left,
      ← clifford16_mul_assoc alpha_0 psi alpha_0]
  simp only [c_add_def, c_sub_def, c_smul_def, c_neg_def]
  dsimp only [cliffAdd, cliffSub, cliffSmul, cliffNeg]
  ext <;> ring

set_option maxHeartbeats 400000 in
/-- Theorem (App. C.1.3 — Real Zitterbewegung Carrier Cancellation). -/
theorem zitterbewegung_carrier_cancellation
    (hbar c m_e t : ℝ) (hc : c ≠ 0) (hh : hbar ≠ 0)
    (chi_p dt_chi_p chi_m dt_chi_m : Clifford16) :
    let C := expAlpha21 (-(m_e * c^2 * t / hbar))
    let dt_Phi_p := (dt_chi_p - (m_e * c^2 / hbar) • (chi_p * alpha_21)) * C
    let dt_Phi_m := (dt_chi_m - (m_e * c^2 / hbar) • (chi_m * alpha_21)) * C
    ((hbar / c) • (dt_Phi_p * alpha_21) - (m_e * c) • (chi_p * C) =
      ((hbar / c) • (dt_chi_p * alpha_21)) * C) ∧
    ((hbar / c) • (dt_Phi_m * alpha_21) + (m_e * c) • (chi_m * C) =
      ((hbar / c) • (dt_chi_m * alpha_21) + (2 * m_e * c) • chi_m) * C) := by
  intro C dt_Phi_p dt_Phi_m
  have h_comm : C * alpha_21 = alpha_21 * C := expAlpha21_comm_alpha21 _
  have h_dtp : dt_Phi_p * alpha_21 =
      (dt_chi_p * alpha_21 + (m_e * c^2 / hbar) • chi_p) * C := by
    dsimp only [dt_Phi_p]
    rw [clifford16_mul_assoc, h_comm, ← clifford16_mul_assoc,
        cliff_mul_sub_right', cliff_mul_smul_left']
    have hsq : (chi_p * alpha_21) * alpha_21 = -chi_p := rightAction21_sq chi_p
    rw [hsq]
    congr 1
    simp only [c_sub_def, c_add_def, c_smul_def, c_neg_def]
    dsimp only [cliffSub, cliffAdd, cliffSmul, cliffNeg]
    ext <;> ring
  have h_dtm : dt_Phi_m * alpha_21 =
      (dt_chi_m * alpha_21 + (m_e * c^2 / hbar) • chi_m) * C := by
    dsimp only [dt_Phi_m]
    rw [clifford16_mul_assoc, h_comm, ← clifford16_mul_assoc,
        cliff_mul_sub_right', cliff_mul_smul_left']
    have hsq : (chi_m * alpha_21) * alpha_21 = -chi_m := rightAction21_sq chi_m
    rw [hsq]
    congr 1
    simp only [c_sub_def, c_add_def, c_smul_def, c_neg_def]
    dsimp only [cliffSub, cliffAdd, cliffSmul, cliffNeg]
    ext <;> ring
  have h_cancel_p : (hbar / c) • (dt_chi_p * alpha_21 + (m_e * c^2 / hbar) • chi_p) - (m_e * c) • chi_p =
      (hbar / c) • (dt_chi_p * alpha_21) := by
    simp only [c_add_def, c_sub_def, c_smul_def]
    dsimp only [cliffAdd, cliffSub, cliffSmul]
    ext <;> (field_simp [hc, hh]; ring)
  have h_cancel_m : (hbar / c) • (dt_chi_m * alpha_21 + (m_e * c^2 / hbar) • chi_m) + (m_e * c) • chi_m =
      (hbar / c) • (dt_chi_m * alpha_21) + (2 * m_e * c) • chi_m := by
    simp only [c_add_def, c_smul_def]
    dsimp only [cliffAdd, cliffSmul]
    ext <;> (field_simp [hc, hh]; ring)
  have h_smul_C : ∀ (r : ℝ) (x : Clifford16), r • (x * C) = (r • x) * C := by
    intro r x; exact (cliff_mul_smul_left' r x C).symm
  refine ⟨?_, ?_⟩
  · rw [h_dtp, h_smul_C, h_smul_C, ← cliff_mul_sub_right', h_cancel_p]
  · rw [h_dtm, h_smul_C, h_smul_C, ← cliff_mul_add_right', h_cancel_m]

private lemma a10_mul_a10' : alpha_10 * alpha_10 = alpha_P := by
  simp only [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_10, alpha_P]; ext <;> norm_num

private lemma a20_mul_a20' : alpha_20 * alpha_20 = alpha_P := by
  simp only [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_20, alpha_P]; ext <;> norm_num

private lemma a30_mul_a30' : alpha_30 * alpha_30 = alpha_P := by
  simp only [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_30, alpha_P]; ext <;> norm_num

private lemma a10_mul_a20' : alpha_10 * alpha_20 = -alpha_12 := by
  simp only [c_mul_def, c_neg_def]
  dsimp only [cliffMul, cliffNeg, mkG16, alpha_10, alpha_20, alpha_12]
  ext <;> norm_num

private lemma a20_mul_a10' : alpha_20 * alpha_10 = alpha_12 := by
  simp only [c_mul_def]
  dsimp only [cliffMul, mkG16, alpha_20, alpha_10, alpha_12]
  ext <;> norm_num

private lemma a20_mul_a30' : alpha_20 * alpha_30 = -alpha_23 := by
  simp only [c_mul_def, c_neg_def]
  dsimp only [cliffMul, cliffNeg, mkG16, alpha_20, alpha_30, alpha_23]
  ext <;> norm_num

private lemma a30_mul_a20' : alpha_30 * alpha_20 = alpha_23 := by
  simp only [c_mul_def]
  dsimp only [cliffMul, mkG16, alpha_30, alpha_20, alpha_23]
  ext <;> norm_num

private lemma a30_mul_a10' : alpha_30 * alpha_10 = -alpha_31 := by
  simp only [c_mul_def, c_neg_def]
  dsimp only [cliffMul, cliffNeg, mkG16, alpha_30, alpha_10, alpha_31]
  ext <;> norm_num

private lemma a10_mul_a30' : alpha_10 * alpha_30 = alpha_31 := by
  simp only [c_mul_def]
  dsimp only [cliffMul, mkG16, alpha_10, alpha_30, alpha_31]
  ext <;> norm_num

/-- Theorem (App. C.1.4 — Emergence of Exact `g = 2` Spin Magnetic Coupling). -/
theorem pauli_g2_magnetic_coupling_identity
    (q hbar B1 B2 B3 : ℝ) (chi P11 P22 P33 P12 P21 P23 P32 P31 P13 : Clifford16)
    (hchi : IsG3Plus chi)
    (h12 : P12 - P21 = (q * hbar * B3) • (chi * alpha_21))
    (h23 : P23 - P32 = (q * hbar * B1) • (chi * alpha_21))
    (h31 : P31 - P13 = (q * hbar * B2) • (chi * alpha_21)) :
    (alpha_10 * (alpha_10 * P11) + alpha_20 * (alpha_20 * P22) + alpha_30 * (alpha_30 * P33)) +
    (alpha_10 * (alpha_20 * P12) + alpha_20 * (alpha_10 * P21)) +
    (alpha_20 * (alpha_30 * P23) + alpha_30 * (alpha_20 * P32)) +
    (alpha_30 * (alpha_10 * P31) + alpha_10 * (alpha_30 * P13)) =
      (P11 + P22 + P33) -
      (q * hbar) • (B1 • realSigma1 chi + B2 • realSigma2 chi + B3 • realSigma3 chi) := by
  have h_sig := realSigma_triple_equivalence chi hchi
  rw [h_sig.1.2, h_sig.2.1.2, h_sig.2.2.2]
  have ha10 : ∀ Z : Clifford16, alpha_10 * (alpha_10 * Z) = Z := by
    intro Z; rw [← clifford16_mul_assoc, a10_mul_a10', alpha_P_mul']
  have ha20 : ∀ Z : Clifford16, alpha_20 * (alpha_20 * Z) = Z := by
    intro Z; rw [← clifford16_mul_assoc, a20_mul_a20', alpha_P_mul']
  have ha30 : ∀ Z : Clifford16, alpha_30 * (alpha_30 * Z) = Z := by
    intro Z; rw [← clifford16_mul_assoc, a30_mul_a30', alpha_P_mul']
  have h_pair12 : alpha_10 * (alpha_20 * P12) + alpha_20 * (alpha_10 * P21) =
      -alpha_12 * (P12 - P21) := by
    rw [← clifford16_mul_assoc alpha_10 alpha_20 P12,
        ← clifford16_mul_assoc alpha_20 alpha_10 P21,
        a10_mul_a20', a20_mul_a10',
        cliff_mul_sub_left', cliff_neg_mul' alpha_12 P12, cliff_neg_mul' alpha_12 P21]
    simp only [c_add_def, c_sub_def, c_neg_def]
    dsimp only [cliffAdd, cliffSub, cliffNeg]
    ext <;> ring
  have h_pair23 : alpha_20 * (alpha_30 * P23) + alpha_30 * (alpha_20 * P32) =
      -alpha_23 * (P23 - P32) := by
    rw [← clifford16_mul_assoc alpha_20 alpha_30 P23,
        ← clifford16_mul_assoc alpha_30 alpha_20 P32,
        a20_mul_a30', a30_mul_a20',
        cliff_mul_sub_left', cliff_neg_mul' alpha_23 P23, cliff_neg_mul' alpha_23 P32]
    simp only [c_add_def, c_sub_def, c_neg_def]
    dsimp only [cliffAdd, cliffSub, cliffNeg]
    ext <;> ring
  have h_pair31 : alpha_30 * (alpha_10 * P31) + alpha_10 * (alpha_30 * P13) =
      -alpha_31 * (P31 - P13) := by
    rw [← clifford16_mul_assoc alpha_30 alpha_10 P31,
        ← clifford16_mul_assoc alpha_10 alpha_30 P13,
        a30_mul_a10', a10_mul_a30',
        cliff_mul_sub_left', cliff_neg_mul' alpha_31 P31, cliff_neg_mul' alpha_31 P13]
    simp only [c_add_def, c_sub_def, c_neg_def]
    dsimp only [cliffAdd, cliffSub, cliffNeg]
    ext <;> ring
  rw [ha10, ha20, ha30, h_pair12, h_pair23, h_pair31, h12, h23, h31,
      cliff_mul_smul_right', cliff_mul_smul_right', cliff_mul_smul_right',
      cliff_neg_mul', cliff_neg_mul', cliff_neg_mul',
      ← clifford16_mul_assoc alpha_12 chi alpha_21,
      ← clifford16_mul_assoc alpha_23 chi alpha_21,
      ← clifford16_mul_assoc alpha_31 chi alpha_21]
  simp only [c_add_def, c_sub_def, c_smul_def, c_neg_def]
  dsimp only [cliffAdd, cliffSub, cliffSmul, cliffNeg]
  ext <;> ring

/-- Theorem (Section 7.4.4 — Real Schrödinger Free Plane-Wave Dispersion). -/
theorem schrodinger_free_plane_wave_dispersion
    (hbar m_e k_sq omega theta : ℝ) (chi0 : Clifford16)
    (hm : m_e ≠ 0) (h_disp : hbar * omega = hbar^2 * k_sq / (2 * m_e)) :
    let chi := chi0 * expAlpha21 theta
    let dt_chi := -omega • (chi * alpha_21)
    let lap_chi := -k_sq • chi
    hbar • (dt_chi * alpha_21) = -(hbar^2 / (2 * m_e)) • lap_chi := by
  intro chi dt_chi lap_chi
  have h_lhs : hbar • (dt_chi * alpha_21) = (hbar * omega) • chi := by
    dsimp only [dt_chi]
    rw [cliff_mul_smul_left']
    have hsq : (chi * alpha_21) * alpha_21 = -chi := rightAction21_sq chi
    rw [hsq]
    simp only [c_smul_def, c_neg_def]
    dsimp only [cliffSmul, cliffNeg]
    ext <;> ring
  have h_rhs : -(hbar^2 / (2 * m_e)) • lap_chi = (hbar^2 * k_sq / (2 * m_e)) • chi := by
    dsimp only [lap_chi]
    simp only [c_smul_def, c_neg_def]
    dsimp only [cliffSmul, cliffNeg]
    ext <;> ring
  rw [h_lhs, h_rhs, h_disp]

-- ============================================================================
-- SECTION 5: REAL CANONICAL KINEMATICS, EHRENFEST, & MADELUNG HYDRODYNAMICS
-- ============================================================================

/-- Real spatial momentum operator `p̂_real(χ_+) = -ħ (∇χ_+) α_{21}` (Section 7.5.1). -/
def realMomentumOp (hbar : ℝ) (d_chi : Clifford16) : Clifford16 :=
  -hbar • (d_chi * alpha_21)

theorem real_canonical_commutator_identity
    (hbar x_j delta_jk : ℝ) (chi dk_chi : Clifford16) :
    x_j • realMomentumOp hbar dk_chi -
      realMomentumOp hbar (delta_jk • chi + x_j • dk_chi) =
    (hbar * delta_jk) • (chi * alpha_21) := by
  dsimp only [realMomentumOp]
  simp only [c_add_def, c_sub_def, c_mul_def, c_smul_def]
  dsimp only [cliffAdd, cliffSub, cliffMul, cliffSmul, mkG16, alpha_21]
  ext <;> ring

theorem real_momentum_squared_identity (hbar : ℝ) (d2_chi : Clifford16) :
    realMomentumOp hbar (realMomentumOp hbar d2_chi) = -(hbar^2) • d2_chi := by
  dsimp only [realMomentumOp]
  rw [cliff_mul_smul_left', cliff_smul_smul']
  have hsq : (d2_chi * alpha_21) * alpha_21 = -d2_chi := rightAction21_sq d2_chi
  rw [hsq]
  simp only [c_smul_def, c_neg_def]
  dsimp only [cliffSmul, cliffNeg]
  ext <;> ring

/-- Theorem (App. C.2.2 — Real Ehrenfest Norm Balance). -/
theorem real_ehrenfest_norm_integrand_trace_cancel
    (hbar V : ℝ) (chi H_chi : Clifford16) :
    let dt_chi := -(1 / hbar) • (H_chi * alpha_21)
    ((dag chi * dt_chi + dag dt_chi * chi).p =
      (1 / hbar) * ((dag H_chi * chi - dag chi * H_chi) * alpha_21).p) ∧
    (H_chi = V • chi → (dag chi * dt_chi + dag dt_chi * chi).p = 0) := by
  dsimp only
  constructor
  · have h_cyc : (alpha_21 * dag H_chi * chi).p = ((dag H_chi * chi) * alpha_21).p := by
      rw [clifford16_mul_assoc alpha_21 (dag H_chi) chi, cliffMul_p_comm]
    simp only [c_add_def, c_sub_def, c_mul_def, c_smul_def]
    dsimp only [cliffAdd, cliffSub, cliffMul, cliffSmul, dag, mkG16, alpha_21]
    ring
  · intro hV; rw [hV]
    simp only [c_add_def, c_mul_def, c_smul_def]
    dsimp only [cliffAdd, cliffMul, cliffSmul, dag, mkG16, alpha_21]
    ring

private lemma g2_mul_alpha21 (a b : ℝ) :
    (a • alpha_P + b • alpha_21) * alpha_21 = (-b) • alpha_P + a • alpha_21 := by
  simp only [c_add_def, c_mul_def, c_smul_def]
  dsimp only [cliffAdd, cliffMul, cliffSmul, mkG16, alpha_P, alpha_21]
  ext <;> ring

/-- Theorem (App. C.2.3 — Real Madelung Polar Grade Separation). -/
theorem madelung_polar_grade_separation
    (s dt_s d2s S dt_S d2S dS_sq ds_dot_dS V m_e hbar : ℝ)
    (hs : s ≠ 0) (hm : m_e ≠ 0) (hh : hbar ≠ 0) :
    let E := expAlpha21 (S / hbar)
    let dt_chi := (dt_s • alpha_P + (s * dt_S / hbar) • alpha_21) * E
    let lap_chi := ((d2s - s * dS_sq / hbar^2) • alpha_P +
        (s * d2S / hbar + 2 * ds_dot_dS / hbar) • alpha_21) * E
    (hbar • (dt_chi * alpha_21) = -(hbar^2 / (2 * m_e)) • lap_chi + V • (s • E)) ↔
      (2 * s * dt_s + (s^2 * d2S + 2 * s * ds_dot_dS) / m_e = 0 ∧
       dt_S + dS_sq / (2 * m_e) + V - (hbar^2 / (2 * m_e)) * (d2s / s) = 0) := by
  intro E dt_chi lap_chi
  have h_E_inv : E * expAlpha21 (-(S / hbar)) = alpha_P := by
    dsimp only [E]
    rw [expAlpha21_add, add_neg_cancel, expAlpha21_zero]
  have h_lhs_pref : hbar • (dt_chi * alpha_21) =
      ((-s * dt_S) • alpha_P + (hbar * dt_s) • alpha_21) * E := by
    dsimp only [dt_chi]
    rw [clifford16_mul_assoc, expAlpha21_comm_alpha21, ← clifford16_mul_assoc,
        g2_mul_alpha21, ← cliff_mul_smul_left']
    congr 1
    simp only [c_add_def, c_smul_def]
    dsimp only [cliffAdd, cliffSmul, mkG16, alpha_P, alpha_21]
    ext <;> (field_simp [hh] <;> ring)
  have h_rhs_pref : -(hbar^2 / (2 * m_e)) • lap_chi + V • (s • E) =
      ((-(hbar^2 / (2 * m_e)) * (d2s - s * dS_sq / hbar^2) + V * s) • alpha_P +
       (-(hbar^2 / (2 * m_e)) * (s * d2S / hbar + 2 * ds_dot_dS / hbar)) • alpha_21) * E := by
    dsimp only [lap_chi]
    have hsE : s • E = (s • alpha_P + (0 : ℝ) • alpha_21) * E := by
      rw [cliff_mul_add_right', cliff_mul_smul_left', cliff_mul_smul_left', alpha_P_mul']
      simp only [c_add_def, c_smul_def]
      dsimp only [cliffAdd, cliffSmul]
      ext <;> ring
    rw [hsE, ← cliff_mul_smul_left', ← cliff_mul_smul_left' V, ← cliff_mul_add_right']
    congr 1
    simp only [c_add_def, c_smul_def]
    dsimp only [cliffAdd, cliffSmul, mkG16, alpha_P, alpha_21]
    ext <;> ring
  rw [h_lhs_pref, h_rhs_pref]
  constructor
  · intro h_eq
    have h_cancel : ((-s * dt_S) • alpha_P + (hbar * dt_s) • alpha_21) =
        ((-(hbar^2 / (2 * m_e)) * (d2s - s * dS_sq / hbar^2) + V * s) • alpha_P +
         (-(hbar^2 / (2 * m_e)) * (s * d2S / hbar + 2 * ds_dot_dS / hbar)) • alpha_21) := by
      have h_mul := congrArg (fun z => z * expAlpha21 (-(S / hbar))) h_eq
      rw [clifford16_mul_assoc, clifford16_mul_assoc, h_E_inv, mul_alpha_P', mul_alpha_P'] at h_mul
      exact h_mul
    have hp := congrArg Clifford16.p h_cancel
    have hb12 := congrArg Clifford16.b12 h_cancel
    simp only [c_add_def, c_smul_def, cliffAdd, cliffSmul, mkG16, alpha_P, alpha_21] at hp
    simp only [c_add_def, c_smul_def, cliffAdd, cliffSmul, mkG16, alpha_P, alpha_21] at hb12
    constructor
    · have hb_eq : hbar * dt_s = -(hbar^2 / (2 * m_e)) * (s * d2S / hbar + 2 * ds_dot_dS / hbar) := by
        linarith [hb12]
      calc 2 * s * dt_s + (s^2 * d2S + 2 * s * ds_dot_dS) / m_e
        _ = (2 * s / hbar) * (hbar * dt_s) + (s^2 * d2S + 2 * s * ds_dot_dS) / m_e := by
            congr 1; field_simp [hh]
        _ = (2 * s / hbar) * (-(hbar^2 / (2 * m_e)) * (s * d2S / hbar + 2 * ds_dot_dS / hbar)) +
              (s^2 * d2S + 2 * s * ds_dot_dS) / m_e := by rw [hb_eq]
        _ = 0 := by field_simp [hh, hm]; ring
    · have hp_eq : -s * dt_S = -(hbar^2 / (2 * m_e)) * (d2s - s * dS_sq / hbar^2) + V * s := by
        linarith [hp]
      calc dt_S + dS_sq / (2 * m_e) + V - (hbar^2 / (2 * m_e)) * (d2s / s)
        _ = (-s * dt_S) / (-s) + dS_sq / (2 * m_e) + V - (hbar^2 / (2 * m_e)) * (d2s / s) := by
            congr 1; field_simp [hs]
        _ = (-(hbar^2 / (2 * m_e)) * (d2s - s * dS_sq / hbar^2) + V * s) / (-s) +
              dS_sq / (2 * m_e) + V - (hbar^2 / (2 * m_e)) * (d2s / s) := by rw [hp_eq]
        _ = 0 := by field_simp [hs, hm, hh]; ring
  · rintro ⟨h_cont, h_qhj⟩
    have hp : -s * dt_S = -(hbar^2 / (2 * m_e)) * (d2s - s * dS_sq / hbar^2) + V * s := by
      calc -s * dt_S
        _ = -s * (dt_S + dS_sq / (2 * m_e) + V - (hbar^2 / (2 * m_e)) * (d2s / s)) +
              (-(hbar^2 / (2 * m_e)) * (d2s - s * dS_sq / hbar^2) + V * s) := by
            field_simp [hs, hm, hh]; ring
        _ = -s * 0 + (-(hbar^2 / (2 * m_e)) * (d2s - s * dS_sq / hbar^2) + V * s) := by rw [h_qhj]
        _ = -(hbar^2 / (2 * m_e)) * (d2s - s * dS_sq / hbar^2) + V * s := by ring
    have hb : hbar * dt_s = -(hbar^2 / (2 * m_e)) * (s * d2S / hbar + 2 * ds_dot_dS / hbar) := by
      calc hbar * dt_s
        _ = (hbar / (2 * s)) * (2 * s * dt_s + (s^2 * d2S + 2 * s * ds_dot_dS) / m_e) +
              (-(hbar^2 / (2 * m_e)) * (s * d2S / hbar + 2 * ds_dot_dS / hbar)) := by
            field_simp [hs, hm, hh]; ring
        _ = (hbar / (2 * s)) * 0 + (-(hbar^2 / (2 * m_e)) * (s * d2S / hbar + 2 * ds_dot_dS / hbar)) := by rw [h_cont]
        _ = -(hbar^2 / (2 * m_e)) * (s * d2S / hbar + 2 * ds_dot_dS / hbar) := by ring
    rw [hp, hb]

/-- Theorem (App. B.6.1): Real Schrödinger probability current equals `ρ_vot (∇S / m_e)`. -/
theorem schrodinger_real_current_eq_madelung_flux (s ds S dS m_e hbar : ℝ)
    (hm : m_e ≠ 0) (hh : hbar ≠ 0) :
    let E := expAlpha21 (S / hbar)
    let chi := s • E
    let d_chi := (ds • alpha_P + (s * dS / hbar) • alpha_21) * E;
    -((hbar / m_e) • (dag chi * d_chi)).b12 = s^2 * dS / m_e := by
  intro E chi d_chi
  have h_dagE : dag E * E = alpha_P := by
    dsimp only [E]
    rw [expAlpha21_dag, expAlpha21_add, neg_add_cancel, expAlpha21_zero]
  have h_comm_E : ∀ a b : ℝ, (a • alpha_P + b • alpha_21) * E =
      E * (a • alpha_P + b • alpha_21) := by
    intro a b
    dsimp only [E, expAlpha21]
    simp only [c_add_def, c_mul_def, c_smul_def]
    dsimp only [cliffAdd, cliffMul, cliffSmul, mkG16, alpha_P, alpha_21]
    ext <;> ring
  have h_prod : dag chi * d_chi =
      (s * ds) • alpha_P + (s^2 * dS / hbar) • alpha_21 := by
    dsimp only [chi, d_chi]
    rw [dag_smul, h_comm_E, cliff_mul_smul_left',
        ← clifford16_mul_assoc (dag E) E, h_dagE, alpha_P_mul']
    simp only [c_add_def, c_smul_def]
    dsimp only [cliffAdd, cliffSmul, mkG16, alpha_P, alpha_21]
    ext <;> ring
  rw [h_prod]
  simp only [c_add_def, c_smul_def]
  dsimp only [cliffAdd, cliffSmul, mkG16, alpha_P, alpha_21]
  field_simp [hm, hh]
  ring

-- ============================================================================
-- SECTION 6: SYMPLECTIC REAL CRANK–NICOLSON (CAYLEY) CAIRO INTEGRATOR
-- ============================================================================

def hodgeInner (n : ℕ) (star u v : Fin n → ℝ) : ℝ :=
  finSum n (fun i => star i * (u i * v i))

/-- Theorem (Section 8.2.2 — Exact Discrete Unitarity of the Real Cayley Cairo Solver). -/
theorem cayley_crank_nicolson_norm_conservation
    (n : ℕ) (star : Fin n → ℝ)
    (H_op : (Fin n → ℝ) → (Fin n → ℝ))
    (h_lin : ∀ a b : Fin n → ℝ, H_op (fun i => a i + b i) = fun i => H_op a i + H_op b i)
    (h_sym : ∀ x y : Fin n → ℝ, hodgeInner n star x (H_op y) = hodgeInner n star (H_op x) y)
    (c : ℝ) (u v u' v' : Fin n → ℝ)
    (h_step1 : ∀ i, u' i - c * H_op v' i = u i + c * H_op v i)
    (h_step2 : ∀ i, v' i + c * H_op u' i = v i - c * H_op u i) :
    finSum n (fun i => star i * ((u' i)^2 + (v' i)^2)) =
    finSum n (fun i => star i * ((u i)^2 + (v i)^2)) := by
  have h_du : ∀ i, u' i - u i = c * H_op (fun j => v j + v' j) i := by
    intro i; rw [h_lin v v']; dsimp only; linarith [h_step1 i]
  have h_dv : ∀ i, v' i - v i = -(c * H_op (fun j => u j + u' j) i) := by
    intro i; rw [h_lin u u']; dsimp only; linarith [h_step2 i]
  have h_diff :
      finSum n (fun i => star i * ((u' i)^2 + (v' i)^2)) -
      finSum n (fun i => star i * ((u i)^2 + (v i)^2)) =
      finSum n (fun i => star i * ((u i + u' i) * (u' i - u i))) +
      finSum n (fun i => star i * ((v i + v' i) * (v' i - v i))) := by
    rw [sub_eq_add_neg, ← finSum_neg, ← finSum_add, ← finSum_add]
    congr 1; funext i; ring
  have h_t1 : finSum n (fun i => star i * ((u i + u' i) * (u' i - u i))) =
      c * hodgeInner n star (fun j => u j + u' j) (H_op (fun j => v j + v' j)) := by
    dsimp only [hodgeInner]; rw [← finSum_smul]; congr 1; funext i; rw [h_du i]; ring
  have h_t2 : finSum n (fun i => star i * ((v i + v' i) * (v' i - v i))) =
      -(c * hodgeInner n star (fun j => v j + v' j) (H_op (fun j => u j + u' j))) := by
    dsimp only [hodgeInner]; rw [← finSum_smul, ← finSum_neg]; congr 1; funext i; rw [h_dv i]; ring
  rw [h_t1, h_t2, h_sym (fun j => u j + u' j) (fun j => v j + v' j)] at h_diff
  have h_sym_comm :
      hodgeInner n star (H_op (fun j => u j + u' j)) (fun j => v j + v' j) =
      hodgeInner n star (fun j => v j + v' j) (H_op (fun j => u j + u' j)) := by
    dsimp only [hodgeInner]; congr 1; funext i; ring
  rw [h_sym_comm] at h_diff
  linarith

-- ============================================================================
-- SECTION 7: MULTIPARTICLE TENSOR LIFT (G_3^+)^{⊗2} E_2 & RG INSULATION
-- ============================================================================

@[ext]
structure Quat where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def Quat.toClifford16 (q : Quat) : Clifford16 :=
  ⟨q.w, 0, 0, 0, 0, 0, 0, 0, q.x, q.y, q.z, 0, 0, 0, 0, 0⟩

def qZero : Quat := ⟨0, 0, 0, 0⟩
def qOne  : Quat := ⟨1, 0, 0, 0⟩
def qAdd (a b : Quat) : Quat := ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩
def qSub (a b : Quat) : Quat := ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩
def qNeg (a : Quat)   : Quat := ⟨-a.w, -a.x, -a.y, -a.z⟩
def qSmul (r : ℝ) (a : Quat) : Quat := ⟨r * a.w, r * a.x, r * a.y, r * a.z⟩
def qDag (a : Quat)   : Quat := ⟨a.w, -a.x, -a.y, -a.z⟩
def qMul (a b : Quat) : Quat where
  w := a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z
  x := a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y
  y := a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x
  z := a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w

instance : Zero Quat := ⟨qZero⟩
instance : One Quat  := ⟨qOne⟩
instance : Add Quat  := ⟨qAdd⟩
instance : Sub Quat  := ⟨qSub⟩
instance : Neg Quat  := ⟨qNeg⟩
instance : SMul ℝ Quat := ⟨qSmul⟩
instance : Mul Quat  := ⟨qMul⟩

theorem Quat.toClifford16_mul (a b : Quat) :
    (qMul a b).toClifford16 = a.toClifford16 * b.toClifford16 := by
  change (qMul a b).toClifford16 = cliffMul a.toClifford16 b.toClifford16
  dsimp only [Quat.toClifford16, qMul, cliffMul]; ext <;> ring

@[ext]
structure QuatTensor2 where
  r0 : Quat
  r1 : Quat
  r2 : Quat
  r3 : Quat

def qtZero : QuatTensor2 := ⟨qZero, qZero, qZero, qZero⟩
def qtOne  : QuatTensor2 := ⟨qOne, qZero, qZero, qZero⟩
def qtAdd (A B : QuatTensor2) : QuatTensor2 :=
  ⟨qAdd A.r0 B.r0, qAdd A.r1 B.r1, qAdd A.r2 B.r2, qAdd A.r3 B.r3⟩
def qtSub (A B : QuatTensor2) : QuatTensor2 :=
  ⟨qSub A.r0 B.r0, qSub A.r1 B.r1, qSub A.r2 B.r2, qSub A.r3 B.r3⟩
def qtNeg (A : QuatTensor2) : QuatTensor2 :=
  ⟨qNeg A.r0, qNeg A.r1, qNeg A.r2, qNeg A.r3⟩
def qtSmul (r : ℝ) (A : QuatTensor2) : QuatTensor2 :=
  ⟨qSmul r A.r0, qSmul r A.r1, qSmul r A.r2, qSmul r A.r3⟩
def qtDag (A : QuatTensor2) : QuatTensor2 :=
  ⟨qDag A.r0, qNeg (qDag A.r1), qNeg (qDag A.r2), qNeg (qDag A.r3)⟩
def qtSwap (A : QuatTensor2) : QuatTensor2 where
  r0 := ⟨A.r0.w, A.r1.w, A.r2.w, A.r3.w⟩
  r1 := ⟨A.r0.x, A.r1.x, A.r2.x, A.r3.x⟩
  r2 := ⟨A.r0.y, A.r1.y, A.r2.y, A.r3.y⟩
  r3 := ⟨A.r0.z, A.r1.z, A.r2.z, A.r3.z⟩
def qtMul (A B : QuatTensor2) : QuatTensor2 where
  r0 := qSub (qSub (qSub (qMul A.r0 B.r0) (qMul A.r1 B.r1)) (qMul A.r2 B.r2)) (qMul A.r3 B.r3)
  r1 := qSub (qAdd (qAdd (qMul A.r0 B.r1) (qMul A.r1 B.r0)) (qMul A.r2 B.r3)) (qMul A.r3 B.r2)
  r2 := qAdd (qAdd (qSub (qMul A.r0 B.r2) (qMul A.r1 B.r3)) (qMul A.r2 B.r0)) (qMul A.r3 B.r1)
  r3 := qAdd (qSub (qAdd (qMul A.r0 B.r3) (qMul A.r1 B.r2)) (qMul A.r2 B.r1)) (qMul A.r3 B.r0)

instance : Zero QuatTensor2   := ⟨qtZero⟩
instance : One QuatTensor2    := ⟨qtOne⟩
instance : Add QuatTensor2    := ⟨qtAdd⟩
instance : Sub QuatTensor2    := ⟨qtSub⟩
instance : Neg QuatTensor2    := ⟨qtNeg⟩
instance : SMul ℝ QuatTensor2 := ⟨qtSmul⟩
instance : Mul QuatTensor2    := ⟨qtMul⟩

private theorem qt_add_def (A B : QuatTensor2) : A + B = qtAdd A B := rfl
private theorem qt_sub_def (A B : QuatTensor2) : A - B = qtSub A B := rfl
private theorem qt_neg_def (A : QuatTensor2)   : -A    = qtNeg A   := rfl
private theorem qt_smul_def (r : ℝ) (A : QuatTensor2) : r • A = qtSmul r A := rfl
private theorem qt_mul_def (A B : QuatTensor2) : A * B = qtMul A B := rfl

def qtKron (a b : Quat) : QuatTensor2 :=
  ⟨qSmul a.w b, qSmul a.x b, qSmul a.y b, qSmul a.z b⟩

def qE0      : Quat := ⟨1, 0, 0, 0⟩
def qE1      : Quat := ⟨0, 1, 0, 0⟩
def qE2      : Quat := ⟨0, 0, 1, 0⟩
def qE3      : Quat := ⟨0, 0, 0, 1⟩
def qAlpha21 : Quat := ⟨0, 0, 0, -1⟩

def E2_correlator : QuatTensor2 :=
  (1 / 2 : ℝ) • (qtKron qE0 qE0 - qtKron qAlpha21 qAlpha21)

def J_corr : QuatTensor2 :=
  qtKron qAlpha21 qE0 * E2_correlator

private lemma E2_correlator_eval :
    E2_correlator = ⟨⟨1 / 2, 0, 0, 0⟩, qZero, qZero, ⟨0, 0, 0, -1 / 2⟩⟩ := by
  dsimp only [E2_correlator]
  rw [qt_smul_def, qt_sub_def]
  dsimp only [qtSmul, qtSub, qtKron, qSmul, qSub, qE0, qAlpha21, qZero]
  ext <;> norm_num

private lemma J_corr_eval :
    J_corr = ⟨⟨0, 0, 0, -1 / 2⟩, qZero, qZero, ⟨-1 / 2, 0, 0, 0⟩⟩ := by
  dsimp only [J_corr]
  rw [qt_mul_def, E2_correlator_eval]
  dsimp only [qtMul, qtKron, qMul, qSub, qAdd, qSmul, qE0, qAlpha21, qZero]
  ext <;> norm_num

theorem E2_correlator_idempotent :
    E2_correlator * E2_correlator = E2_correlator := by
  rw [qt_mul_def, E2_correlator_eval]
  dsimp only [qtMul, qMul, qSub, qAdd, qZero]
  ext <;> norm_num

theorem E2_correlator_locks_bivectors :
    (qtKron qE0 qAlpha21 * E2_correlator = qtKron qAlpha21 qE0 * E2_correlator) ∧
    (E2_correlator * qtKron qE0 qAlpha21 = E2_correlator * qtKron qAlpha21 qE0) ∧
    (J_corr * J_corr = -E2_correlator) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [qt_mul_def, qt_mul_def, E2_correlator_eval]
    dsimp only [qtMul, qtKron, qMul, qSub, qAdd, qSmul, qE0, qAlpha21, qZero]
    ext <;> norm_num
  · rw [qt_mul_def, qt_mul_def, E2_correlator_eval]
    dsimp only [qtMul, qtKron, qMul, qSub, qAdd, qSmul, qE0, qAlpha21, qZero]
    ext <;> norm_num
  · rw [qt_mul_def, qt_neg_def, J_corr_eval, E2_correlator_eval]
    dsimp only [qtMul, qtNeg, qMul, qSub, qAdd, qNeg, qZero]
    ext <;> norm_num

def qtSigma1_1 (A : QuatTensor2) : QuatTensor2 := qtKron qE1 qE0 * A * qtKron qAlpha21 qE0
def qtSigma2_1 (A : QuatTensor2) : QuatTensor2 := qtKron qE2 qE0 * A * qtKron qAlpha21 qE0
def qtSigma3_1 (A : QuatTensor2) : QuatTensor2 := qtKron qE3 qE0 * A * qtKron qAlpha21 qE0
def qtSigma1_2 (A : QuatTensor2) : QuatTensor2 := qtKron qE0 qE1 * A * qtKron qE0 qAlpha21
def qtSigma2_2 (A : QuatTensor2) : QuatTensor2 := qtKron qE0 qE2 * A * qtKron qE0 qAlpha21
def qtSigma3_2 (A : QuatTensor2) : QuatTensor2 := qtKron qE0 qE3 * A * qtKron qE0 qAlpha21

def qtSigmaVec_1 (a1 a2 a3 : ℝ) (A : QuatTensor2) : QuatTensor2 :=
  a1 • qtSigma1_1 A + a2 • qtSigma2_1 A + a3 • qtSigma3_1 A

def qtSigmaVec_2 (b1 b2 b3 : ℝ) (A : QuatTensor2) : QuatTensor2 :=
  b1 • qtSigma1_2 A + b2 • qtSigma2_2 A + b3 • qtSigma3_2 A

def Psi_singlet_raw : QuatTensor2 :=
  (qtKron qE0 qE2 - qtKron qE2 qE0) * E2_correlator

def qtScalarInner (A B : QuatTensor2) : ℝ :=
  (qtMul (qtDag A) B).r0.w

private lemma Psi_singlet_raw_eval :
    Psi_singlet_raw =
      ⟨⟨0, 0, 1 / 2, 0⟩, ⟨0, 0, 0, 1 / 2⟩, ⟨-1 / 2, 0, 0, 0⟩, ⟨0, -1 / 2, 0, 0⟩⟩ := by
  dsimp only [Psi_singlet_raw]
  rw [qt_mul_def, qt_sub_def, E2_correlator_eval]
  dsimp only [qtMul, qtSub, qtKron, qMul, qSub, qAdd, qSmul, qE0, qE2, qZero]
  ext <;> norm_num

private lemma q_mul_add_right (a b c : Quat) :
    qMul (qAdd a b) c = qAdd (qMul a c) (qMul b c) := by
  dsimp only [qMul, qAdd]; ext <;> ring

private lemma q_mul_smul_left (r : ℝ) (a b : Quat) :
    qMul (qSmul r a) b = qSmul r (qMul a b) := by
  dsimp only [qMul, qSmul]; ext <;> ring

private lemma qt_mul_add_right' (X Y Z : QuatTensor2) : (X + Y) * Z = X * Z + Y * Z := by
  rw [qt_add_def, qt_mul_def, qt_mul_def, qt_mul_def, qt_add_def]
  dsimp only [qtAdd, qtMul]
  simp only [q_mul_add_right]
  ext <;> dsimp only [qAdd, qSub] <;> ring

private lemma qt_mul_smul_left' (r : ℝ) (X Y : QuatTensor2) : (r • X) * Y = r • (X * Y) := by
  rw [qt_smul_def, qt_mul_def, qt_mul_def, qt_smul_def]
  dsimp only [qtSmul, qtMul]
  simp only [q_mul_smul_left]
  ext <;> dsimp only [qSmul, qAdd, qSub] <;> ring

private lemma qtKron_decomp_left (a1 a2 a3 : ℝ) (b : Quat) :
    qtKron ⟨0, a1, a2, a3⟩ b =
      a1 • qtKron qE1 b + a2 • qtKron qE2 b + a3 • qtKron qE3 b := by
  rw [qt_add_def, qt_add_def, qt_smul_def, qt_smul_def, qt_smul_def]
  dsimp only [qtAdd, qtSmul, qtKron, qAdd, qSmul, qE1, qE2, qE3]
  ext <;> ring

private lemma qtKron_decomp_right (a : Quat) (b1 b2 b3 : ℝ) :
    qtKron a ⟨0, b1, b2, b3⟩ =
      b1 • qtKron a qE1 + b2 • qtKron a qE2 + b3 • qtKron a qE3 := by
  rw [qt_add_def, qt_add_def, qt_smul_def, qt_smul_def, qt_smul_def]
  dsimp only [qtAdd, qtSmul, qtKron, qAdd, qSmul, qE1, qE2, qE3]
  ext <;> ring

private lemma qtSigmaVec_1_eval (a1 a2 a3 : ℝ) (A : QuatTensor2) :
    qtSigmaVec_1 a1 a2 a3 A =
      qtKron ⟨0, a1, a2, a3⟩ qE0 * A * qtKron qAlpha21 qE0 := by
  symm
  rw [qtKron_decomp_left]
  simp only [qt_mul_add_right', qt_mul_smul_left']
  rfl

private lemma qtSigmaVec_2_eval (b1 b2 b3 : ℝ) (A : QuatTensor2) :
    qtSigmaVec_2 b1 b2 b3 A =
      qtKron qE0 ⟨0, b1, b2, b3⟩ * A * qtKron qE0 qAlpha21 := by
  symm
  rw [qtKron_decomp_right]
  simp only [qt_mul_add_right', qt_mul_smul_left']
  rfl

private lemma q_smul_zero_scalar (q : Quat) : qSmul 0 q = qZero := by
  dsimp only [qSmul, qZero]; ext <;> ring

private lemma q_smul_one_scalar (q : Quat) : qSmul 1 q = q := by
  dsimp only [qSmul]; ext <;> ring

private lemma q_smul_neg_one (q : Quat) : qSmul (-1) q = qNeg q := by
  dsimp only [qSmul, qNeg]; ext <;> ring

private lemma q_neg_neg (q : Quat) : qNeg (qNeg q) = q := by
  dsimp only [qNeg]; ext <;> ring

private lemma q_mul_zero_left (q : Quat) : qMul qZero q = qZero := by
  dsimp only [qMul, qZero]; ext <;> ring

private lemma q_mul_zero_right (q : Quat) : qMul q qZero = qZero := by
  dsimp only [qMul, qZero]; ext <;> ring

private lemma q_add_zero (q : Quat) : qAdd q qZero = q := by
  dsimp only [qAdd, qZero]; ext <;> ring

private lemma q_zero_add (q : Quat) : qAdd qZero q = q := by
  dsimp only [qAdd, qZero]; ext <;> ring

private lemma q_sub_zero (q : Quat) : qSub q qZero = q := by
  dsimp only [qSub, qZero]; ext <;> ring

private lemma q_zero_sub (q : Quat) : qSub qZero q = qNeg q := by
  dsimp only [qSub, qNeg, qZero]; ext <;> ring

private lemma q_mul_smul_qE0_left (s : ℝ) (q : Quat) : qMul (qSmul s qE0) q = qSmul s q := by
  dsimp only [qMul, qSmul, qE0]; ext <;> ring

private lemma q_mul_neg_qE0 (q : Quat) : qMul q (qNeg qE0) = qNeg q := by
  dsimp only [qMul, qNeg, qE0]; ext <;> ring

private lemma qt_kron0_mul (q : Quat) (A : QuatTensor2) :
    qtKron qE0 q * A = ⟨qMul q A.r0, qMul q A.r1, qMul q A.r2, qMul q A.r3⟩ := by
  rw [qt_mul_def]
  dsimp only [qtMul, qtKron, qE0]
  simp only [q_smul_one_scalar, q_smul_zero_scalar, q_mul_zero_left,
             q_add_zero, q_sub_zero]

private lemma qt_mul_kron0 (A : QuatTensor2) (q : Quat) :
    A * qtKron qE0 q = ⟨qMul A.r0 q, qMul A.r1 q, qMul A.r2 q, qMul A.r3 q⟩ := by
  rw [qt_mul_def]
  dsimp only [qtMul, qtKron, qE0]
  simp only [q_smul_one_scalar, q_smul_zero_scalar, q_mul_zero_right,
             q_add_zero, q_zero_add, q_sub_zero]

private lemma qt_kron_v_e0_mul (a1 a2 a3 : ℝ) (A : QuatTensor2) :
    qtKron ⟨0, a1, a2, a3⟩ qE0 * A =
      ⟨qSub (qSub (qNeg (qSmul a1 A.r1)) (qSmul a2 A.r2)) (qSmul a3 A.r3),
       qSub (qAdd (qSmul a1 A.r0) (qSmul a2 A.r3)) (qSmul a3 A.r2),
       qAdd (qAdd (qNeg (qSmul a1 A.r3)) (qSmul a2 A.r0)) (qSmul a3 A.r1),
       qAdd (qSub (qSmul a1 A.r2) (qSmul a2 A.r1)) (qSmul a3 A.r0)⟩ := by
  rw [qt_mul_def]
  dsimp only [qtMul, qtKron]
  simp only [q_smul_zero_scalar, q_mul_zero_left, q_mul_smul_qE0_left,
             q_zero_add, q_zero_sub]

private lemma qt_mul_alpha21_e0 (A : QuatTensor2) :
    A * qtKron qAlpha21 qE0 = ⟨A.r3, qNeg A.r2, A.r1, qNeg A.r0⟩ := by
  rw [qt_mul_def]
  dsimp only [qtMul, qtKron, qAlpha21, qE0, qMul, qSub, qAdd, qNeg, qSmul]
  ext <;> ring

private lemma qtSigmaVec_2_singlet (b1 b2 b3 : ℝ) :
    qtSigmaVec_2 b1 b2 b3 Psi_singlet_raw =
      ⟨⟨b1 / 2, 0, -b3 / 2, b2 / 2⟩,
       ⟨0, b1 / 2, b2 / 2, b3 / 2⟩,
       ⟨-b3 / 2, b2 / 2, -b1 / 2, 0⟩,
       ⟨b2 / 2, b3 / 2, 0, -b1 / 2⟩⟩ := by
  rw [qtSigmaVec_2_eval, Psi_singlet_raw_eval, qt_kron0_mul, qt_mul_kron0]
  dsimp only [qMul, qAlpha21]
  ext <;> ring

/-- Theorem (Section 9.2.2 — Exact Real Bell/EPR Singlet & Renou Obstruction Evasion):
    Inside `(G_3^+)^{⊗2} E₂`, `Psi_singlet_raw` is antisymmetric, unit-norm, and yields
    the exact quantum Bell correlation `⟨σ̂_a^{(1)} σ̂_b^{(2)}⟩ = -a·b` without scalar `i`. -/
theorem singlet_state_antisymmetric_and_bell_correlation (a1 a2 a3 b1 b2 b3 : ℝ) :
    (qtSwap Psi_singlet_raw = -Psi_singlet_raw) ∧
    (qtScalarInner Psi_singlet_raw Psi_singlet_raw = 1) ∧
    (qtScalarInner Psi_singlet_raw
      (qtSigmaVec_1 a1 a2 a3 (qtSigmaVec_2 b1 b2 b3 Psi_singlet_raw)) =
        -(a1 * b1 + a2 * b2 + a3 * b3)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Psi_singlet_raw_eval, qt_neg_def]
    dsimp only [qtSwap, qtNeg, qNeg]; ext <;> norm_num
  · rw [Psi_singlet_raw_eval]
    dsimp only [qtScalarInner, qtDag, qtMul, qDag, qMul, qSub, qNeg]; norm_num
  · rw [qtSigmaVec_2_singlet, qtSigmaVec_1_eval, qt_kron_v_e0_mul, qt_mul_alpha21_e0,
        Psi_singlet_raw_eval]
    dsimp only [qtScalarInner, qtDag, qtMul, qDag, qMul, qSub, qAdd, qNeg, qSmul]
    ring

private lemma pow4_eq_pow2_mul (k : ℕ) : 4^(k + 1) = 2^(k + 2) * 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ 4 (k + 1), ih, pow_succ 2 (k + 2), pow_succ 2 k]
    ring

theorem multiparticle_dim_collapse (N : ℕ) (hN : 1 ≤ N) :
    4^N / 2^(N - 1) = 2^(N + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hk_sub : k + 1 - 1 = k := by omega
  have hk_add : k + 1 + 1 = k + 2 := by omega
  rw [hk_sub, hk_add, pow4_eq_pow2_mul k]
  exact Nat.mul_div_cancel (2^(k + 2)) (Nat.pow_pos (by decide : 0 < 2))

private lemma pow_strict_mono_pos'' {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ n : ℕ, 0 < n → a ^ n < b ^ n
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ => by simpa using hab
  | n + 2, _ => by
    have ih := pow_strict_mono_pos'' ha hab (n + 1) (Nat.succ_pos n)
    have hb_pos : 0 < b := by linarith
    have hb_pow_pos : 0 < b ^ (n + 1) := pow_pos hb_pos (n + 1)
    have h1 : a ^ (n + 1) * a < b ^ (n + 1) * a := mul_lt_mul_of_pos_right ih ha
    have h2 : b ^ (n + 1) * a < b ^ (n + 1) * b := mul_lt_mul_of_pos_left hab hb_pow_pos
    have ha_eq : a ^ (n + 2) = a ^ (n + 1) * a := by ring
    have hb_eq : b ^ (n + 2) = b ^ (n + 1) * b := by ring
    linarith

private lemma exp_1_400_lt : Real.exp (1 / 400 : ℝ) < 400 / 399 := by
  have h_e400 : (399 / 400 : ℝ) < Real.exp (-1 / 400) := by
    have h := Real.add_one_lt_exp (show (-1 / 400 : ℝ) ≠ 0 by norm_num); linarith
  have h1 : (399 / 400 : ℝ) < (Real.exp (1 / 400 : ℝ))⁻¹ := by
    have h_neg : -(1 / 400 : ℝ) = -1 / 400 := by ring
    rw [← Real.exp_neg, h_neg]; exact h_e400
  have h2 := (lt_inv_comm₀ (by norm_num) (Real.exp_pos (1 / 400))).mp h1
  norm_num at h2; exact h2

private lemma exp_475_lt_1618033 : Real.exp (19 / 40 : ℝ) < 1.618033 := by
  have h_p5 : (Real.exp (1 / 400 : ℝ))^5 < 80 / 79 := by
    have h1 := pow_strict_mono_pos'' (Real.exp_pos _) exp_1_400_lt 5 (by decide)
    have h2 : (400 / 399 : ℝ)^5 < 80 / 79 := by norm_num
    linarith
  have h_p20 : ((Real.exp (1 / 400 : ℝ))^5)^4 < 263 / 250 := by
    have h1 := pow_strict_mono_pos'' (by positivity) h_p5 4 (by decide)
    have h2 : (80 / 79 : ℝ)^4 < 263 / 250 := by norm_num
    linarith
  have h_p80 : (((Real.exp (1 / 400 : ℝ))^5)^4)^4 < 1531 / 1250 := by
    have h1 := pow_strict_mono_pos'' (by positivity) h_p20 4 (by decide)
    have h2 : (263 / 250 : ℝ)^4 < 1531 / 1250 := by norm_num
    linarith
  have h_p160 : ((((Real.exp (1 / 400 : ℝ))^5)^4)^4)^2 < (1531 / 1250 : ℝ)^2 :=
    pow_strict_mono_pos'' (by positivity) h_p80 2 (by decide)
  have h_p25 : ((Real.exp (1 / 400 : ℝ))^5)^5 < 213 / 200 := by
    have h1 := pow_strict_mono_pos'' (by positivity) h_p5 5 (by decide)
    have h2 : (80 / 79 : ℝ)^5 < 213 / 200 := by norm_num
    linarith
  have h_exp475_eq : Real.exp (19 / 40 : ℝ) =
      ((((Real.exp (1 / 400 : ℝ))^5)^4)^4)^2 *
      (((Real.exp (1 / 400 : ℝ))^5)^5 * (Real.exp (1 / 400 : ℝ))^5) := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; norm_num
  rw [h_exp475_eq]
  have h_tail : ((Real.exp (1 / 400 : ℝ))^5)^5 * (Real.exp (1 / 400 : ℝ))^5 <
      (213 / 200 : ℝ) * (80 / 79 : ℝ) :=
    mul_lt_mul' (le_of_lt h_p25) h_p5 (by positivity) (by positivity)
  have h_prod := mul_lt_mul' (le_of_lt h_p160) h_tail (by positivity) (by positivity)
  have h_num : (1531 / 1250 : ℝ)^2 * ((213 / 200 : ℝ) * (80 / 79 : ℝ)) < 1.618033 := by norm_num
  linarith

private lemma abs_rg_eigenvalue_gt_04928 : (0.4928 : ℝ) < |ZFPD_060_RG_Eigenvalue| := by
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  have hphi_lb : (1.618033 : ℝ) < KnoWellianSoftware.Φ := by
    dsimp [KnoWellianSoftware.Φ]; linarith
  have hphi_pos : 0 < KnoWellianSoftware.Φ := by linarith
  have h_log_gt_475 : (0.475 : ℝ) < Real.log KnoWellianSoftware.Φ := by
    rw [show (0.475 : ℝ) = 19 / 40 by norm_num, Real.lt_log_iff_exp_lt hphi_pos]
    linarith [exp_475_lt_1618033]
  have heps : KnoWellianSoftware.ε_KW = (Real.sqrt 5 - 2) / 2 :=
    KnoWellianSoftware.validate_friction_identity
  have heps_lb : (0.118033 : ℝ) < KnoWellianSoftware.ε_KW := by rw [heps]; linarith
  have hpi_ub : Real.pi < 3.141593 := Real.pi_lt_d6
  have h_div_lb : (0.0375 : ℝ) < KnoWellianSoftware.ε_KW / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    have h1 : (0.0375 : ℝ) * Real.pi < (0.0375 : ℝ) * 3.141593 := by linarith [hpi_ub]
    linarith [heps_lb, h1]
  have h_rg_neg := (validate_rg_eigenvalue_negative_and_bounded).1
  have h_abs_rg_eq : |ZFPD_060_RG_Eigenvalue| =
      Real.log KnoWellianSoftware.Φ * (1 + KnoWellianSoftware.ε_KW / Real.pi) := by
    rw [abs_of_neg h_rg_neg]; dsimp [ZFPD_060_RG_Eigenvalue]; ring
  rw [h_abs_rg_eq]
  have h_prod1 : (0.475 : ℝ) * (1 + (0.0375 : ℝ)) <
      (0.475 : ℝ) * (1 + KnoWellianSoftware.ε_KW / Real.pi) := by linarith [h_div_lb]
  have h_prod2 : (0.475 : ℝ) * (1 + KnoWellianSoftware.ε_KW / Real.pi) <
      Real.log KnoWellianSoftware.Φ * (1 + KnoWellianSoftware.ε_KW / Real.pi) :=
    mul_lt_mul_of_pos_right h_log_gt_475 (by linarith [h_div_lb])
  linarith

private lemma exp_525_lt : Real.exp (525 / 10 : ℝ) < 1.501e23 := by
  have h_p5 : (Real.exp (1 / 400 : ℝ))^5 < 80 / 79 := by
    have h1 := pow_strict_mono_pos'' (Real.exp_pos _) exp_1_400_lt 5 (by decide)
    have h2 : (400 / 399 : ℝ)^5 < 80 / 79 := by norm_num
    linarith
  have h_p10 : ((Real.exp (1 / 400 : ℝ))^5)^2 < 1026 / 1000 := by
    have h1 := pow_strict_mono_pos'' (by positivity) h_p5 2 (by decide)
    have h2 : (80 / 79 : ℝ)^2 < 1026 / 1000 := by norm_num
    linarith
  have h_exp05_eq : Real.exp (1 / 2 : ℝ) =
      Real.exp (19 / 40 : ℝ) * ((Real.exp (1 / 400 : ℝ))^5)^2 := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  have h_exp05_ub : Real.exp (1 / 2 : ℝ) < 1661 / 1000 := by
    rw [h_exp05_eq]
    have h1 := mul_lt_mul' (le_of_lt exp_475_lt_1618033) h_p10 (by positivity) (by positivity)
    have h2 : (1.618033 : ℝ) * (1026 / 1000 : ℝ) < 1661 / 1000 := by norm_num
    linarith
  have h_exp1_ub : Real.exp 1 < 2759 / 1000 := by
    have h_eq : Real.exp 1 = (Real.exp (1 / 2 : ℝ))^2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h1 := pow_strict_mono_pos'' (Real.exp_pos _) h_exp05_ub 2 (by decide)
    have h2 : (1661 / 1000 : ℝ)^2 < 2759 / 1000 := by norm_num
    linarith
  have h_exp2_ub : Real.exp 2 < 7613 / 1000 := by
    have h_eq : Real.exp 2 = (Real.exp 1)^2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h1 := pow_strict_mono_pos'' (Real.exp_pos _) h_exp1_ub 2 (by decide)
    have h2 : (2759 / 1000 : ℝ)^2 < 7613 / 1000 := by norm_num
    linarith
  have h_exp4_ub : Real.exp 4 < 5796 / 100 := by
    have h_eq : Real.exp 4 = (Real.exp 2)^2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h1 := pow_strict_mono_pos'' (Real.exp_pos _) h_exp2_ub 2 (by decide)
    have h2 : (7613 / 1000 : ℝ)^2 < 5796 / 100 := by norm_num
    linarith
  have h_exp8_ub : Real.exp 8 < 3360 := by
    have h_eq : Real.exp 8 = (Real.exp 4)^2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h1 := pow_strict_mono_pos'' (Real.exp_pos _) h_exp4_ub 2 (by decide)
    have h2 : (5796 / 100 : ℝ)^2 < 3360 := by norm_num
    linarith
  have h_exp16_ub : Real.exp 16 < 11289601 := by
    have h_eq : Real.exp 16 = (Real.exp 8)^2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h1 := pow_strict_mono_pos'' (Real.exp_pos _) h_exp8_ub 2 (by decide)
    have h2 : (3360 : ℝ)^2 < 11289601 := by norm_num
    linarith
  have h_exp48_ub : Real.exp 48 < 1.443e21 := by
    have h_eq : Real.exp 48 = (Real.exp 16)^3 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h1 := pow_strict_mono_pos'' (Real.exp_pos _) h_exp16_ub 3 (by decide)
    have h2 : (11289601 : ℝ)^3 < 1.443e21 := by norm_num
    linarith
  have h_eq : Real.exp (525 / 10 : ℝ) = Real.exp 48 * (Real.exp 4 * Real.exp (1 / 2 : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
  rw [h_eq]
  have h_tail := mul_lt_mul' (le_of_lt h_exp4_ub) h_exp05_ub (by positivity) (by positivity)
  have h_all := mul_lt_mul' (le_of_lt h_exp48_ub) h_tail (by positivity) (by positivity)
  have h_num : (1.443e21 : ℝ) * ((5796 / 100 : ℝ) * (1661 / 1000 : ℝ)) < 1.501e23 := by norm_num
  linarith

private lemma exp_256_gt : (1.0e11 : ℝ) < Real.exp (256 / 10 : ℝ) := by
  have h_e100 : (101 / 100 : ℝ) < Real.exp (1 / 100) := by
    have h := Real.add_one_lt_exp (show (1 / 100 : ℝ) ≠ 0 by norm_num); linarith
  have h_e05_lb : (1051 / 1000 : ℝ) < (Real.exp (1 / 100 : ℝ))^5 := by
    have h1 := pow_strict_mono_pos'' (by norm_num) h_e100 5 (by decide)
    have h2 : (1051 / 1000 : ℝ) < (101 / 100 : ℝ)^5 := by norm_num
    linarith
  have h_e01_lb : (5523 / 5000 : ℝ) < Real.exp (1 / 10 : ℝ) := by
    have h_eq : Real.exp (1 / 10 : ℝ) = ((Real.exp (1 / 100 : ℝ))^5)^2 := by
      simp only [← Real.exp_nat_mul]; congr 1; norm_num
    have h1 := pow_strict_mono_pos'' (by norm_num) h_e05_lb 2 (by decide)
    have h2 : (5523 / 5000 : ℝ) < (1051 / 1000 : ℝ)^2 := by norm_num
    linarith
  have h_e02_lb : (61 / 50 : ℝ) < Real.exp (2 / 10 : ℝ) := by
    have h_eq : Real.exp (2 / 10 : ℝ) = (Real.exp (1 / 10 : ℝ))^2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h1 := pow_strict_mono_pos'' (by norm_num) h_e01_lb 2 (by decide)
    have h2 : (61 / 50 : ℝ) < (5523 / 5000 : ℝ)^2 := by norm_num
    linarith
  have h_e05_lb' : (411 / 250 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    have h_eq : Real.exp (1 / 2 : ℝ) = (Real.exp (2 / 10 : ℝ))^2 * Real.exp (1 / 10 : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    rw [h_eq]
    have h_sq := pow_strict_mono_pos'' (by norm_num) h_e02_lb 2 (by decide)
    have h1 := mul_lt_mul' (le_of_lt h_sq) h_e01_lb (by norm_num) (by positivity)
    have h2 : (411 / 250 : ℝ) < (61 / 50 : ℝ)^2 * (5523 / 5000 : ℝ) := by norm_num
    linarith
  have h_e1_lb : (27 / 10 : ℝ) < Real.exp 1 := by
    have h_eq : Real.exp 1 = (Real.exp (1 / 2 : ℝ))^2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h1 := pow_strict_mono_pos'' (by norm_num) h_e05_lb' 2 (by decide)
    have h2 : (27 / 10 : ℝ) < (411 / 250 : ℝ)^2 := by norm_num
    linarith
  have h_e5_lb : (143 : ℝ) < Real.exp 5 := by
    have h_eq : Real.exp 5 = (Real.exp 1)^5 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h1 := pow_strict_mono_pos'' (by norm_num) h_e1_lb 5 (by decide)
    have h2 : (143 : ℝ) < (27 / 10 : ℝ)^5 := by norm_num
    linarith
  have h_e25_lb : (5.97e10 : ℝ) < Real.exp 25 := by
    have h_eq : Real.exp 25 = (Real.exp 5)^5 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h1 := pow_strict_mono_pos'' (by norm_num) h_e5_lb 5 (by decide)
    have h2 : (5.97e10 : ℝ) < (143 : ℝ)^5 := by norm_num
    linarith
  have h_e06_lb : (181 / 100 : ℝ) < Real.exp (6 / 10 : ℝ) := by
    have h_eq : Real.exp (6 / 10 : ℝ) = (Real.exp (2 / 10 : ℝ))^3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h1 := pow_strict_mono_pos'' (by norm_num) h_e02_lb 3 (by decide)
    have h2 : (181 / 100 : ℝ) < (61 / 50 : ℝ)^3 := by norm_num
    linarith
  have h_eq : Real.exp (256 / 10 : ℝ) = Real.exp 25 * Real.exp (6 / 10 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [h_eq]
  have h1 := mul_lt_mul' (le_of_lt h_e25_lb) h_e06_lb (by norm_num) (by positivity)
  have h2 : (1.0e11 : ℝ) < (5.97e10 : ℝ) * (181 / 100 : ℝ) := by norm_num
  linarith

/-- Theorem (Section 9.3 — Tight Particle-Scale RG Insulation):
    Across the 23-decade Planck-to-Compton bridge (`ℓ_KW / λ_C`), irrelevant Cairo
    discretization multipoles attenuate below `1.0e-11` (`~2.7 × 10⁻¹²`). -/
theorem rg_particle_scale_insulation_tight :
    (KnoWellianHardware.K_01_LengthPixel / KnoWellianHardware.K_15_ComptonWavelength) ^
      (|ZFPD_060_RG_Eigenvalue|) < 1.0e-11 := by
  set r := KnoWellianHardware.K_01_LengthPixel / KnoWellianHardware.K_15_ComptonWavelength
  have hr_pos : 0 < r := by
    dsimp [r, KnoWellianHardware.K_01_LengthPixel, KnoWellianHardware.K_15_ComptonWavelength]
    norm_num
  have hr_lt_exp_neg525 : r < Real.exp (-(525 / 10 : ℝ)) := by
    rw [Real.exp_neg, lt_inv_comm₀ hr_pos (Real.exp_pos _)]
    have hr_inv_gt : (1.501e23 : ℝ) < r⁻¹ := by
      dsimp [r, KnoWellianHardware.K_01_LengthPixel, KnoWellianHardware.K_15_ComptonWavelength]
      norm_num
    linarith [exp_525_lt]
  have h_log_r_lt : Real.log r < -(525 / 10 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp hr_pos]; exact hr_lt_exp_neg525
  have h_abs_rg_lb := abs_rg_eigenvalue_gt_04928
  have h_abs_pos : (0 : ℝ) < |ZFPD_060_RG_Eigenvalue| := by linarith [h_abs_rg_lb]
  have h_arg_mul : Real.log r * |ZFPD_060_RG_Eigenvalue| <
      -(525 / 10 : ℝ) * |ZFPD_060_RG_Eigenvalue| :=
    mul_lt_mul_of_pos_right h_log_r_lt h_abs_pos
  have h_arg_lt : Real.log r * |ZFPD_060_RG_Eigenvalue| < -(256 / 10 : ℝ) := by
    linarith [h_arg_mul, h_abs_rg_lb]
  have h_exp_neg256_lt : Real.exp (-(256 / 10 : ℝ)) < 1.0e-11 := by
    rw [Real.exp_neg]
    have h1 : (Real.exp (256 / 10 : ℝ))⁻¹ < (1.0e11 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr exp_256_gt
    have h2 : (1.0e11 : ℝ)⁻¹ ≤ (1.0e-11 : ℝ) := by norm_num
    exact lt_of_lt_of_le h1 h2
  rw [Real.rpow_def_of_pos hr_pos]
  exact lt_trans (Real.exp_lt_exp.mpr h_arg_lt) h_exp_neg256_lt

/-- Theorem (Section 9.3): Cosmic horizon-to-Planck spatial span exceeds 61 decades. -/
theorem cosmic_scale_span_exceeds_61_decades :
    KnoWellianHardware.K_04_HorizonRadius / KnoWellianHardware.K_01_LengthPixel > 1.0e61 := by
  dsimp [KnoWellianHardware.K_04_HorizonRadius, KnoWellianHardware.K_01_LengthPixel]
  norm_num

end
end KnoWellianRealQuantumWaveform
