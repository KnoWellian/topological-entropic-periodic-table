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
import TopologicalEntropicPeriodicTable.DYNAMIC_LOOM_KINEMATICS
import TopologicalEntropicPeriodicTable.Space_Time_and_Existence
import TopologicalEntropicPeriodicTable.Topological_Electrodynamics
import TopologicalEntropicPeriodicTable.Topologically_Electrodynamic_Alpha

/-!
Copyright (c) 2026 David Noel Lynch (~3K) & The Unified Field Architecture Group.
Released under Apache 2.0 license as described in the file LICENSE.

# Exorcising the Abstract Imaginary from Ternary Time (`Exorcising_Abstract_Imaginary.lean`)
Formal machine-verification of the new algebraic, chiral, spinor, non-linear force-free,
discrete exterior calculus (DEC), and cosmological theorems introduced in:
  "Exorcising the Abstract Imaginary from Ternary Time: Replacing the i-Turn in 4T-KUT
   Cosmology with Covariant Real Clifford Multivector Geometry"
  Master Archive DOI: 10.5281/zenodo.22777646

Deduplicated strictly against all 37 existing modules in `TopologicalEntropicPeriodicTable`.
Covers the pre-registered Lean 4 Roadmap (Section 8.1.3):
  - Section 1: Unconstrained Zero-Divisor / Nilpotent Pathologies & Universal
               16-Element Nonsingular Unit-Basis Inversion (`α_A · α_A⁻¹ = α_P`)
  - Section 2: Cayley Blade Commutation Parity, Spin+(1,3) Lorentz Invariance of `α_0123`,
               and Spatial Quaternion `spin(3)` Subalgebra Closure
  - Section 3: Full 16-Component Real `i`-Turn Action on `G_16` (`p, v, f, t, q-vot`)
               and Real Hypercomplex Photon Wave-Rotation (`F_L = F W`) Without `i`
  - Section 4: Real `720°` Spinor Double-Cover, Real Chiral Projectors (`γ̂_5, P̂_L, P̂_R`),
               Real `su(2)_L` Tri-Vector Algebra, and Real `120°` Cairo `V_3` Neutrality
  - Section 5: Complete 16-Component Hermitian Energy-Momentum `½ G_16 G_16†` and
               Dual Non-Linear Force-Free Systems (`D_4 M = 0` & `G_16 (D_4 G_16) = 0`)
  - Section 6: Discrete Cairo DEC Extensions (`D_DEC = 0` Five-Cochain Equivalence,
               Magnetic–Chiral Conservation `d_3 J_m = 0`, Discrete Lorenz–Proca Fixing,
               and Positive-Definite Cochain Energy `E_DEC ≥ 0`)
  - Section 7: `2L : 1R` ±P Baryogenesis Partition, Micro-Recoil Venting (`τ_vent ≈ 4629.63 s`),
               CODATA-Anchored `η_KUT`, and High-z (`z = 15`) CMB Hearth Separation

Zero `s o r r y` placeholders. Zero custom axioms.
-/

set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace KnoWellianExorcisingImaginary

open KnoWellianTopologicalElectrodynamics
open KnoWellianTopologicallyElectrodynamicAlpha

noncomputable section

private theorem c_zero_def : (0 : Clifford16) = cliffZero := rfl
private theorem c_one_def  : (1 : Clifford16) = cliffOne  := rfl
private theorem c_add_def (x y : Clifford16) : x + y = cliffAdd x y := rfl
private theorem c_sub_def (x y : Clifford16) : x - y = cliffSub x y := rfl
private theorem c_neg_def (x : Clifford16)   : -x    = cliffNeg x   := rfl
private theorem c_smul_def (r : ℝ) (x : Clifford16) : r • x = cliffSmul r x := rfl
private theorem c_mul_def (x y : Clifford16) : x * y = cliffMul x y := rfl

private lemma applyD4_eval' (d0 d1 d2 d3 : Clifford16) :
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

-- Fast algebraic helper lemmas avoiding nested cliffMul blowup
private lemma alpha_P_mul (x : Clifford16) : alpha_P * x = x := by
  rw [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_P]; ext <;> ring

private lemma mul_alpha_P (x : Clifford16) : x * alpha_P = x := by
  rw [c_mul_def]; dsimp only [cliffMul, mkG16, alpha_P]; ext <;> ring

private lemma neg_mul_left (x y : Clifford16) : (-x) * y = -(x * y) := by
  rw [c_mul_def, c_neg_def, c_mul_def, c_neg_def]
  dsimp only [cliffMul, cliffNeg]; ext <;> ring

private lemma mul_neg_right (x y : Clifford16) : x * (-y) = -(x * y) := by
  rw [c_mul_def, c_neg_def, c_mul_def, c_neg_def]
  dsimp only [cliffMul, cliffNeg]; ext <;> ring

private lemma neg_neg_cliff (x : Clifford16) : -(-x) = x := by
  rw [c_neg_def, c_neg_def]; dsimp only [cliffNeg]; ext <;> ring

private lemma alpha_0123_sq : alpha_0123 * alpha_0123 = -alpha_P := by
  rw [c_mul_def, c_neg_def]
  dsimp only [cliffMul, cliffNeg, mkG16, alpha_0123, alpha_P]; ext <;> norm_num

private lemma alpha_12_sq : alpha_12 * alpha_12 = -alpha_P := by
  rw [c_mul_def, c_neg_def]
  dsimp only [cliffMul, cliffNeg, mkG16, alpha_12, alpha_P]; ext <;> norm_num

private lemma cliff_mul_add_left (a b c : Clifford16) : a * (b + c) = a * b + a * c := by
  simp only [c_mul_def, c_add_def]; dsimp only [cliffMul, cliffAdd]; ext <;> ring

private lemma cliff_mul_add_right (a b c : Clifford16) : (a + b) * c = a * c + b * c := by
  simp only [c_mul_def, c_add_def]; dsimp only [cliffMul, cliffAdd]; ext <;> ring

private lemma cliff_mul_sub_left (a b c : Clifford16) : a * (b - c) = a * b - a * c := by
  simp only [c_mul_def, c_sub_def]; dsimp only [cliffMul, cliffSub]; ext <;> ring

private lemma cliff_mul_sub_right (a b c : Clifford16) : (a - b) * c = a * c - b * c := by
  simp only [c_mul_def, c_sub_def]; dsimp only [cliffMul, cliffSub]; ext <;> ring

private lemma cliff_mul_smul_left (r : ℝ) (a b : Clifford16) : (r • a) * b = r • (a * b) := by
  simp only [c_mul_def, c_smul_def]; dsimp only [cliffMul, cliffSmul]; ext <;> ring

private lemma cliff_mul_smul_right (r : ℝ) (a b : Clifford16) : a * (r • b) = r • (a * b) := by
  simp only [c_mul_def, c_smul_def]; dsimp only [cliffMul, cliffSmul]; ext <;> ring

private lemma cliff_smul_smul (r s : ℝ) (x : Clifford16) : r • (s • x) = (r * s) • x := by
  simp only [c_smul_def]; dsimp only [cliffSmul]; ext <;> ring

-- ============================================================================
-- SECTION 1: ZERO-DIVISOR PATHOLOGIES & UNIVERSAL NONSINGULAR UNIT INVERSION
-- ============================================================================

/-- Theorem (Sections 1.3.4 & 2.4.1): Unconstrained `Cℓ(1,3)` is not a division algebra;
    unrestricted cross-grade sums produce explicit non-zero zero-divisors and nilpotents:
    `(α_P + α_10)(α_P - α_10) = 0` and `(α_0 + α_1)² = 0`. -/
theorem unconstrained_cl13_zero_divisor_and_nilpotent :
    (alpha_P + alpha_10 ≠ 0) ∧ (alpha_P - alpha_10 ≠ 0) ∧
    ((alpha_P + alpha_10) * (alpha_P - alpha_10) = 0) ∧
    (alpha_0 + alpha_1 ≠ 0) ∧
    ((alpha_0 + alpha_1) * (alpha_0 + alpha_1) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hp := congrArg Clifford16.p h
    change (1 : ℝ) + 0 = 0 at hp
    norm_num at hp
  · intro h
    have hp := congrArg Clifford16.p h
    change (1 : ℝ) - 0 = 0 at hp
    norm_num at hp
  · change cliffMul (cliffAdd alpha_P alpha_10) (cliffSub alpha_P alpha_10) = cliffZero
    dsimp only [cliffMul, cliffAdd, cliffSub, cliffZero, mkG16, alpha_P, alpha_10]
    ext <;> norm_num
  · intro h
    have ha0 := congrArg Clifford16.a0 h
    change (1 : ℝ) + 0 = 0 at ha0
    norm_num at ha0
  · change cliffMul (cliffAdd alpha_0 alpha_1) (cliffAdd alpha_0 alpha_1) = cliffZero
    dsimp only [cliffMul, cliffAdd, cliffZero, mkG16, alpha_0, alpha_1]
    ext <;> norm_num

/-- Canonical 16-element indexing of the real spacetime basis `{α_A}` (Appendix A.1.3). -/
def basisUnit (k : Fin 16) : Clifford16 :=
  match k.val with
  | 0  => alpha_P
  | 1  => alpha_0
  | 2  => alpha_1
  | 3  => alpha_2
  | 4  => alpha_3
  | 5  => alpha_10
  | 6  => alpha_20
  | 7  => alpha_30
  | 8  => alpha_23
  | 9  => alpha_31
  | 10 => alpha_12
  | 11 => alpha_123
  | 12 => alpha_023
  | 13 => alpha_031
  | 14 => alpha_012
  | 15 => alpha_0123
  | _  => alpha_P

/-- Asymmetric `6 : 10` self-square signature of the 16 unit forms (`+1` for 6 elements, `-1` for 10). -/
def basisSquareSign (k : Fin 16) : ℝ :=
  match k.val with
  | 0  => 1
  | 1  => 1
  | 2  => -1
  | 3  => -1
  | 4  => -1
  | 5  => 1
  | 6  => 1
  | 7  => 1
  | 8  => -1
  | 9  => -1
  | 10 => -1
  | 11 => 1
  | 12 => -1
  | 13 => -1
  | 14 => -1
  | 15 => -1
  | _  => 1

/-- Multiplicative inverse of each individual unit spacetime form under Absolute Relativity
    (`α_A⁻¹ = +α_A` on `S_+`, `α_A⁻¹ = -α_A` on `S_-`). -/
def basisInverse (k : Fin 16) : Clifford16 :=
  (basisSquareSign k) • (basisUnit k)

private lemma one_smul_alphaP : (1 : ℝ) • alpha_P = alpha_P := by
  rw [c_smul_def]; dsimp only [cliffSmul, mkG16, alpha_P]; ext <;> norm_num

private lemma neg_one_smul_alphaP : (-1 : ℝ) • alpha_P = -alpha_P := by
  rw [c_smul_def, c_neg_def]; dsimp only [cliffSmul, cliffNeg, mkG16, alpha_P]; ext <;> norm_num

private lemma basisUnit_sq (k : Fin 16) :
    basisUnit k * basisUnit k = (basisSquareSign k) • alpha_P := by
  obtain ⟨h0, h1, h5, h6, h7, h11⟩ := basis_squares_six_positive
  obtain ⟨h2, h3, h4, h8, h9, h10, h12, h13, h14, h15⟩ := basis_squares_ten_negative
  rcases k with ⟨k, hk⟩
  match k with
  | 0  => change alpha_P * alpha_P = (1 : ℝ) • alpha_P; rw [h0, one_smul_alphaP]
  | 1  => change alpha_0 * alpha_0 = (1 : ℝ) • alpha_P; rw [h1, one_smul_alphaP]
  | 2  => change alpha_1 * alpha_1 = (-1 : ℝ) • alpha_P; rw [h2, neg_one_smul_alphaP]
  | 3  => change alpha_2 * alpha_2 = (-1 : ℝ) • alpha_P; rw [h3, neg_one_smul_alphaP]
  | 4  => change alpha_3 * alpha_3 = (-1 : ℝ) • alpha_P; rw [h4, neg_one_smul_alphaP]
  | 5  => change alpha_10 * alpha_10 = (1 : ℝ) • alpha_P; rw [h5, one_smul_alphaP]
  | 6  => change alpha_20 * alpha_20 = (1 : ℝ) • alpha_P; rw [h6, one_smul_alphaP]
  | 7  => change alpha_30 * alpha_30 = (1 : ℝ) • alpha_P; rw [h7, one_smul_alphaP]
  | 8  => change alpha_23 * alpha_23 = (-1 : ℝ) • alpha_P; rw [h8, neg_one_smul_alphaP]
  | 9  => change alpha_31 * alpha_31 = (-1 : ℝ) • alpha_P; rw [h9, neg_one_smul_alphaP]
  | 10 => change alpha_12 * alpha_12 = (-1 : ℝ) • alpha_P; rw [h10, neg_one_smul_alphaP]
  | 11 => change alpha_123 * alpha_123 = (1 : ℝ) • alpha_P; rw [h11, one_smul_alphaP]
  | 12 => change alpha_023 * alpha_023 = (-1 : ℝ) • alpha_P; rw [h12, neg_one_smul_alphaP]
  | 13 => change alpha_031 * alpha_031 = (-1 : ℝ) • alpha_P; rw [h13, neg_one_smul_alphaP]
  | 14 => change alpha_012 * alpha_012 = (-1 : ℝ) • alpha_P; rw [h14, neg_one_smul_alphaP]
  | 15 => change alpha_0123 * alpha_0123 = (-1 : ℝ) • alpha_P; rw [h15, neg_one_smul_alphaP]
  | _ + 16 => omega

private lemma basisUnit_dag_eq (k : Fin 16) :
    dag (basisUnit k) = (basisSquareSign k) • (basisUnit k) := by
  rcases k with ⟨k, hk⟩
  match k with
  | 0  => change dag alpha_P = (1 : ℝ) • alpha_P; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_P]; ext <;> norm_num
  | 1  => change dag alpha_0 = (1 : ℝ) • alpha_0; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_0]; ext <;> norm_num
  | 2  => change dag alpha_1 = (-1 : ℝ) • alpha_1; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_1]; ext <;> norm_num
  | 3  => change dag alpha_2 = (-1 : ℝ) • alpha_2; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_2]; ext <;> norm_num
  | 4  => change dag alpha_3 = (-1 : ℝ) • alpha_3; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_3]; ext <;> norm_num
  | 5  => change dag alpha_10 = (1 : ℝ) • alpha_10; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_10]; ext <;> norm_num
  | 6  => change dag alpha_20 = (1 : ℝ) • alpha_20; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_20]; ext <;> norm_num
  | 7  => change dag alpha_30 = (1 : ℝ) • alpha_30; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_30]; ext <;> norm_num
  | 8  => change dag alpha_23 = (-1 : ℝ) • alpha_23; rw [c_smul_def]; dsimp only [dag, cliffSmul, alpha_23]; ext <;> norm_num
  | 9  => change dag alpha_31 = (-1 : ℝ) • alpha_31; rw [c_smul_def]; dsimp only [dag, cliffSmul, alpha_31]; ext <;> norm_num
  | 10 => change dag alpha_12 = (-1 : ℝ) • alpha_12; rw [c_smul_def]; dsimp only [dag, cliffSmul, alpha_12]; ext <;> norm_num
  | 11 => change dag alpha_123 = (1 : ℝ) • alpha_123; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_123]; ext <;> norm_num
  | 12 => change dag alpha_023 = (-1 : ℝ) • alpha_023; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_023]; ext <;> norm_num
  | 13 => change dag alpha_031 = (-1 : ℝ) • alpha_031; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_031]; ext <;> norm_num
  | 14 => change dag alpha_012 = (-1 : ℝ) • alpha_012; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_012]; ext <;> norm_num
  | 15 => change dag alpha_0123 = (-1 : ℝ) • alpha_0123; rw [c_smul_def]; dsimp only [dag, cliffSmul, mkG16, alpha_0123]; ext <;> norm_num
  | _ + 16 => omega

/-- Theorem (Sections 2.4.2, 2.5.1, & A.4.3): Under Wittgensteinian prohibition against bare
    cross-form sums, every individual unit basis form `α_A` is unconditionally invertible
    (`α_A · α_A⁻¹ = α_P`) and satisfies `α_A · α_A† = α_P`. -/
theorem unit_basis_nonsingular_inversion (k : Fin 16) :
    basisUnit k * basisInverse k = alpha_P ∧
    basisInverse k * basisUnit k = alpha_P ∧
    basisUnit k * dag (basisUnit k) = alpha_P := by
  have hsq : basisSquareSign k * basisSquareSign k = 1 := by
    rcases k with ⟨k, hk⟩
    match k with
    | 0 | 1 | 5 | 6 | 7 | 11 => change (1 : ℝ) * 1 = 1; norm_num
    | 2 | 3 | 4 | 8 | 9 | 10 | 12 | 13 | 14 | 15 => change (-1 : ℝ) * (-1) = 1; norm_num
    | _ + 16 => omega
  have h_prod : basisUnit k * basisInverse k = alpha_P := by
    dsimp only [basisInverse]
    rw [cliff_mul_smul_right, basisUnit_sq k, cliff_smul_smul, hsq, one_smul_alphaP]
  have h_comm : basisInverse k * basisUnit k = alpha_P := by
    dsimp only [basisInverse]
    rw [cliff_mul_smul_left, ← cliff_mul_smul_right]
    exact h_prod
  refine ⟨h_prod, h_comm, ?_⟩
  rw [basisUnit_dag_eq k]
  exact h_prod

-- ============================================================================
-- SECTION 2: CAYLEY PARITY, SPIN+(1,3) INVARIANCE OF α_0123 & QUATERNIONS
-- ============================================================================

/-- Odd-grade multivector subspace (`A_4 ⊕ T_4`, Grades 1 and 3). -/
def IsOddClifford16 (x : Clifford16) : Prop :=
  x.p = 0 ∧ x.e1 = 0 ∧ x.e2 = 0 ∧ x.e3 = 0 ∧
  x.b23 = 0 ∧ x.b31 = 0 ∧ x.b12 = 0 ∧ x.q = 0

/-- Grade-2 bi-vector subspace (`F_6`, boost and rotation generators of `Spin+(1,3)`). -/
def IsGrade2Bivector (x : Clifford16) : Prop :=
  x.p = 0 ∧ x.a0 = 0 ∧ x.a1 = 0 ∧ x.a2 = 0 ∧ x.a3 = 0 ∧
  x.t0 = 0 ∧ x.t1 = 0 ∧ x.t2 = 0 ∧ x.t3 = 0 ∧ x.q = 0

/-- Theorem (Appendix A.2.1): The real 4-volume quadri-vector `α_0123` commutes identically
    with every even-grade element (including all `Spin+(1,3)` Grade-2 bi-vectors) and
    anti-commutes with every odd-grade element. -/
theorem alpha0123_commutes_even (x : Clifford16) (hx : IsEvenClifford16 x) :
    alpha_0123 * x = x * alpha_0123 := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  change cliffMul alpha_0123 x = cliffMul x alpha_0123
  dsimp only [cliffMul, mkG16, alpha_0123]
  ext <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7] <;> ring

theorem alpha0123_anticommutes_odd (x : Clifford16) (hx : IsOddClifford16 x) :
    alpha_0123 * x = -(x * alpha_0123) := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  change cliffMul alpha_0123 x = cliffNeg (cliffMul x alpha_0123)
  dsimp only [cliffMul, cliffNeg, mkG16, alpha_0123]
  ext <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7] <;> ring

/-- Theorem (Sections 2.6.1 & 3.2.1): `α_0123` is strictly invariant under all continuous
    proper Lorentz boosts and rotations `R ∈ Spin+(1,3)` (`R · α_0123 · R⁻¹ = α_0123`). -/
theorem alpha0123_lorentz_spin_invariant (R R_inv : Clifford16)
    (h_even : IsEvenClifford16 R) (h_inv : R * R_inv = alpha_P) :
    (R * alpha_0123) * R_inv = alpha_0123 := by
  rw [← alpha0123_commutes_even R h_even, clifford16_mul_assoc, h_inv, mul_alpha_P]

/-- Theorem (Appendix A.5.1): Spatial bi-vectors `{α_23, α_31, α_12}` form a closed real
    quaternion subalgebra `ℍ ≃ spin(3)` without abstract complex scalars. -/
theorem spatial_bivectors_quaternion_closure :
    alpha_23 * alpha_31 = alpha_12 ∧
    alpha_31 * alpha_12 = alpha_23 ∧
    alpha_12 * alpha_23 = alpha_31 ∧
    alpha_31 * alpha_23 = -alpha_12 ∧
    alpha_12 * alpha_31 = -alpha_23 ∧
    alpha_23 * alpha_12 = -alpha_31 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [c_mul_def, c_neg_def]
     dsimp only [cliffMul, cliffNeg, alpha_23, alpha_31, alpha_12]
     ext <;> norm_num)

/-- Theorem (Appendix A.3.1): Representative Poynting and odd/even Cayley table identities. -/
theorem cayley_representative_identities :
    alpha_20 * alpha_12 = alpha_10 ∧
    alpha_30 * alpha_31 = -alpha_10 ∧
    alpha_0123 * alpha_123 = alpha_0 ∧
    alpha_123 * alpha_0123 = -alpha_0 ∧
    alpha_0123 * alpha_10 = -alpha_23 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [c_mul_def, c_neg_def]
     dsimp only [cliffMul, cliffNeg, mkG16, alpha_20, alpha_12, alpha_10, alpha_30,
       alpha_31, alpha_0123, alpha_123, alpha_0, alpha_23]
     ext <;> norm_num)

-- ============================================================================
-- SECTION 3: FULL 16-COMPONENT REAL i-TURN ACTION & HYPERCOMPLEX PHOTON
-- ============================================================================

/-- Theorem (Section 3.3.2): Complete grade-by-grade action of `exp(α_0123 · π/2) = α_0123`
    on the full 16-component `G_16` field: swaps `p-vot ↔ q-vot` (`P, Q ↦ -Q, P`),
    executes Hodge duality (`E, B ↦ -B, E`), and exchanges `v-vot ↔ t-vot` (`A, T ↦ T, -A`). -/
theorem alpha0123_full_G16_action
    (P A0 A1 A2 A3 E1 E2 E3 B1 B2 B3 T0 T1 T2 T3 Q : ℝ) :
    expAlpha0123 (Real.pi / 2) * mkG16 P A0 A1 A2 A3 E1 E2 E3 B1 B2 B3 T0 T1 T2 T3 Q =
      mkG16 (-Q) T0 T1 T2 T3 (-B1) (-B2) (-B3) E1 E2 E3 (-A0) (-A1) (-A2) (-A3) P := by
  rw [real_iTurn_quarter, c_mul_def]
  dsimp only [cliffMul, mkG16, alpha_0123]
  ext <;> ring

/-- Real hypercomplex wave argument `Θ(z,t) = (k·z·α_3 - ω·t·α_0) · α_012` from
    Williamson's photon solution `F_L = F W` (Section 3.2.3). -/
def realPhotonWaveArg (k w z t : ℝ) : Clifford16 :=
  ((k * z) • alpha_3 - (w * t) • alpha_0) * alpha_012

/-- Theorem (Section 3.2.3): Explicit real-algebra reduction of `Θ(z,t)` and its exact
    90° phase-lock rotation on the circular photon transverse basis `(α_10 + α_31)` and
    `(α_23 - α_20)` without scalar `i = √(-1)`. -/
theorem real_photon_wave_rotation (k w z t : ℝ) :
    alpha_3 * alpha_012 = -alpha_0123 ∧
    alpha_0 * alpha_012 = alpha_12 ∧
    realPhotonWaveArg k w z t = -(k * z) • alpha_0123 - (w * t) • alpha_12 ∧
    (alpha_10 + alpha_31) * realPhotonWaveArg k w z t =
      (k * z - w * t) • (alpha_23 - alpha_20) ∧
    (alpha_23 - alpha_20) * realPhotonWaveArg k w z t =
      -(k * z - w * t) • (alpha_10 + alpha_31) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [c_mul_def, c_neg_def]
    dsimp only [cliffMul, cliffNeg, mkG16, alpha_3, alpha_012, alpha_0123]
    ext <;> norm_num
  · rw [c_mul_def]
    dsimp only [cliffMul, mkG16, alpha_0, alpha_012, alpha_12]
    ext <;> norm_num
  · dsimp only [realPhotonWaveArg]
    change cliffMul (cliffSub (cliffSmul (k * z) alpha_3) (cliffSmul (w * t) alpha_0)) alpha_012 =
      cliffSub (cliffSmul (-(k * z)) alpha_0123) (cliffSmul (w * t) alpha_12)
    dsimp only [cliffMul, cliffSub, cliffSmul, mkG16, alpha_3, alpha_0, alpha_012, alpha_0123, alpha_12]
    ext <;> ring
  · dsimp only [realPhotonWaveArg]
    change cliffMul (cliffAdd alpha_10 alpha_31)
        (cliffMul (cliffSub (cliffSmul (k * z) alpha_3) (cliffSmul (w * t) alpha_0)) alpha_012) =
      cliffSmul (k * z - w * t) (cliffSub alpha_23 alpha_20)
    dsimp only [cliffMul, cliffAdd, cliffSub, cliffSmul, mkG16,
      alpha_10, alpha_31, alpha_3, alpha_0, alpha_012, alpha_23, alpha_20]
    ext <;> ring
  · dsimp only [realPhotonWaveArg]
    change cliffMul (cliffSub alpha_23 alpha_20)
        (cliffMul (cliffSub (cliffSmul (k * z) alpha_3) (cliffSmul (w * t) alpha_0)) alpha_012) =
      cliffSmul (-(k * z - w * t)) (cliffAdd alpha_10 alpha_31)
    dsimp only [cliffMul, cliffAdd, cliffSub, cliffSmul, mkG16,
      alpha_23, alpha_20, alpha_3, alpha_0, alpha_012, alpha_10, alpha_31]
    ext <;> ring

-- ============================================================================
-- SECTION 4: REAL 720° SPINORS, CHIRAL PROJECTORS, su(2)_L & V_3 NEUTRALITY
-- ============================================================================

/-- Unit spatial bi-vector plane `B̂_n = n₁ α_23 + n₂ α_31 + n₃ α_12` (Section 3.4.2). -/
def unitSpatialBivector (n1 n2 n3 : ℝ) : Clifford16 :=
  n1 • alpha_23 + n2 • alpha_31 + n3 • alpha_12

/-- Theorem (Section 3.4.2): Every normalized spatial bi-vector plane squares to `-α_P`. -/
theorem unit_spatial_bivector_sq_neg_one (n1 n2 n3 : ℝ)
    (h_unit : n1^2 + n2^2 + n3^2 = 1) :
    unitSpatialBivector n1 n2 n3 * unitSpatialBivector n1 n2 n3 = -alpha_P := by
  dsimp only [unitSpatialBivector]
  change cliffMul
      (cliffAdd (cliffAdd (cliffSmul n1 alpha_23) (cliffSmul n2 alpha_31)) (cliffSmul n3 alpha_12))
      (cliffAdd (cliffAdd (cliffSmul n1 alpha_23) (cliffSmul n2 alpha_31)) (cliffSmul n3 alpha_12)) =
    cliffNeg alpha_P
  dsimp only [cliffMul, cliffAdd, cliffSmul, cliffNeg, mkG16, alpha_23, alpha_31, alpha_12, alpha_P]
  ext <;> simp only [] <;> first | ring1 | linear_combination -h_unit

/-- Real `Spin+(1,3)` spatial rotation rotor `R_n(θ) = cos(θ/2) α_P - sin(θ/2) B̂_n`. -/
def spinorRotor (n1 n2 n3 theta : ℝ) : Clifford16 :=
  (Real.cos (theta / 2)) • alpha_P - (Real.sin (theta / 2)) • unitSpatialBivector n1 n2 n3

/-- Theorem (Section 3.4.2): Real spatial spinor rotors satisfy group composition,
    invert sign at `360°` (`R(2π) = -α_P`, Knot 3 mirror), and restore `+α_P` at `720°` (`4π`). -/
theorem spinorRotor_add (n1 n2 n3 th1 th2 : ℝ) (h_unit : n1^2 + n2^2 + n3^2 = 1) :
    spinorRotor n1 n2 n3 th1 * spinorRotor n1 n2 n3 th2 =
      spinorRotor n1 n2 n3 (th1 + th2) := by
  have h_half : (th1 + th2) / 2 = th1 / 2 + th2 / 2 := by ring
  dsimp only [spinorRotor, unitSpatialBivector]
  rw [h_half, Real.cos_add, Real.sin_add]
  change cliffMul
      (cliffSub (cliffSmul (Real.cos (th1 / 2)) alpha_P)
        (cliffSmul (Real.sin (th1 / 2)) (cliffAdd (cliffAdd (cliffSmul n1 alpha_23) (cliffSmul n2 alpha_31)) (cliffSmul n3 alpha_12))))
      (cliffSub (cliffSmul (Real.cos (th2 / 2)) alpha_P)
        (cliffSmul (Real.sin (th2 / 2)) (cliffAdd (cliffAdd (cliffSmul n1 alpha_23) (cliffSmul n2 alpha_31)) (cliffSmul n3 alpha_12)))) =
      cliffSub (cliffSmul (Real.cos (th1 / 2) * Real.cos (th2 / 2) - Real.sin (th1 / 2) * Real.sin (th2 / 2)) alpha_P)
        (cliffSmul (Real.sin (th1 / 2) * Real.cos (th2 / 2) + Real.cos (th1 / 2) * Real.sin (th2 / 2))
          (cliffAdd (cliffAdd (cliffSmul n1 alpha_23) (cliffSmul n2 alpha_31)) (cliffSmul n3 alpha_12)))
  dsimp only [cliffMul, cliffSub, cliffAdd, cliffSmul, mkG16, alpha_P, alpha_23, alpha_31, alpha_12]
  ext <;> simp only [] <;> first | ring1 | linear_combination -(Real.sin (th1 / 2) * Real.sin (th2 / 2)) * h_unit

theorem spinorRotor_360_inversion (n1 n2 n3 : ℝ) :
    spinorRotor n1 n2 n3 (2 * Real.pi) = -alpha_P := by
  dsimp only [spinorRotor, unitSpatialBivector]
  have h_pi : 2 * Real.pi / 2 = Real.pi := by ring
  rw [h_pi, Real.cos_pi, Real.sin_pi]
  change cliffSub (cliffSmul (-1) alpha_P)
      (cliffSmul 0 (cliffAdd (cliffAdd (cliffSmul n1 alpha_23) (cliffSmul n2 alpha_31)) (cliffSmul n3 alpha_12))) =
    cliffNeg alpha_P
  dsimp only [cliffSub, cliffAdd, cliffSmul, cliffNeg, mkG16, alpha_P, alpha_23, alpha_31, alpha_12]
  ext <;> ring

theorem spinorRotor_720_identity (n1 n2 n3 : ℝ) :
    spinorRotor n1 n2 n3 (4 * Real.pi) = alpha_P := by
  dsimp only [spinorRotor, unitSpatialBivector]
  have h_2pi : 4 * Real.pi / 2 = 2 * Real.pi := by ring
  rw [h_2pi, Real.cos_two_pi, Real.sin_two_pi]
  change cliffSub (cliffSmul 1 alpha_P)
      (cliffSmul 0 (cliffAdd (cliffAdd (cliffSmul n1 alpha_23) (cliffSmul n2 alpha_31)) (cliffSmul n3 alpha_12))) =
    alpha_P
  dsimp only [cliffSub, cliffAdd, cliffSmul, mkG16, alpha_P, alpha_23, alpha_31, alpha_12]
  ext <;> ring

/-- Real Clifford chiral involution `γ̂_5(x) = α_0123 · x · α_12` replacing complex
    `γ⁵ = i γ⁰γ¹γ²γ³` (Sections 5.2.2 & A.5.2). -/
def realGamma5 (x : Clifford16) : Clifford16 :=
  alpha_0123 * x * alpha_12

/-- Real left-handed and right-handed chiral projectors (`P̂_L, P̂_R`). -/
def realProjectorL (x : Clifford16) : Clifford16 :=
  (1 / 2 : ℝ) • (x - realGamma5 x)

def realProjectorR (x : Clifford16) : Clifford16 :=
  (1 / 2 : ℝ) • (x + realGamma5 x)

/-- Theorem (Sections 5.2.2 & A.5.2): `γ̂_5² = Id` across all 16 components, and `P̂_L, P̂_R`
    form a complete, orthogonal, idempotent chiral decomposition without complex `i`. -/
theorem real_gamma5_involutive (x : Clifford16) :
    realGamma5 (realGamma5 x) = x := by
  dsimp only [realGamma5]
  rw [clifford16_mul_assoc alpha_0123 ((alpha_0123 * x) * alpha_12) alpha_12,
      clifford16_mul_assoc (alpha_0123 * x) alpha_12 alpha_12,
      alpha_12_sq, mul_neg_right, mul_alpha_P, mul_neg_right,
      ← clifford16_mul_assoc, alpha_0123_sq, neg_mul_left, alpha_P_mul, neg_neg_cliff]

private lemma realGamma5_add (a b : Clifford16) :
    realGamma5 (a + b) = realGamma5 a + realGamma5 b := by
  dsimp only [realGamma5]
  rw [cliff_mul_add_left, cliff_mul_add_right]

private lemma realGamma5_sub (a b : Clifford16) :
    realGamma5 (a - b) = realGamma5 a - realGamma5 b := by
  dsimp only [realGamma5]
  rw [cliff_mul_sub_left, cliff_mul_sub_right]

private lemma realGamma5_smul (r : ℝ) (a : Clifford16) :
    realGamma5 (r • a) = r • realGamma5 a := by
  dsimp only [realGamma5]
  rw [cliff_mul_smul_right, cliff_mul_smul_left]

theorem real_chiral_projectors_complete_orthogonal_idempotent (x : Clifford16) :
    realProjectorL x + realProjectorR x = x ∧
    realProjectorL (realProjectorL x) = realProjectorL x ∧
    realProjectorR (realProjectorR x) = realProjectorR x ∧
    realProjectorL (realProjectorR x) = 0 ∧
    realProjectorR (realProjectorL x) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [realProjectorL, realProjectorR]
    simp only [c_add_def, c_sub_def, c_smul_def]
    dsimp only [cliffAdd, cliffSub, cliffSmul]
    ext <;> ring
  · dsimp only [realProjectorL]
    rw [realGamma5_smul, realGamma5_sub, real_gamma5_involutive]
    simp only [c_sub_def, c_smul_def]
    dsimp only [cliffSub, cliffSmul]
    ext <;> ring
  · dsimp only [realProjectorR]
    rw [realGamma5_smul, realGamma5_add, real_gamma5_involutive]
    simp only [c_add_def, c_smul_def]
    dsimp only [cliffAdd, cliffSmul]
    ext <;> ring
  · dsimp only [realProjectorL, realProjectorR]
    rw [realGamma5_smul, realGamma5_add, real_gamma5_involutive]
    simp only [c_sub_def, c_add_def, c_smul_def, c_zero_def]
    dsimp only [cliffSub, cliffAdd, cliffSmul, cliffZero]
    ext <;> ring
  · dsimp only [realProjectorR, realProjectorL]
    rw [realGamma5_smul, realGamma5_sub, real_gamma5_involutive]
    simp only [c_add_def, c_sub_def, c_smul_def, c_zero_def]
    dsimp only [cliffAdd, cliffSub, cliffSmul, cliffZero]
    ext <;> ring

/-- Theorem (Sections 2.6.2 & 5.2.2): The three spatial spin tri-vectors `{½ α_023, ½ α_031, ½ α_012}`
    of the `t-vot` sector close onto the `su(2)_L` algebra projected by `α_0`:
    `[½ α_0ij, ½ α_0jk] = ½ α_ij = α_0 · (½ α_0ij')`. -/
theorem su2_spin_trivector_commutators :
    let T1 := (1 / 2 : ℝ) • alpha_023
    let T2 := (1 / 2 : ℝ) • alpha_031
    let T3 := (1 / 2 : ℝ) • alpha_012
    T1 * T2 - T2 * T1 = alpha_0 * T3 ∧
    T2 * T3 - T3 * T2 = alpha_0 * T1 ∧
    T3 * T1 - T1 * T3 = alpha_0 * T2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [c_sub_def, c_mul_def, c_smul_def]
     dsimp only [cliffSub, cliffMul, cliffSmul, mkG16,
       alpha_0, alpha_023, alpha_031, alpha_012]
     ext <;> norm_num)

/-- Real `120°` planar rotor `R_V3(θ) = cos(θ) α_P + sin(θ) B̂_n` on Cairo `V_3` nodes
    (Sections 3.4.3, 4.6.2, & 6.4.2). -/
def planarRotorV3 (n1 n2 n3 theta : ℝ) : Clifford16 :=
  (Real.cos theta) • alpha_P + (Real.sin theta) • unitSpatialBivector n1 n2 n3

/-- Theorem (Sections 4.6.2 & 6.4.2 — Real `V_3` Color Neutrality Without `e^{i2π/3}`):
    Summing the three `120°`-separated real rotors `R_V3(0) + R_V3(2π/3) + R_V3(4π/3)`
    cancels identically to `0`, and sandwich-conjugating any coplanar `V_3` tension vector
    `u₁ α_1 + u₂ α_2` by `120°` rotations in the `α_12` plane cancels identically to `0`. -/
theorem cairo_V3_real_rotor_neutrality (n1 n2 n3 : ℝ) :
    planarRotorV3 n1 n2 n3 0 +
    planarRotorV3 n1 n2 n3 (2 * Real.pi / 3) +
    planarRotorV3 n1 n2 n3 (4 * Real.pi / 3) = 0 := by
  have hcos_23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_sub, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  have hcos_43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
      Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, hcos_23]
    ring
  have hsin_43 : Real.sin (4 * Real.pi / 3) = -Real.sin (2 * Real.pi / 3) := by
    rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
      Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi]
    ring
  dsimp only [planarRotorV3, unitSpatialBivector]
  rw [Real.cos_zero, Real.sin_zero, hcos_23, hcos_43, hsin_43]
  change cliffAdd (cliffAdd
      (cliffAdd (cliffSmul 1 alpha_P)
        (cliffSmul 0 (cliffAdd (cliffAdd (cliffSmul n1 alpha_23) (cliffSmul n2 alpha_31)) (cliffSmul n3 alpha_12))))
      (cliffAdd (cliffSmul (-1 / 2) alpha_P)
        (cliffSmul (Real.sin (2 * Real.pi / 3)) (cliffAdd (cliffAdd (cliffSmul n1 alpha_23) (cliffSmul n2 alpha_31)) (cliffSmul n3 alpha_12)))))
      (cliffAdd (cliffSmul (-1 / 2) alpha_P)
        (cliffSmul (-Real.sin (2 * Real.pi / 3)) (cliffAdd (cliffAdd (cliffSmul n1 alpha_23) (cliffSmul n2 alpha_31)) (cliffSmul n3 alpha_12)))) =
    cliffZero
  dsimp only [cliffAdd, cliffSmul, cliffZero, mkG16, alpha_P, alpha_23, alpha_31, alpha_12]
  ext <;> ring

private lemma spinorRotor_001_eval (theta : ℝ) :
    spinorRotor 0 0 1 theta = (Real.cos (theta / 2)) • alpha_P - (Real.sin (theta / 2)) • alpha_12 := by
  dsimp only [spinorRotor, unitSpatialBivector]
  simp only [c_sub_def, c_add_def, c_smul_def]
  dsimp only [cliffSub, cliffAdd, cliffSmul, mkG16, alpha_P, alpha_23, alpha_31, alpha_12]
  ext <;> ring

private lemma sandwich_alpha12 (c s u1 u2 : ℝ) :
    let R := c • alpha_P - s • alpha_12
    R * (u1 • alpha_1 + u2 • alpha_2) * dag R =
      ((c^2 - s^2) * u1 + 2 * c * s * u2) • alpha_1 +
      ((c^2 - s^2) * u2 - 2 * c * s * u1) • alpha_2 := by
  dsimp only
  simp only [c_mul_def, c_sub_def, c_add_def, c_smul_def]
  dsimp only [cliffMul, cliffSub, cliffAdd, cliffSmul, dag, mkG16,
    alpha_P, alpha_1, alpha_2, alpha_12]
  ext <;> ring

theorem cairo_V3_sandwich_vector_neutrality (u1 u2 : ℝ) :
    let u0 := u1 • alpha_1 + u2 • alpha_2
    let R0 := spinorRotor 0 0 1 0
    let R1 := spinorRotor 0 0 1 (2 * Real.pi / 3)
    let R2 := spinorRotor 0 0 1 (4 * Real.pi / 3)
    (R0 * u0 * dag R0) + (R1 * u0 * dag R1) + (R2 * u0 * dag R2) = 0 := by
  have hcos_13 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hcos_23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_sub, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  have hsin_23 : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_sub, Real.cos_pi, Real.sin_pi]
    ring
  have h_trig : Real.cos (Real.pi / 3)^2 + Real.sin (Real.pi / 3)^2 = 1 :=
    Real.cos_sq_add_sin_sq (Real.pi / 3)
  have h_sin_sq : Real.sin (Real.pi / 3)^2 = 3 / 4 := by
    rw [hcos_13] at h_trig
    linarith
  dsimp only
  rw [spinorRotor_001_eval 0, spinorRotor_001_eval (2 * Real.pi / 3),
      spinorRotor_001_eval (4 * Real.pi / 3)]
  rw [show (0 : ℝ) / 2 = 0 by ring, show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring,
      show (4 * Real.pi / 3) / 2 = 2 * Real.pi / 3 by ring,
      Real.cos_zero, Real.sin_zero, hcos_13, hcos_23, hsin_23]
  rw [sandwich_alpha12 1 0 u1 u2,
      sandwich_alpha12 (1 / 2) (Real.sin (Real.pi / 3)) u1 u2,
      sandwich_alpha12 (-1 / 2) (Real.sin (Real.pi / 3)) u1 u2]
  simp only [c_add_def, c_smul_def, c_zero_def]
  dsimp only [cliffAdd, cliffSmul, cliffZero, mkG16, alpha_1, alpha_2]
  ext <;> simp only [h_sin_sq] <;> ring

-- ============================================================================
-- SECTION 5: FULL 16-COMPONENT ENERGY-MOMENTUM & DUAL FORCE-FREE EQUATIONS
-- ============================================================================

/-- Theorem (Appendix C.3.1): Complete 16-component Hermitian energy-momentum multivector
    `M = ½ G_16 G_16†`. All 10 anti-Hermitian components cancel identically, leaving exact
    densities `(u_tot, Π_0, Π, K_123)` across the 6 positive-square basis blades. -/
theorem energy_momentum_16_component
    (P A0 A1 A2 A3 E1 E2 E3 B1 B2 B3 T0 T1 T2 T3 Q : ℝ) :
    let G := mkG16 P A0 A1 A2 A3 E1 E2 E3 B1 B2 B3 T0 T1 T2 T3 Q
    let u_tot := (1 / 2 : ℝ) * (P^2 + A0^2 + A1^2 + A2^2 + A3^2 +
                                E1^2 + E2^2 + E3^2 + B1^2 + B2^2 + B3^2 +
                                T0^2 + T1^2 + T2^2 + T3^2 + Q^2)
    let Pi0 := P * A0 - (A1 * E1 + A2 * E2 + A3 * E3) -
               (B1 * T1 + B2 * T2 + B3 * T3) + T0 * Q
    let Pi1 := (E2 * B3 - E3 * B2) + P * E1 + A0 * A1 - (A2 * T3 - A3 * T2) + Q * B1 + T0 * T1
    let Pi2 := (E3 * B1 - E1 * B3) + P * E2 + A0 * A2 - (A3 * T1 - A1 * T3) + Q * B2 + T0 * T2
    let Pi3 := (E1 * B2 - E2 * B1) + P * E3 + A0 * A3 - (A1 * T2 - A2 * T1) + Q * B3 + T0 * T3
    let K123 := P * T0 - A0 * Q + (A1 * B1 + A2 * B2 + A3 * B3) -
                (E1 * T1 + E2 * T2 + E3 * T3)
    (1 / 2 : ℝ) • (G * dag G) =
      mkG16 u_tot Pi0 0 0 0 Pi1 Pi2 Pi3 0 0 0 K123 0 0 0 0 := by
  dsimp only
  rw [c_smul_def, c_mul_def]
  dsimp only [cliffSmul, cliffMul, dag, mkG16]
  ext <;> ring

/-- Jet of partial derivatives of the Hermitian energy-momentum tensor `M = ½ G_16 G_16†`. -/
structure HermitianMJet where
  u0   : ℝ
  u1   : ℝ
  u2   : ℝ
  u3   : ℝ
  Pi00 : ℝ
  Pi01 : ℝ
  Pi02 : ℝ
  Pi03 : ℝ
  Pi10 : ℝ
  Pi11 : ℝ
  Pi12 : ℝ
  Pi13 : ℝ
  Pi20 : ℝ
  Pi21 : ℝ
  Pi22 : ℝ
  Pi23 : ℝ
  Pi30 : ℝ
  Pi31 : ℝ
  Pi32 : ℝ
  Pi33 : ℝ
  K0   : ℝ
  K1   : ℝ
  K2   : ℝ
  K3   : ℝ

def HermitianMJet.d0 (m : HermitianMJet) : Clifford16 :=
  mkG16 m.u0 m.Pi00 0 0 0 m.Pi10 m.Pi20 m.Pi30 0 0 0 m.K0 0 0 0 0

def HermitianMJet.d1 (m : HermitianMJet) : Clifford16 :=
  mkG16 m.u1 m.Pi01 0 0 0 m.Pi11 m.Pi21 m.Pi31 0 0 0 m.K1 0 0 0 0

def HermitianMJet.d2 (m : HermitianMJet) : Clifford16 :=
  mkG16 m.u2 m.Pi02 0 0 0 m.Pi12 m.Pi22 m.Pi32 0 0 0 m.K2 0 0 0 0

def HermitianMJet.d3 (m : HermitianMJet) : Clifford16 :=
  mkG16 m.u3 m.Pi03 0 0 0 m.Pi13 m.Pi23 m.Pi33 0 0 0 m.K3 0 0 0 0

/-- Theorem (Appendix C.3.2 — Non-Linear Force-Free Conservation `D_4(½ G_16 G_16†) = 0`):
    Unifies Poynting energy conservation (`∂_0 u + ∇·Π = 0`), force-free momentum balance
    (`∂_0 Π + ∇u = 0`), and higher-grade Poincaré shear/3-volume pressures (`∇×Π = 0`,
    `∇K_123 = 0`, `∂_0 K_123 = 0`). -/
theorem D4_hermitian_M_sixteen_equations (m : HermitianMJet) :
    applyD4 m.d0 m.d1 m.d2 m.d3 = 0 ↔
      (m.Pi00 = 0) ∧
      (m.u0 + m.Pi11 + m.Pi22 + m.Pi33 = 0) ∧
      (m.Pi10 + m.u1 = 0 ∧ m.Pi20 + m.u2 = 0 ∧ m.Pi30 + m.u3 = 0) ∧
      (m.Pi01 = 0 ∧ m.Pi02 = 0 ∧ m.Pi03 = 0) ∧
      (m.K1 = 0 ∧ m.K2 = 0 ∧ m.K3 = 0) ∧
      (m.Pi32 - m.Pi23 = 0 ∧ m.Pi13 - m.Pi31 = 0 ∧ m.Pi21 - m.Pi12 = 0) ∧
      (m.K0 = 0) := by
  have h_eval : applyD4 m.d0 m.d1 m.d2 m.d3 =
      ⟨m.Pi00,
       m.u0 + m.Pi11 + m.Pi22 + m.Pi33,
       -(m.Pi10 + m.u1),
       -(m.Pi20 + m.u2),
       -(m.Pi30 + m.u3),
       -m.Pi01,
       -m.Pi02,
       -m.Pi03,
       m.K1,
       m.K2,
       m.K3,
       0,
       -(m.Pi32 - m.Pi23),
       -(m.Pi13 - m.Pi31),
       -(m.Pi21 - m.Pi12),
       m.K0⟩ := by
    rw [applyD4_eval']
    dsimp only [HermitianMJet.d0, HermitianMJet.d1, HermitianMJet.d2, HermitianMJet.d3, mkG16]
    ext <;> ring
  rw [h_eval, c_zero_def]
  constructor
  · intro h
    have hp   := congrArg Clifford16.p h
    have ha0  := congrArg Clifford16.a0 h
    have ha1  := congrArg Clifford16.a1 h
    have ha2  := congrArg Clifford16.a2 h
    have ha3  := congrArg Clifford16.a3 h
    have he1  := congrArg Clifford16.e1 h
    have he2  := congrArg Clifford16.e2 h
    have he3  := congrArg Clifford16.e3 h
    have hb23 := congrArg Clifford16.b23 h
    have hb31 := congrArg Clifford16.b31 h
    have hb12 := congrArg Clifford16.b12 h
    have ht1  := congrArg Clifford16.t1 h
    have ht2  := congrArg Clifford16.t2 h
    have ht3  := congrArg Clifford16.t3 h
    have hq   := congrArg Clifford16.q h
    dsimp [cliffZero] at hp ha0 ha1 ha2 ha3 he1 he2 he3 hb23 hb31 hb12 ht1 ht2 ht3 hq
    refine ⟨hp, ha0, ⟨by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith⟩, ⟨hb23, hb31, hb12⟩,
      ⟨by linarith, by linarith, by linarith⟩, hq⟩
  · rintro ⟨h0, h1, ⟨h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9, h10⟩, ⟨h11, h12, h13⟩, h14⟩
    ext <;> dsimp [cliffZero] <;> linarith

/-- Theorem (Appendix C.3.3 — Direct Force-Free Balance `G_16 (D_4 G_16) = 0` in the
    Electromagnetic–Current Sector): Yields generalized Joule work, generalized Lorentz force
    density (`ρ_e E + J_e × B + ρ_m B + E × J_m = 0`), chiral volume balance, and
    spacetime rotational Poincaré shear torques (`α_0jk`). -/
theorem force_free_direct_em_sector
    (E1 E2 E3 B1 B2 B3 rhoe Je1 Je2 Je3 rhom Jm1 Jm2 Jm3 : ℝ) :
    let F := mkG16 0 0 0 0 0 E1 E2 E3 B1 B2 B3 0 0 0 0 0
    let L := mkG16 0 rhoe Je1 Je2 Je3 0 0 0 0 0 0 rhom Jm1 Jm2 Jm3 0
    F * L =
      mkG16 0
        ((E1 * Je1 + E2 * Je2 + E3 * Je3) + (B1 * Jm1 + B2 * Jm2 + B3 * Jm3))
        (rhoe * E1 + (Je2 * B3 - Je3 * B2) + rhom * B1 + (E2 * Jm3 - E3 * Jm2))
        (rhoe * E2 + (Je3 * B1 - Je1 * B3) + rhom * B2 + (E3 * Jm1 - E1 * Jm3))
        (rhoe * E3 + (Je1 * B2 - Je2 * B1) + rhom * B3 + (E1 * Jm2 - E2 * Jm1))
        0 0 0 0 0 0
        ((E1 * Jm1 + E2 * Jm2 + E3 * Jm3) - (B1 * Je1 + B2 * Je2 + B3 * Je3))
        (-rhoe * B1 + rhom * E1 - (E2 * Je3 - E3 * Je2) + (Jm2 * B3 - Jm3 * B2))
        (-rhoe * B2 + rhom * E2 - (E3 * Je1 - E1 * Je3) + (Jm3 * B1 - Jm1 * B3))
        (-rhoe * B3 + rhom * E3 - (E1 * Je2 - E2 * Je1) + (Jm1 * B2 - Jm2 * B1))
        0 := by
  dsimp only
  rw [c_mul_def]
  dsimp only [cliffMul, mkG16]
  ext <;> ring

-- ============================================================================
-- SECTION 6: DISCRETE CAIRO DEC EXTENSIONS (COCHAIN EQUATIONS & ENERGY)
-- ============================================================================

/-- Theorem (Section 6.1.3 & Appendix C.4.3): Discrete Cairo Dirac–Kähler equation
    `D_DEC G = 0` decomposes identically into the five grade-separated cochain equations
    spanning `C^0 ⊕ C^1 ⊕ C^2 ⊕ C^3 ⊕ C^4`. -/
theorem dec_diracKaehler_five_equations (K : DEC4Complex) (G : DECCochain16 K) :
    K.diracKaehler G = ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ ↔
      (K.delta1 G.c1 = fun _ => 0) ∧
      (decApply K.d0 G.c0 = K.delta2 G.c2) ∧
      (decApply K.d1 G.c1 = K.delta3 G.c3) ∧
      (decApply K.d2 G.c2 = K.delta4 G.c4) ∧
      (decApply K.d3 G.c3 = fun _ => 0) := by
  constructor
  · intro h
    have h0 := congrArg DECCochain16.c0 h
    have h1 := congrArg DECCochain16.c1 h
    have h2 := congrArg DECCochain16.c2 h
    have h3 := congrArg DECCochain16.c3 h
    have h4 := congrArg DECCochain16.c4 h
    dsimp only [DEC4Complex.diracKaehler] at h0 h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_, h4⟩
    · funext j; have := congrFun h0 j; linarith
    · funext j; have := congrFun h1 j; linarith
    · funext j; have := congrFun h2 j; linarith
    · funext j; have := congrFun h3 j; linarith
  · rintro ⟨h0, h1, h2, h3, h4⟩
    ext j
    · dsimp only [DEC4Complex.diracKaehler]; rw [congrFun h0 j]; ring
    · dsimp only [DEC4Complex.diracKaehler]; rw [congrFun h1 j]; ring
    · dsimp only [DEC4Complex.diracKaehler]; rw [congrFun h2 j]; ring
    · dsimp only [DEC4Complex.diracKaehler]; rw [congrFun h3 j]; ring
    · dsimp only [DEC4Complex.diracKaehler]; exact congrFun h4 j

/-- Theorem (Appendix C.4.3): On any `DEC4Complex`, the discrete magnetic–chiral current
    `J_m = d_2 F_6 ∈ C^3` is identically closed (`d_3 J_m = 0`). -/
theorem dec_magnetic_chiral_conservation (K : DEC4Complex) (F : Fin K.n2 → ℝ) :
    decApply K.d3 (decApply K.d2 F) = fun _ => 0 := by
  funext i
  dsimp only [decApply]
  have h_pull :
      finSum K.n3 (fun j => K.d3 i j * finSum K.n2 (fun m => K.d2 j m * F m)) =
      finSum K.n3 (fun j => finSum K.n2 (fun m => K.d3 i j * (K.d2 j m * F m))) := by
    congr 1
    funext j
    exact (finSum_smul K.n2 (K.d3 i j) (fun m => K.d2 j m * F m)).symm
  rw [h_pull, finSum_comm]
  have h_zero :
      finSum K.n2 (fun m => finSum K.n3 (fun j => K.d3 i j * (K.d2 j m * F m))) =
      finSum K.n2 (fun _ => 0) := by
    congr 1
    funext m
    have h_fac :
        finSum K.n3 (fun j => K.d3 i j * (K.d2 j m * F m)) =
        F m * finSum K.n3 (fun j => K.d3 i j * K.d2 j m) := by
      rw [← finSum_smul]
      congr 1
      funext j
      ring
    rw [h_fac, K.h_dd23 i m, mul_zero]
  rw [h_zero, finSum_zero]

/-- Theorem (Section 6.2.2–6.2.3): In the discrete Lorenz–Proca gauge (`P = -δ_1 A`, `F = d_1 A`),
    non-zero internal core rest-mass `P ≠ 0` preserves exact discrete Ward conservation
    `δ_1 (δ_2 F) = 0` identically across all Cairo tiles. -/
theorem dec_lorenz_proca_preserves_ward (K : DEC4Complex) (A : Fin K.n1 → ℝ) :
    let P := fun j => -(K.delta1 A j)
    let F := decApply K.d1 A
    (∀ j, P j = -(K.delta1 A j)) ∧ (K.delta1 (K.delta2 F) = fun _ => 0) :=
  ⟨fun _ => rfl, dec_ward_current_conservation K (decApply K.d1 A)⟩

/-- Total discrete Hodge energy functional `E_DEC[G] = ½ ∑_{k=0}^4 ⟨c_k, ★_k c_k⟩`
    (Appendix C.5.2). -/
def decEnergyFunctional (K : DEC4Complex) (G : DECCochain16 K) : ℝ :=
  (1 / 2 : ℝ) * (
    finSum K.n0 (fun i => K.star0 i * (G.c0 i)^2) +
    finSum K.n1 (fun i => K.star1 i * (G.c1 i)^2) +
    finSum K.n2 (fun i => K.star2 i * (G.c2 i)^2) +
    finSum K.n3 (fun i => K.star3 i * (G.c3 i)^2) +
    finSum K.n4 (fun i => K.star4 i * (G.c4 i)^2))

private lemma finSum_nonneg (n : ℕ) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    dsimp [finSum]
    exact add_nonneg (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

/-- Theorem (Appendix C.5.2): For positive Cairo Hodge star weights, the discrete cochain
    energy functional `E_DEC[G]` is strictly non-negative. -/
theorem decEnergyFunctional_nonneg (K : DEC4Complex) (G : DECCochain16 K) :
    0 ≤ decEnergyFunctional K G := by
  dsimp only [decEnergyFunctional]
  have h0 : 0 ≤ finSum K.n0 (fun i => K.star0 i * (G.c0 i)^2) :=
    finSum_nonneg K.n0 _ (fun i => mul_nonneg (le_of_lt (K.h_star0 i)) (sq_nonneg _))
  have h1 : 0 ≤ finSum K.n1 (fun i => K.star1 i * (G.c1 i)^2) :=
    finSum_nonneg K.n1 _ (fun i => mul_nonneg (le_of_lt (K.h_star1 i)) (sq_nonneg _))
  have h2 : 0 ≤ finSum K.n2 (fun i => K.star2 i * (G.c2 i)^2) :=
    finSum_nonneg K.n2 _ (fun i => mul_nonneg (le_of_lt (K.h_star2 i)) (sq_nonneg _))
  have h3 : 0 ≤ finSum K.n3 (fun i => K.star3 i * (G.c3 i)^2) :=
    finSum_nonneg K.n3 _ (fun i => mul_nonneg (le_of_lt (K.h_star3 i)) (sq_nonneg _))
  have h4 : 0 ≤ finSum K.n4 (fun i => K.star4 i * (G.c4 i)^2) :=
    finSum_nonneg K.n4 _ (fun i => mul_nonneg (le_of_lt (K.h_star4 i)) (sq_nonneg _))
  linarith

-- ============================================================================
-- SECTION 7: ±P CHIRAL TRIAD, MICRO-RECOIL VENTING & COSMOLOGICAL BENCHMARKS
-- ============================================================================

/-- Asymmetric partitioning of Williamson's `±P` vortices across Ternary Time (`2L : 1R`)
    (Section 5.1.2): `+P` anchors Left-Handed Past (`Φ_M`) and Instant (`Φ_I`), while
    `-P` resides as unrendered Right-Handed potential in the Apeiron (`Φ_W`). -/
structure ChiralPVotTriad where
  P_past    : ℝ
  P_instant : ℝ
  P_future  : ℝ
  writhe_L1 : ℤ
  writhe_L2 : ℤ
  writhe_R3 : ℤ

def canonicalPVotTriad (P0 : ℝ) : ChiralPVotTriad where
  P_past    := P0
  P_instant := P0
  P_future  := -P0
  writhe_L1 := -3
  writhe_L2 := -3
  writhe_R3 := 3

/-- Theorem (Section 5.1.2): Under `canonicalPVotTriad P0`, Past and Future `±P` polarities
    cancel globally (`P_past + P_future = 0`), while the rendered `Φ_M ⊕ Φ_I` vs. `Φ_W` triad
    retains net chiral excess `+1L` (`2L - 1R = +1`, `writhe_L1 + writhe_L2 + writhe_R3 = -3`). -/
theorem chiral_pvot_triad_balance (P0 : ℝ) :
    let T := canonicalPVotTriad P0
    T.P_past + T.P_future = 0 ∧
    T.P_past + T.P_instant + T.P_future = P0 ∧
    T.writhe_L1 + T.writhe_L2 + T.writhe_R3 = -3 := by
  dsimp [canonicalPVotTriad]
  refine ⟨by ring, by ring, by norm_num⟩

/-- Second-order Cairo micro-acoustic recoil venting rate `R_recoil = ℓ^m · 10^(-2m) = 216e-6 Hz`
    and venting period `τ_vent = 1 / R_recoil` (`K̂-45` & `K-73`, Section 5.3.3). -/
def microRecoilVentingHz : ℝ := (6 : ℝ)^3 * 1.0e-6
def microRecoilVentingPeriod : ℝ := 1 / microRecoilVentingHz

theorem validate_micro_recoil_venting :
    microRecoilVentingHz = KnoWellianLoom.K_Hat_45_CairoMicroRecoilExhaust ∧
    (4629.62 : ℝ) < microRecoilVentingPeriod ∧ microRecoilVentingPeriod < 4629.63 := by
  dsimp [microRecoilVentingHz, microRecoilVentingPeriod,
    KnoWellianLoom.K_Hat_45_CairoMicroRecoilExhaust]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Baryon-to-photon ratio evaluated at the CODATA 2022 electromagnetic aperture (`ZFPD 42`,
    Section 5.3.1): `η_KUT = α_obs⁴ · ε_KW ∈ (3.347e-10, 3.348e-10)`. -/
def etaKUT_codata2022 : ℝ :=
  (1 / alpha_obs_inv_2022)^4 * KnoWellianSoftware.ε_KW

theorem validate_etaKUT_codata2022_bounds :
    (3.347e-10 : ℝ) < etaKUT_codata2022 ∧ etaKUT_codata2022 < 3.348e-10 := by
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  have heps : KnoWellianSoftware.ε_KW = (Real.sqrt 5 - 2) / 2 :=
    KnoWellianSoftware.validate_friction_identity
  have heps_lb : (0.11803398 : ℝ) < KnoWellianSoftware.ε_KW := by rw [heps]; linarith
  have heps_ub : KnoWellianSoftware.ε_KW < 0.11803400 := by rw [heps]; linarith
  have h_pow_lb : (2.8357e-9 : ℝ) < (1 / (137.035999177 : ℝ))^4 := by norm_num
  have h_pow_ub : (1 / (137.035999177 : ℝ))^4 < 2.8358e-9 := by norm_num
  dsimp [etaKUT_codata2022, alpha_obs_inv_2022]
  constructor <;> nlinarith

/-- High-redshift (`z = 15`) CMB excitation test (Section 8.4.3): standard `ΛCDM` predicts
    `T_ΛCDM(15) = T_0 * (1 + 15) = 43.608 K > 40.0 K`, separated by `> 40 K` from the
    steady-state KUT thermal hearth plateau `2.7301 ± 0.5 K`. -/
def lambdaCDM_CMB_temp (T0 z : ℝ) : ℝ := T0 * (1 + z)
def kutSteadyStateCMBPlateau : ℝ := 2.7301

theorem high_z15_cmb_falsification_separation :
    lambdaCDM_CMB_temp KnoWellianExistence.T_CMB_essay 15 > 40.0 ∧
    lambdaCDM_CMB_temp KnoWellianExistence.T_CMB_essay 15 - (kutSteadyStateCMBPlateau + 0.5) > 40.0 := by
  dsimp [lambdaCDM_CMB_temp, KnoWellianExistence.T_CMB_essay, kutSteadyStateCMBPlateau]
  constructor <;> norm_num

end
end KnoWellianExorcisingImaginary
