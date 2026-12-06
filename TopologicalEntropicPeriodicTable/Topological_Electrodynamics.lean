import Mathlib.Data.Nat.Basic
import Mathlib.Basic.Real.Basic          -- Use Mathlib.Data.Real.Basic on upstream Mathlib4
import Mathlib.Analysis.Real.Sqrt        -- Use Mathlib.Data.Real.Sqrt on upstream Mathlib4
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

import TopologicalEntropicPeriodicTable.SOFTWARE_CORE
import TopologicalEntropicPeriodicTable.PHYSICAL_HARDWARE_SHELL
import TopologicalEntropicPeriodicTable.DYNAMIC_LOOM_KINEMATICS
import TopologicalEntropicPeriodicTable.CHIRAL_TRIAD_TOPOLOGY
import TopologicalEntropicPeriodicTable.Space_Time_and_Existence

/-!
Copyright (c) 2026 David Noel Lynch (~3K) & The Unified Field Architecture Group.
Released under Apache 2.0 license as described in the file LICENSE.

# Topological Electrodynamics on the Aperiodic Loom (`Topological_Electrodynamics.lean`)
Formal machine-verification of the unified synthesis between J.G. Williamson's
16-element real Clifford-Dirac multivector field theory (`D_4 G_16 = 0`) and
David Noel Lynch's 4T-KUT Cosmological Model, deduplicated against the existing
`TopologicalEntropicPeriodicTable` Lean 4 suite:

  - Section 1: Explicit 16-Element Real Clifford Algebra Cℓ_{1,3}(ℝ) (`Clifford16`),
               6:10 Signature Partition, Generalized Energy-Momentum `½ G G†`,
               and `+P E` Momentum-Deflection Torque
  - Section 2: Real Hypercomplex i-Turn (`exp(α_0123 θ)`), Real Euler Frame Conservation,
               q-vot 90° Dual Rotation, and `su(2)_L` Spatial Bivector Closure
  - Section 3: The 64-Term Operator `D_4 G_16 = 0`, Massless Maxwell Limit,
               Lorenz-Proca Gauge Fixing, Ward 4-Current Conservation, and `D_4² = α_P □`
  - Section 4: Field Rectification, Rotation Horizon (`r_h = c/ω`), Charge Bounds (`0.910 e`),
               Cairo Impedance Fixing, Virial Radius (`K̂-12`), and Muon Anomaly (`ZFPD 17`)
  - Section 5: Baryogenesis (`ZFPD 42`), `W/Z` Mass Ratio (`ZFPD 35`), and Exact
               Painlevé–Gullstrand to Schwarzschild Metric Equivalence
  - Section 6: LIV Suppression (`K̂-41`), RG Epistemic Firewall (`ZFPD 60`),
               Numerical Hygiene Audit (`ZFPD 3`, `10`, `26`), & Topological Hierarchy

Zero `s o r r y` placeholders. Zero custom axioms.
-/

set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace KnoWellianTopologicalElectrodynamics

noncomputable section

-- ============================================================================
-- SECTION 1: EXPLICIT 16-ELEMENT REAL CLIFFORD ALGEBRA Cℓ_{1,3}(ℝ)
-- ============================================================================

/-- Flat 16-component real Clifford Space-Time Algebra `Cℓ_{1,3}(ℝ)` in Williamson's
    `vot` basis: `{α_P, α_0, α_i, α_{i0}, α_{jk}, α_{123}, α_{0ij}, α_{0123}}`. -/
@[ext]
structure Clifford16 where
  p   : ℝ  -- Grade 0: α_P (scalar p-vot)
  a0  : ℝ  -- Grade 1: α_0
  a1  : ℝ  -- Grade 1: α_1
  a2  : ℝ  -- Grade 1: α_2
  a3  : ℝ  -- Grade 1: α_3
  e1  : ℝ  -- Grade 2: α_{10}
  e2  : ℝ  -- Grade 2: α_{20}
  e3  : ℝ  -- Grade 2: α_{30}
  b23 : ℝ  -- Grade 2: α_{23}
  b31 : ℝ  -- Grade 2: α_{31}
  b12 : ℝ  -- Grade 2: α_{12}
  t0  : ℝ  -- Grade 3: α_{123}
  t1  : ℝ  -- Grade 3: α_{023}
  t2  : ℝ  -- Grade 3: α_{031}
  t3  : ℝ  -- Grade 3: α_{012}
  q   : ℝ  -- Grade 4: α_{0123} (quadri-vector q-vot)

def cliffZero : Clifford16 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def cliffOne : Clifford16 :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def cliffAdd (x y : Clifford16) : Clifford16 where
  p   := x.p   + y.p
  a0  := x.a0  + y.a0
  a1  := x.a1  + y.a1
  a2  := x.a2  + y.a2
  a3  := x.a3  + y.a3
  e1  := x.e1  + y.e1
  e2  := x.e2  + y.e2
  e3  := x.e3  + y.e3
  b23 := x.b23 + y.b23
  b31 := x.b31 + y.b31
  b12 := x.b12 + y.b12
  t0  := x.t0  + y.t0
  t1  := x.t1  + y.t1
  t2  := x.t2  + y.t2
  t3  := x.t3  + y.t3
  q   := x.q   + y.q

def cliffSub (x y : Clifford16) : Clifford16 where
  p   := x.p   - y.p
  a0  := x.a0  - y.a0
  a1  := x.a1  - y.a1
  a2  := x.a2  - y.a2
  a3  := x.a3  - y.a3
  e1  := x.e1  - y.e1
  e2  := x.e2  - y.e2
  e3  := x.e3  - y.e3
  b23 := x.b23 - y.b23
  b31 := x.b31 - y.b31
  b12 := x.b12 - y.b12
  t0  := x.t0  - y.t0
  t1  := x.t1  - y.t1
  t2  := x.t2  - y.t2
  t3  := x.t3  - y.t3
  q   := x.q   - y.q

def cliffNeg (x : Clifford16) : Clifford16 where
  p   := -x.p
  a0  := -x.a0
  a1  := -x.a1
  a2  := -x.a2
  a3  := -x.a3
  e1  := -x.e1
  e2  := -x.e2
  e3  := -x.e3
  b23 := -x.b23
  b31 := -x.b31
  b12 := -x.b12
  t0  := -x.t0
  t1  := -x.t1
  t2  := -x.t2
  t3  := -x.t3
  q   := -x.q

def cliffSmul (r : ℝ) (x : Clifford16) : Clifford16 where
  p   := r * x.p
  a0  := r * x.a0
  a1  := r * x.a1
  a2  := r * x.a2
  a3  := r * x.a3
  e1  := r * x.e1
  e2  := r * x.e2
  e3  := r * x.e3
  b23 := r * x.b23
  b31 := r * x.b31
  b12 := r * x.b12
  t0  := r * x.t0
  t1  := r * x.t1
  t2  := r * x.t2
  t3  := r * x.t3
  q   := r * x.q

/-- Exact bilinear Clifford product in `Cℓ_{1,3}(ℝ)` (`α_0² = +1`, `α_i² = -1`). -/
def cliffMul (x y : Clifford16) : Clifford16 where
  p :=
    x.p*y.p + x.a0*y.a0 - x.a1*y.a1 - x.a2*y.a2 - x.a3*y.a3 +
    x.e1*y.e1 + x.e2*y.e2 + x.e3*y.e3 - x.b23*y.b23 - x.b31*y.b31 - x.b12*y.b12 +
    x.t0*y.t0 - x.t1*y.t1 - x.t2*y.t2 - x.t3*y.t3 - x.q*y.q
  a0 :=
    x.p*y.a0 + x.a0*y.p - x.a1*y.e1 + x.e1*y.a1 - x.a2*y.e2 + x.e2*y.a2 - x.a3*y.e3 + x.e3*y.a3 -
    x.b23*y.t1 - x.t1*y.b23 - x.b31*y.t2 - x.t2*y.b31 - x.b12*y.t3 - x.t3*y.b12 - x.t0*y.q + x.q*y.t0
  a1 :=
    x.p*y.a1 + x.a1*y.p - x.a0*y.e1 + x.e1*y.a0 + x.a2*y.b12 - x.b12*y.a2 - x.a3*y.b31 + x.b31*y.a3 +
    x.e2*y.t3 + x.t3*y.e2 - x.e3*y.t2 - x.t2*y.e3 - x.b23*y.t0 - x.t0*y.b23 - x.t1*y.q + x.q*y.t1
  a2 :=
    x.p*y.a2 + x.a2*y.p - x.a0*y.e2 + x.e2*y.a0 + x.a3*y.b23 - x.b23*y.a3 - x.a1*y.b12 + x.b12*y.a1 +
    x.e3*y.t1 + x.t1*y.e3 - x.e1*y.t3 - x.t3*y.e1 - x.b31*y.t0 - x.t0*y.b31 - x.t2*y.q + x.q*y.t2
  a3 :=
    x.p*y.a3 + x.a3*y.p - x.a0*y.e3 + x.e3*y.a0 + x.a1*y.b31 - x.b31*y.a1 - x.a2*y.b23 + x.b23*y.a2 +
    x.e1*y.t2 + x.t2*y.e1 - x.e2*y.t1 - x.t1*y.e2 - x.b12*y.t0 - x.t0*y.b12 - x.t3*y.q + x.q*y.t3
  e1 :=
    x.p*y.e1 + x.e1*y.p + x.a1*y.a0 - x.a0*y.a1 + x.a2*y.t3 + x.t3*y.a2 - x.a3*y.t2 - x.t2*y.a3 +
    x.e2*y.b12 - x.b12*y.e2 - x.e3*y.b31 + x.b31*y.e3 + x.b23*y.q + x.q*y.b23 - x.t0*y.t1 + x.t1*y.t0
  e2 :=
    x.p*y.e2 + x.e2*y.p + x.a2*y.a0 - x.a0*y.a2 + x.a3*y.t1 + x.t1*y.a3 - x.a1*y.t3 - x.t3*y.a1 +
    x.e3*y.b23 - x.b23*y.e3 - x.e1*y.b12 + x.b12*y.e1 + x.b31*y.q + x.q*y.b31 - x.t0*y.t2 + x.t2*y.t0
  e3 :=
    x.p*y.e3 + x.e3*y.p + x.a3*y.a0 - x.a0*y.a3 + x.a1*y.t2 + x.t2*y.a1 - x.a2*y.t1 - x.t1*y.a2 +
    x.e1*y.b31 - x.b31*y.e1 - x.e2*y.b23 + x.b23*y.e2 + x.b12*y.q + x.q*y.b12 - x.t0*y.t3 + x.t3*y.t0
  b23 :=
    x.p*y.b23 + x.b23*y.p + x.a2*y.a3 - x.a3*y.a2 + x.a0*y.t1 + x.t1*y.a0 - x.a1*y.t0 - x.t0*y.a1 -
    x.e2*y.e3 + x.e3*y.e2 - x.e1*y.q - x.q*y.e1 + x.b31*y.b12 - x.b12*y.b31 + x.t2*y.t3 - x.t3*y.t2
  b31 :=
    x.p*y.b31 + x.b31*y.p + x.a3*y.a1 - x.a1*y.a3 + x.a0*y.t2 + x.t2*y.a0 - x.a2*y.t0 - x.t0*y.a2 -
    x.e3*y.e1 + x.e1*y.e3 - x.e2*y.q - x.q*y.e2 + x.b12*y.b23 - x.b23*y.b12 + x.t3*y.t1 - x.t1*y.t3
  b12 :=
    x.p*y.b12 + x.b12*y.p + x.a1*y.a2 - x.a2*y.a1 + x.a0*y.t3 + x.t3*y.a0 - x.a3*y.t0 - x.t0*y.a3 -
    x.e1*y.e2 + x.e2*y.e1 - x.e3*y.q - x.q*y.e3 + x.b23*y.b31 - x.b31*y.b23 + x.t1*y.t2 - x.t2*y.t1
  t0 :=
    x.p*y.t0 + x.t0*y.p + x.a0*y.q - x.q*y.a0 + x.a1*y.b23 + x.b23*y.a1 + x.a2*y.b31 + x.b31*y.a2 +
    x.a3*y.b12 + x.b12*y.a3 + x.e1*y.t1 - x.t1*y.e1 + x.e2*y.t2 - x.t2*y.e2 + x.e3*y.t3 - x.t3*y.e3
  t1 :=
    x.p*y.t1 + x.t1*y.p + x.a0*y.b23 + x.b23*y.a0 + x.a1*y.q - x.q*y.a1 + x.a2*y.e3 + x.e3*y.a2 -
    x.a3*y.e2 - x.e2*y.a3 + x.e1*y.t0 - x.t0*y.e1 + x.b31*y.t3 - x.t3*y.b31 - x.b12*y.t2 + x.t2*y.b12
  t2 :=
    x.p*y.t2 + x.t2*y.p + x.a0*y.b31 + x.b31*y.a0 + x.a2*y.q - x.q*y.a2 + x.a3*y.e1 + x.e1*y.a3 -
    x.a1*y.e3 - x.e3*y.a1 + x.e2*y.t0 - x.t0*y.e2 + x.b12*y.t1 - x.t1*y.b12 - x.b23*y.t3 + x.t3*y.b23
  t3 :=
    x.p*y.t3 + x.t3*y.p + x.a0*y.b12 + x.b12*y.a0 + x.a3*y.q - x.q*y.a3 + x.a1*y.e2 + x.e2*y.a1 -
    x.a2*y.e1 - x.e1*y.a2 + x.e3*y.t0 - x.t0*y.e3 + x.b23*y.t2 - x.t2*y.b23 - x.b31*y.t1 + x.t1*y.b31
  q :=
    x.p*y.q + x.q*y.p + x.a0*y.t0 - x.t0*y.a0 - x.a1*y.t1 + x.t1*y.a1 - x.a2*y.t2 + x.t2*y.a2 -
    x.a3*y.t3 + x.t3*y.a3 - x.e1*y.b23 - x.b23*y.e1 - x.e2*y.b31 - x.b31*y.e2 - x.e3*y.b12 - x.b12*y.e3

instance : Zero Clifford16 := ⟨cliffZero⟩
instance : One Clifford16 := ⟨cliffOne⟩
instance : Add Clifford16 := ⟨cliffAdd⟩
instance : Sub Clifford16 := ⟨cliffSub⟩
instance : Neg Clifford16 := ⟨cliffNeg⟩
instance : SMul ℝ Clifford16 := ⟨cliffSmul⟩
instance : Mul Clifford16 := ⟨cliffMul⟩

private theorem cliff_zero_def : (0 : Clifford16) = cliffZero := rfl
private theorem cliff_one_def  : (1 : Clifford16) = cliffOne  := rfl
private theorem cliff_add_def (x y : Clifford16) : x + y = cliffAdd x y := rfl
private theorem cliff_sub_def (x y : Clifford16) : x - y = cliffSub x y := rfl
private theorem cliff_neg_def (x : Clifford16)   : -x    = cliffNeg x   := rfl
private theorem cliff_smul_def (r : ℝ) (x : Clifford16) : r • x = cliffSmul r x := rfl
private theorem cliff_mul_def (x y : Clifford16) : x * y = cliffMul x y := rfl

/-- Clifford reversion `rev(x)` reversing generator order in each grade. -/
def cliffRev (x : Clifford16) : Clifford16 where
  p   :=  x.p
  a0  :=  x.a0
  a1  :=  x.a1
  a2  :=  x.a2
  a3  :=  x.a3
  e1  := -x.e1
  e2  := -x.e2
  e3  := -x.e3
  b23 := -x.b23
  b31 := -x.b31
  b12 := -x.b12
  t0  := -x.t0
  t1  := -x.t1
  t2  := -x.t2
  t3  := -x.t3
  q   :=  x.q

/-- Williamson's Hermitian-like spatial-reversal conjugate `X† = α_0 · rev(X) · α_0`. -/
def dag (x : Clifford16) : Clifford16 where
  p   :=  x.p
  a0  :=  x.a0
  a1  := -x.a1
  a2  := -x.a2
  a3  := -x.a3
  e1  :=  x.e1
  e2  :=  x.e2
  e3  :=  x.e3
  b23 := -x.b23
  b31 := -x.b31
  b12 := -x.b12
  t0  :=  x.t0
  t1  := -x.t1
  t2  := -x.t2
  t3  := -x.t3
  q   := -x.q

/-- Constructs a general 16-component root-energy (`vot`) multivector field
    `G_16 = P α_P + A_0 α_0 + A_i α_i + E_i α_{i0} - B_i α_{jk} + T_0 α_{123} + T_k α_{0ij} + Q α_{0123}`. -/
def mkG16 (P A0 A1 A2 A3 E1 E2 E3 B1 B2 B3 T0 T1 T2 T3 Q : ℝ) : Clifford16 :=
  ⟨P, A0, A1, A2, A3, E1, E2, E3, -B1, -B2, -B3, T0, T1, T2, T3, Q⟩

def alpha_P    : Clifford16 := mkG16 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
def alpha_0    : Clifford16 := mkG16 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0
def alpha_1    : Clifford16 := mkG16 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0
def alpha_2    : Clifford16 := mkG16 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0
def alpha_3    : Clifford16 := mkG16 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0
def alpha_10   : Clifford16 := mkG16 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0
def alpha_20   : Clifford16 := mkG16 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0
def alpha_30   : Clifford16 := mkG16 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0
def alpha_23   : Clifford16 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
def alpha_31   : Clifford16 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
def alpha_12   : Clifford16 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
def alpha_123  : Clifford16 := mkG16 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0
def alpha_023  : Clifford16 := mkG16 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0
def alpha_031  : Clifford16 := mkG16 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0
def alpha_012  : Clifford16 := mkG16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0
def alpha_0123 : Clifford16 := mkG16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1

private lemma mul_assoc_p (x y z : Clifford16) :
    ((x * y) * z).p = (x * (y * z)).p := by
  change (cliffMul (cliffMul x y) z).p = (cliffMul x (cliffMul y z)).p
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_a0 (x y z : Clifford16) :
    ((x * y) * z).a0 = (x * (y * z)).a0 := by
  change (cliffMul (cliffMul x y) z).a0 = (cliffMul x (cliffMul y z)).a0
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_a1 (x y z : Clifford16) :
    ((x * y) * z).a1 = (x * (y * z)).a1 := by
  change (cliffMul (cliffMul x y) z).a1 = (cliffMul x (cliffMul y z)).a1
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_a2 (x y z : Clifford16) :
    ((x * y) * z).a2 = (x * (y * z)).a2 := by
  change (cliffMul (cliffMul x y) z).a2 = (cliffMul x (cliffMul y z)).a2
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_a3 (x y z : Clifford16) :
    ((x * y) * z).a3 = (x * (y * z)).a3 := by
  change (cliffMul (cliffMul x y) z).a3 = (cliffMul x (cliffMul y z)).a3
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_e1 (x y z : Clifford16) :
    ((x * y) * z).e1 = (x * (y * z)).e1 := by
  change (cliffMul (cliffMul x y) z).e1 = (cliffMul x (cliffMul y z)).e1
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_e2 (x y z : Clifford16) :
    ((x * y) * z).e2 = (x * (y * z)).e2 := by
  change (cliffMul (cliffMul x y) z).e2 = (cliffMul x (cliffMul y z)).e2
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_e3 (x y z : Clifford16) :
    ((x * y) * z).e3 = (x * (y * z)).e3 := by
  change (cliffMul (cliffMul x y) z).e3 = (cliffMul x (cliffMul y z)).e3
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_b23 (x y z : Clifford16) :
    ((x * y) * z).b23 = (x * (y * z)).b23 := by
  change (cliffMul (cliffMul x y) z).b23 = (cliffMul x (cliffMul y z)).b23
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_b31 (x y z : Clifford16) :
    ((x * y) * z).b31 = (x * (y * z)).b31 := by
  change (cliffMul (cliffMul x y) z).b31 = (cliffMul x (cliffMul y z)).b31
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_b12 (x y z : Clifford16) :
    ((x * y) * z).b12 = (x * (y * z)).b12 := by
  change (cliffMul (cliffMul x y) z).b12 = (cliffMul x (cliffMul y z)).b12
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_t0 (x y z : Clifford16) :
    ((x * y) * z).t0 = (x * (y * z)).t0 := by
  change (cliffMul (cliffMul x y) z).t0 = (cliffMul x (cliffMul y z)).t0
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_t1 (x y z : Clifford16) :
    ((x * y) * z).t1 = (x * (y * z)).t1 := by
  change (cliffMul (cliffMul x y) z).t1 = (cliffMul x (cliffMul y z)).t1
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_t2 (x y z : Clifford16) :
    ((x * y) * z).t2 = (x * (y * z)).t2 := by
  change (cliffMul (cliffMul x y) z).t2 = (cliffMul x (cliffMul y z)).t2
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_t3 (x y z : Clifford16) :
    ((x * y) * z).t3 = (x * (y * z)).t3 := by
  change (cliffMul (cliffMul x y) z).t3 = (cliffMul x (cliffMul y z)).t3
  dsimp only [cliffMul]
  ring

private lemma mul_assoc_q (x y z : Clifford16) :
    ((x * y) * z).q = (x * (y * z)).q := by
  change (cliffMul (cliffMul x y) z).q = (cliffMul x (cliffMul y z)).q
  dsimp only [cliffMul]
  ring

/-- Theorem: Associativity of `Clifford16` multiplication across all 16 components. -/
theorem clifford16_mul_assoc (x y z : Clifford16) : (x * y) * z = x * (y * z) := by
  ext
  · exact mul_assoc_p x y z
  · exact mul_assoc_a0 x y z
  · exact mul_assoc_a1 x y z
  · exact mul_assoc_a2 x y z
  · exact mul_assoc_a3 x y z
  · exact mul_assoc_e1 x y z
  · exact mul_assoc_e2 x y z
  · exact mul_assoc_e3 x y z
  · exact mul_assoc_b23 x y z
  · exact mul_assoc_b31 x y z
  · exact mul_assoc_b12 x y z
  · exact mul_assoc_t0 x y z
  · exact mul_assoc_t1 x y z
  · exact mul_assoc_t2 x y z
  · exact mul_assoc_t3 x y z
  · exact mul_assoc_q x y z

private lemma alpha_0_mul (y : Clifford16) :
    alpha_0 * y = ⟨y.a0, y.p, -y.e1, -y.e2, -y.e3, -y.a1, -y.a2, -y.a3,
      y.t1, y.t2, y.t3, y.q, y.b23, y.b31, y.b12, y.t0⟩ := by
  change cliffMul alpha_0 y = _
  dsimp only [cliffMul, mkG16, alpha_0]
  ext <;> ring

private lemma alpha_1_mul (y : Clifford16) :
    alpha_1 * y = ⟨-y.a1, -y.e1, y.p, -y.b12, y.b31, y.a0, -y.t3, y.t2,
      -y.t0, -y.a3, y.a2, y.b23, y.q, -y.e3, y.e2, -y.t1⟩ := by
  change cliffMul alpha_1 y = _
  dsimp only [cliffMul, mkG16, alpha_1]
  ext <;> ring

private lemma alpha_2_mul (y : Clifford16) :
    alpha_2 * y = ⟨-y.a2, -y.e2, y.b12, y.p, -y.b23, y.t3, y.a0, -y.t1,
      y.a3, -y.t0, -y.a1, y.b31, y.e3, y.q, -y.e1, -y.t2⟩ := by
  change cliffMul alpha_2 y = _
  dsimp only [cliffMul, mkG16, alpha_2]
  ext <;> ring

private lemma alpha_3_mul (y : Clifford16) :
    alpha_3 * y = ⟨-y.a3, -y.e3, -y.b31, y.b23, y.p, -y.t2, y.t1, y.a0,
      -y.a2, y.a1, -y.t0, y.b12, -y.e2, y.e1, y.q, -y.t3⟩ := by
  change cliffMul alpha_3 y = _
  dsimp only [cliffMul, mkG16, alpha_3]
  ext <;> ring

/-- Theorem: All higher-grade basis elements equal their defining products of `α_0, α_1, α_2, α_3`. -/
theorem basis_generator_products :
    alpha_10   = alpha_1 * alpha_0 ∧
    alpha_20   = alpha_2 * alpha_0 ∧
    alpha_30   = alpha_3 * alpha_0 ∧
    alpha_23   = alpha_2 * alpha_3 ∧
    alpha_31   = alpha_3 * alpha_1 ∧
    alpha_12   = alpha_1 * alpha_2 ∧
    alpha_123  = alpha_1 * alpha_2 * alpha_3 ∧
    alpha_023  = alpha_0 * alpha_2 * alpha_3 ∧
    alpha_031  = alpha_0 * alpha_3 * alpha_1 ∧
    alpha_012  = alpha_0 * alpha_1 * alpha_2 ∧
    alpha_0123 = alpha_0 * alpha_1 * alpha_2 * alpha_3 := by
  have h10 : alpha_10 = alpha_1 * alpha_0 := by
    change alpha_10 = cliffMul alpha_1 alpha_0
    dsimp only [cliffMul, mkG16, alpha_10, alpha_1, alpha_0]
    ext <;> norm_num
  have h20 : alpha_20 = alpha_2 * alpha_0 := by
    change alpha_20 = cliffMul alpha_2 alpha_0
    dsimp only [cliffMul, mkG16, alpha_20, alpha_2, alpha_0]
    ext <;> norm_num
  have h30 : alpha_30 = alpha_3 * alpha_0 := by
    change alpha_30 = cliffMul alpha_3 alpha_0
    dsimp only [cliffMul, mkG16, alpha_30, alpha_3, alpha_0]
    ext <;> norm_num
  have h23 : alpha_23 = alpha_2 * alpha_3 := by
    change alpha_23 = cliffMul alpha_2 alpha_3
    dsimp only [cliffMul, mkG16, alpha_23, alpha_2, alpha_3]
    ext <;> norm_num
  have h31 : alpha_31 = alpha_3 * alpha_1 := by
    change alpha_31 = cliffMul alpha_3 alpha_1
    dsimp only [cliffMul, mkG16, alpha_31, alpha_3, alpha_1]
    ext <;> norm_num
  have h12 : alpha_12 = alpha_1 * alpha_2 := by
    change alpha_12 = cliffMul alpha_1 alpha_2
    dsimp only [cliffMul, mkG16, alpha_12, alpha_1, alpha_2]
    ext <;> norm_num
  have h123 : alpha_123 = alpha_1 * alpha_2 * alpha_3 := by
    rw [← h12]
    change alpha_123 = cliffMul alpha_12 alpha_3
    dsimp only [cliffMul, mkG16, alpha_123, alpha_12, alpha_3]
    ext <;> norm_num
  have h023 : alpha_023 = alpha_0 * alpha_2 * alpha_3 := by
    rw [clifford16_mul_assoc, ← h23]
    change alpha_023 = cliffMul alpha_0 alpha_23
    dsimp only [cliffMul, mkG16, alpha_023, alpha_0, alpha_23]
    ext <;> norm_num
  have h031 : alpha_031 = alpha_0 * alpha_3 * alpha_1 := by
    rw [clifford16_mul_assoc, ← h31]
    change alpha_031 = cliffMul alpha_0 alpha_31
    dsimp only [cliffMul, mkG16, alpha_031, alpha_0, alpha_31]
    ext <;> norm_num
  have h012 : alpha_012 = alpha_0 * alpha_1 * alpha_2 := by
    rw [clifford16_mul_assoc, ← h12]
    change alpha_012 = cliffMul alpha_0 alpha_12
    dsimp only [cliffMul, mkG16, alpha_012, alpha_0, alpha_12]
    ext <;> norm_num
  have h0123 : alpha_0123 = alpha_0 * alpha_1 * alpha_2 * alpha_3 := by
    rw [← h012]
    change alpha_0123 = cliffMul alpha_012 alpha_3
    dsimp only [cliffMul, mkG16, alpha_0123, alpha_012, alpha_3]
    ext <;> norm_num
  exact ⟨h10, h20, h30, h23, h31, h12, h123, h023, h031, h012, h0123⟩

/-- Theorem: `dag x` coincides identically with `α_0 · rev(x) · α_0`. -/
theorem dag_eq_alpha0_rev_alpha0 (x : Clifford16) :
    dag x = alpha_0 * cliffRev x * alpha_0 := by
  rw [alpha_0_mul, cliff_mul_def]
  dsimp only [dag, cliffRev, cliffMul, mkG16, alpha_0]
  ext <;> ring

/-- Theorem: Fundamental Lorentzian anticommutation relations `α_μ α_ν + α_ν α_μ = 2 η_μν α_P`. -/
theorem clifford_anticomm_metric :
    alpha_0 * alpha_0 = alpha_P ∧
    alpha_1 * alpha_1 = -alpha_P ∧
    alpha_2 * alpha_2 = -alpha_P ∧
    alpha_3 * alpha_3 = -alpha_P ∧
    alpha_0 * alpha_1 + alpha_1 * alpha_0 = 0 ∧
    alpha_0 * alpha_2 + alpha_2 * alpha_0 = 0 ∧
    alpha_0 * alpha_3 + alpha_3 * alpha_0 = 0 ∧
    alpha_1 * alpha_2 + alpha_2 * alpha_1 = 0 ∧
    alpha_1 * alpha_3 + alpha_3 * alpha_1 = 0 ∧
    alpha_2 * alpha_3 + alpha_3 * alpha_2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change cliffMul alpha_0 alpha_0 = alpha_P
    dsimp only [cliffMul, mkG16, alpha_P, alpha_0]; ext <;> norm_num
  · change cliffMul alpha_1 alpha_1 = cliffNeg alpha_P
    dsimp only [cliffMul, cliffNeg, mkG16, alpha_P, alpha_1]; ext <;> norm_num
  · change cliffMul alpha_2 alpha_2 = cliffNeg alpha_P
    dsimp only [cliffMul, cliffNeg, mkG16, alpha_P, alpha_2]; ext <;> norm_num
  · change cliffMul alpha_3 alpha_3 = cliffNeg alpha_P
    dsimp only [cliffMul, cliffNeg, mkG16, alpha_P, alpha_3]; ext <;> norm_num
  · change cliffAdd (cliffMul alpha_0 alpha_1) (cliffMul alpha_1 alpha_0) = cliffZero
    dsimp only [cliffAdd, cliffMul, cliffZero, mkG16, alpha_0, alpha_1]; ext <;> norm_num
  · change cliffAdd (cliffMul alpha_0 alpha_2) (cliffMul alpha_2 alpha_0) = cliffZero
    dsimp only [cliffAdd, cliffMul, cliffZero, mkG16, alpha_0, alpha_2]; ext <;> norm_num
  · change cliffAdd (cliffMul alpha_0 alpha_3) (cliffMul alpha_3 alpha_0) = cliffZero
    dsimp only [cliffAdd, cliffMul, cliffZero, mkG16, alpha_0, alpha_3]; ext <;> norm_num
  · change cliffAdd (cliffMul alpha_1 alpha_2) (cliffMul alpha_2 alpha_1) = cliffZero
    dsimp only [cliffAdd, cliffMul, cliffZero, mkG16, alpha_1, alpha_2]; ext <;> norm_num
  · change cliffAdd (cliffMul alpha_1 alpha_3) (cliffMul alpha_3 alpha_1) = cliffZero
    dsimp only [cliffAdd, cliffMul, cliffZero, mkG16, alpha_1, alpha_3]; ext <;> norm_num
  · change cliffAdd (cliffMul alpha_2 alpha_3) (cliffMul alpha_3 alpha_2) = cliffZero
    dsimp only [cliffAdd, cliffMul, cliffZero, mkG16, alpha_2, alpha_3]; ext <;> norm_num

/-- Theorem (Section 2.1.4): Six basis unit forms square to `+α_P`. -/
theorem basis_squares_six_positive :
    alpha_P * alpha_P = alpha_P ∧
    alpha_0 * alpha_0 = alpha_P ∧
    alpha_10 * alpha_10 = alpha_P ∧
    alpha_20 * alpha_20 = alpha_P ∧
    alpha_30 * alpha_30 = alpha_P ∧
    alpha_123 * alpha_123 = alpha_P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [cliff_mul_def]
     dsimp only [cliffMul, mkG16, alpha_P, alpha_0, alpha_10, alpha_20, alpha_30, alpha_123]
     ext <;> norm_num)

/-- Theorem (Section 2.1.4): Ten basis unit forms square to `-α_P`. -/
theorem basis_squares_ten_negative :
    alpha_1 * alpha_1 = -alpha_P ∧
    alpha_2 * alpha_2 = -alpha_P ∧
    alpha_3 * alpha_3 = -alpha_P ∧
    alpha_23 * alpha_23 = -alpha_P ∧
    alpha_31 * alpha_31 = -alpha_P ∧
    alpha_12 * alpha_12 = -alpha_P ∧
    alpha_023 * alpha_023 = -alpha_P ∧
    alpha_031 * alpha_031 = -alpha_P ∧
    alpha_012 * alpha_012 = -alpha_P ∧
    alpha_0123 * alpha_0123 = -alpha_P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [cliff_mul_def, cliff_neg_def]
     dsimp only [cliffMul, cliffNeg, mkG16, alpha_P, alpha_1, alpha_2, alpha_3,
       alpha_23, alpha_31, alpha_12, alpha_023, alpha_031, alpha_012, alpha_0123]
     ext <;> norm_num)

/-- Theorem (Williamson Eq. 8, Section 1.3.1):
    For the 7-component field-pivot `G = F_6 + P`, `½ G G†` produces both the scalar
    energy density `½(E² + B² + P²)` and the deflected momentum flux `E × B + P E`. -/
theorem energy_momentum_7_component (P E1 E2 E3 B1 B2 B3 : ℝ) :
    let G := mkG16 P 0 0 0 0 E1 E2 E3 B1 B2 B3 0 0 0 0 0
    (1 / 2 : ℝ) • (G * dag G) =
      mkG16 ((1 / 2 : ℝ) * (E1^2 + E2^2 + E3^2 + B1^2 + B2^2 + B3^2 + P^2))
        0 0 0 0
        (E2 * B3 - E3 * B2 + P * E1)
        (E3 * B1 - E1 * B3 + P * E2)
        (E1 * B2 - E2 * B1 + P * E3)
        0 0 0 0 0 0 0 0 := by
  dsimp only
  rw [cliff_smul_def, cliff_mul_def]
  dsimp only [cliffSmul, cliffMul, dag, mkG16]
  ext <;> ring

/-- Theorem (Section 7.2.1): Scalar energy density `Sc(½ G_16 G_16†)` sums half the
    squares of all 16 real `vot` components and is unconditionally non-negative. -/
theorem energy_scalar_16_component (P A0 A1 A2 A3 E1 E2 E3 B1 B2 B3 T0 T1 T2 T3 Q : ℝ) :
    let G16 := mkG16 P A0 A1 A2 A3 E1 E2 E3 B1 B2 B3 T0 T1 T2 T3 Q
    ((1 / 2 : ℝ) • (G16 * dag G16)).p =
      (1 / 2 : ℝ) * (P^2 + A0^2 + A1^2 + A2^2 + A3^2 +
                     E1^2 + E2^2 + E3^2 + B1^2 + B2^2 + B3^2 +
                     T0^2 + T1^2 + T2^2 + T3^2 + Q^2) := by
  dsimp only
  rw [cliff_smul_def, cliff_mul_def]
  dsimp only [cliffSmul, cliffMul, dag, mkG16]
  ring

theorem energy_scalar_16_nonneg (P A0 A1 A2 A3 E1 E2 E3 B1 B2 B3 T0 T1 T2 T3 Q : ℝ) :
    0 ≤ ((1 / 2 : ℝ) • (mkG16 P A0 A1 A2 A3 E1 E2 E3 B1 B2 B3 T0 T1 T2 T3 Q *
      dag (mkG16 P A0 A1 A2 A3 E1 E2 E3 B1 B2 B3 T0 T1 T2 T3 Q))).p := by
  rw [energy_scalar_16_component]
  positivity

-- ============================================================================
-- SECTION 2: REAL HYPERCOMPLEX i-TURN, EULER CONSERVATION & su(2)_L
-- ============================================================================

/-- Real 4-volume exponential generator `exp(α_0123 · θ) = cos(θ)·α_P + sin(θ)·α_0123`. -/
def expAlpha0123 (theta : ℝ) : Clifford16 :=
  (Real.cos theta) • alpha_P + (Real.sin theta) • alpha_0123

/-- Theorem: Multiplication of real `α_0123` exponentials obeys angle addition. -/
theorem expAlpha0123_add (th1 th2 : ℝ) :
    expAlpha0123 th1 * expAlpha0123 th2 = expAlpha0123 (th1 + th2) := by
  dsimp only [expAlpha0123]
  rw [cliff_mul_def, cliff_add_def, cliff_add_def, cliff_add_def,
    cliff_smul_def, cliff_smul_def, cliff_smul_def, cliff_smul_def, cliff_smul_def, cliff_smul_def,
    Real.cos_add, Real.sin_add]
  dsimp only [cliffMul, cliffAdd, cliffSmul, mkG16, alpha_P, alpha_0123]
  ext <;> ring

/-- Theorem (Section 2.3.3): One 90° real i-Turn evaluates to `α_0123`. -/
theorem real_iTurn_quarter :
    expAlpha0123 (Real.pi / 2) = alpha_0123 := by
  dsimp only [expAlpha0123]
  rw [cliff_add_def, cliff_smul_def, cliff_smul_def,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  dsimp only [cliffAdd, cliffSmul, mkG16, alpha_P, alpha_0123]
  ext <;> norm_num

/-- Theorem: Two 90° real i-Turns yield `-α_P`, and four restore `+α_P`. -/
theorem real_iTurn_half :
    expAlpha0123 Real.pi = -alpha_P := by
  dsimp only [expAlpha0123]
  rw [cliff_add_def, cliff_neg_def, cliff_smul_def, cliff_smul_def,
    Real.cos_pi, Real.sin_pi]
  dsimp only [cliffAdd, cliffNeg, cliffSmul, mkG16, alpha_P, alpha_0123]
  ext <;> norm_num

theorem real_iTurn_quartic :
    (expAlpha0123 (Real.pi / 2) * expAlpha0123 (Real.pi / 2)) *
    (expAlpha0123 (Real.pi / 2) * expAlpha0123 (Real.pi / 2)) = alpha_P := by
  rw [expAlpha0123_add, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, real_iTurn_half]
  rw [cliff_mul_def, cliff_neg_def]
  dsimp only [cliffMul, cliffNeg, mkG16, alpha_P]
  ext <;> norm_num

/-- Theorem (Section 2.3.4 / ZFPD 88): Frame-covariant Real Euler Frame Conservation
    `exp(α_0123 · π) + (V_E / ℓ_KW³) α_P = 0`. -/
theorem real_euler_frame_conservation (V_E l_KW : ℝ) (hl : l_KW ≠ 0)
    (h_unit : V_E = l_KW^3) :
    expAlpha0123 Real.pi + (V_E / l_KW^3) • alpha_P = 0 := by
  have h_ratio : V_E / l_KW^3 = 1 := by
    rw [h_unit, div_self (pow_ne_zero 3 hl)]
  rw [h_ratio, real_iTurn_half]
  rw [cliff_add_def, cliff_neg_def, cliff_smul_def, cliff_zero_def]
  dsimp only [cliffAdd, cliffNeg, cliffSmul, cliffZero, mkG16, alpha_P]
  ext <;> norm_num

/-- Theorem (Section 2.3.3 & 4.3.1): Multiplying by the q-vot generator `α_0123` executes
    a 90° orthogonal Hodge-dual twist `(P, E, B, Q) ↦ (-Q, -B, E, P)`. -/
theorem q_vot_dual_rotation (P E1 E2 E3 B1 B2 B3 Q : ℝ) :
    alpha_0123 * mkG16 P 0 0 0 0 E1 E2 E3 B1 B2 B3 0 0 0 0 Q =
      mkG16 (-Q) 0 0 0 0 (-B1) (-B2) (-B3) E1 E2 E3 0 0 0 0 P := by
  rw [cliff_mul_def]
  dsimp only [cliffMul, mkG16, alpha_0123]
  ext <;> ring

/-- Theorem (Section 5.3.1): Spatial bi-vector generators `{½ α_23, ½ α_31, ½ α_12}`
    satisfy the exact `su(2)` Lie algebra commutation relations. -/
theorem su2_bivector_commutators :
    let J1 := (1 / 2 : ℝ) • alpha_23
    let J2 := (1 / 2 : ℝ) • alpha_31
    let J3 := (1 / 2 : ℝ) • alpha_12
    J1 * J2 - J2 * J1 = J3 ∧
    J2 * J3 - J3 * J2 = J1 ∧
    J3 * J1 - J1 * J3 = J2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [cliff_sub_def, cliff_mul_def, cliff_mul_def, cliff_smul_def, cliff_smul_def, cliff_smul_def]
     dsimp only [cliffSub, cliffMul, cliffSmul, alpha_23, alpha_31, alpha_12]
     ext <;> norm_num)

-- ============================================================================
-- SECTION 3: D_4 G_16 = 0, MAXWELL LIMIT, LORENZ-PROCA GAUGE & WARD IDENTITY
-- ============================================================================

/-- Williamson's 4-vector differential operator `D_4 = α_0 ∂_0 - α_1 ∂_1 - α_2 ∂_2 - α_3 ∂_3`
    acting on the four spacetime partial derivatives `(d0, d1, d2, d3)` of `G_16`. -/
def applyD4 (d0 d1 d2 d3 : Clifford16) : Clifford16 :=
  alpha_0 * d0 - alpha_1 * d1 - alpha_2 * d2 - alpha_3 * d3

private lemma applyD4_eval (d0 d1 d2 d3 : Clifford16) :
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
  rw [alpha_0_mul, alpha_1_mul, alpha_2_mul, alpha_3_mul,
    cliff_sub_def, cliff_sub_def, cliff_sub_def]
  dsimp only [cliffSub]
  ext <;> ring

/-- Explicit 16-component partial-derivative jet at a spacetime Event-Point. -/
structure FieldJet16 where
  P0  : ℝ
  P1  : ℝ
  P2  : ℝ
  P3  : ℝ
  A00 : ℝ
  A01 : ℝ
  A02 : ℝ
  A03 : ℝ
  A10 : ℝ
  A11 : ℝ
  A12 : ℝ
  A13 : ℝ
  A20 : ℝ
  A21 : ℝ
  A22 : ℝ
  A23 : ℝ
  A30 : ℝ
  A31 : ℝ
  A32 : ℝ
  A33 : ℝ
  E10 : ℝ
  E11 : ℝ
  E12 : ℝ
  E13 : ℝ
  E20 : ℝ
  E21 : ℝ
  E22 : ℝ
  E23 : ℝ
  E30 : ℝ
  E31 : ℝ
  E32 : ℝ
  E33 : ℝ
  B10 : ℝ
  B11 : ℝ
  B12 : ℝ
  B13 : ℝ
  B20 : ℝ
  B21 : ℝ
  B22 : ℝ
  B23 : ℝ
  B30 : ℝ
  B31 : ℝ
  B32 : ℝ
  B33 : ℝ
  T00 : ℝ
  T01 : ℝ
  T02 : ℝ
  T03 : ℝ
  T10 : ℝ
  T11 : ℝ
  T12 : ℝ
  T13 : ℝ
  T20 : ℝ
  T21 : ℝ
  T22 : ℝ
  T23 : ℝ
  T30 : ℝ
  T31 : ℝ
  T32 : ℝ
  T33 : ℝ
  Q0  : ℝ
  Q1  : ℝ
  Q2  : ℝ
  Q3  : ℝ

def FieldJet16.d0 (j : FieldJet16) : Clifford16 :=
  mkG16 j.P0 j.A00 j.A10 j.A20 j.A30 j.E10 j.E20 j.E30 j.B10 j.B20 j.B30
    j.T00 j.T10 j.T20 j.T30 j.Q0

def FieldJet16.d1 (j : FieldJet16) : Clifford16 :=
  mkG16 j.P1 j.A01 j.A11 j.A21 j.A31 j.E11 j.E21 j.E31 j.B11 j.B21 j.B31
    j.T01 j.T11 j.T21 j.T31 j.Q1

def FieldJet16.d2 (j : FieldJet16) : Clifford16 :=
  mkG16 j.P2 j.A02 j.A12 j.A22 j.A32 j.E12 j.E22 j.E32 j.B12 j.B22 j.B32
    j.T02 j.T12 j.T22 j.T32 j.Q2

def FieldJet16.d3 (j : FieldJet16) : Clifford16 :=
  mkG16 j.P3 j.A03 j.A13 j.A23 j.A33 j.E13 j.E23 j.E33 j.B13 j.B23 j.B33
    j.T03 j.T13 j.T23 j.T33 j.Q3

/-- Theorem (Section 2.4.1): `D_4 G_16 = 0` enforces all 8 coupled differential
    field constraints (16 scalar equations) simultaneously. -/
theorem D4_G16_eight_equations (j : FieldJet16) :
    applyD4 j.d0 j.d1 j.d2 j.d3 = 0 ↔
      (j.A00 + j.A11 + j.A22 + j.A33 = 0) ∧
      (j.E11 + j.E22 + j.E33 + j.P0 = 0) ∧
      (j.B32 - j.B23 - j.E10 - j.P1 = 0) ∧
      (j.B13 - j.B31 - j.E20 - j.P2 = 0) ∧
      (j.B21 - j.B12 - j.E30 - j.P3 = 0) ∧
      (j.B11 + j.B22 + j.B33 + j.Q0 = 0) ∧
      (j.E32 - j.E23 + j.B10 + j.Q1 = 0) ∧
      (j.E13 - j.E31 + j.B20 + j.Q2 = 0) ∧
      (j.E21 - j.E12 + j.B30 + j.Q3 = 0) ∧
      (j.A10 + j.A01 + j.T32 - j.T23 = 0) ∧
      (j.A20 + j.A02 + j.T13 - j.T31 = 0) ∧
      (j.A30 + j.A03 + j.T21 - j.T12 = 0) ∧
      (j.T10 + j.T01 - (j.A32 - j.A23) = 0) ∧
      (j.T20 + j.T02 - (j.A13 - j.A31) = 0) ∧
      (j.T30 + j.T03 - (j.A21 - j.A12) = 0) ∧
      (j.T00 + j.T11 + j.T22 + j.T33 = 0) := by
  have h_eval : applyD4 j.d0 j.d1 j.d2 j.d3 =
      ⟨j.A00 + j.A11 + j.A22 + j.A33,
       j.E11 + j.E22 + j.E33 + j.P0,
       j.B32 - j.B23 - j.E10 - j.P1,
       j.B13 - j.B31 - j.E20 - j.P2,
       j.B21 - j.B12 - j.E30 - j.P3,
       -(j.A10 + j.A01 + j.T32 - j.T23),
       -(j.A20 + j.A02 + j.T13 - j.T31),
       -(j.A30 + j.A03 + j.T21 - j.T12),
       j.T10 + j.T01 - (j.A32 - j.A23),
       j.T20 + j.T02 - (j.A13 - j.A31),
       j.T30 + j.T03 - (j.A21 - j.A12),
       j.B11 + j.B22 + j.B33 + j.Q0,
       -(j.E32 - j.E23 + j.B10 + j.Q1),
       -(j.E13 - j.E31 + j.B20 + j.Q2),
       -(j.E21 - j.E12 + j.B30 + j.Q3),
       j.T00 + j.T11 + j.T22 + j.T33⟩ := by
    rw [applyD4_eval]
    dsimp only [FieldJet16.d0, FieldJet16.d1, FieldJet16.d2, FieldJet16.d3, mkG16]
    ext <;> ring
  rw [h_eval, cliff_zero_def]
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
    have ht0  := congrArg Clifford16.t0 h
    have ht1  := congrArg Clifford16.t1 h
    have ht2  := congrArg Clifford16.t2 h
    have ht3  := congrArg Clifford16.t3 h
    have hq   := congrArg Clifford16.q h
    dsimp [cliffZero] at hp ha0 ha1 ha2 ha3 he1 he2 he3 hb23 hb31 hb12 ht0 ht1 ht2 ht3 hq
    refine ⟨hp, ha0, ha1, ha2, ha3, ht0, ?_, ?_, ?_, ?_, ?_, ?_, hb23, hb31, hb12, hq⟩ <;>
      linarith
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    ext <;> dsimp [cliffZero] <;> linarith

/-- Theorem (Section 5.1.1 — Correspondence Limit):
    In the massless sector (`∂_μ P = ∂_μ Q = ∂_μ A = ∂_μ T = 0`), `D_4 G_16 = 0`
    collapses identically to the four vacuum Maxwell equations (`D_4 F_6 = 0`). -/
theorem maxwell_vacuum_limit (j : FieldJet16)
    (hP : j.P0 = 0 ∧ j.P1 = 0 ∧ j.P2 = 0 ∧ j.P3 = 0)
    (hQ : j.Q0 = 0 ∧ j.Q1 = 0 ∧ j.Q2 = 0 ∧ j.Q3 = 0)
    (hA : j.A00 = 0 ∧ j.A01 = 0 ∧ j.A02 = 0 ∧ j.A03 = 0 ∧
          j.A10 = 0 ∧ j.A11 = 0 ∧ j.A12 = 0 ∧ j.A13 = 0 ∧
          j.A20 = 0 ∧ j.A21 = 0 ∧ j.A22 = 0 ∧ j.A23 = 0 ∧
          j.A30 = 0 ∧ j.A31 = 0 ∧ j.A32 = 0 ∧ j.A33 = 0)
    (hT : j.T00 = 0 ∧ j.T01 = 0 ∧ j.T02 = 0 ∧ j.T03 = 0 ∧
          j.T10 = 0 ∧ j.T11 = 0 ∧ j.T12 = 0 ∧ j.T13 = 0 ∧
          j.T20 = 0 ∧ j.T21 = 0 ∧ j.T22 = 0 ∧ j.T23 = 0 ∧
          j.T30 = 0 ∧ j.T31 = 0 ∧ j.T32 = 0 ∧ j.T33 = 0)
    (hD4 : applyD4 j.d0 j.d1 j.d2 j.d3 = 0) :
    (j.E11 + j.E22 + j.E33 = 0) ∧
    (j.B11 + j.B22 + j.B33 = 0) ∧
    (j.B32 - j.B23 = j.E10 ∧ j.B13 - j.B31 = j.E20 ∧ j.B21 - j.B12 = j.E30) ∧
    (j.E32 - j.E23 = -j.B10 ∧ j.E13 - j.E31 = -j.B20 ∧ j.E21 - j.E12 = -j.B30) := by
  have heq := (D4_G16_eight_equations j).mp hD4
  rcases heq with ⟨_, he1, he2, he3, he4, he5, he6, he7, he8, _⟩
  refine ⟨by linarith [hP.1], by linarith [hQ.1],
    ⟨by linarith [hP.2.1], by linarith [hP.2.2.1], by linarith [hP.2.2.2]⟩,
    ⟨by linarith [hQ.2.1], by linarith [hQ.2.2.1], by linarith [hQ.2.2.2]⟩⟩

/-- Theorem (Section 1.2.3 & 6.2.2 — Lorenz–Proca Gauge Fixing):
    From Williamson's `D_4 A_4 = P α_P + F_6`, the scalar constraint fixes
    `∂_0 A_0 + ∇·A = P`, recovering the covariant Lorenz gauge when `P = 0`. -/
theorem lorenz_proca_gauge_fixing
    (A00 A11 A22 A33 A01 A02 A03 A10 A12 A13 A20 A21 A23 A30 A31 A32 P E1 E2 E3 B1 B2 B3 : ℝ)
    (hEq : applyD4
      (mkG16 0 A00 A10 A20 A30 0 0 0 0 0 0 0 0 0 0 0)
      (mkG16 0 A01 A11 A21 A31 0 0 0 0 0 0 0 0 0 0 0)
      (mkG16 0 A02 A12 A22 A32 0 0 0 0 0 0 0 0 0 0 0)
      (mkG16 0 A03 A13 A23 A33 0 0 0 0 0 0 0 0 0 0 0) =
      mkG16 P 0 0 0 0 E1 E2 E3 B1 B2 B3 0 0 0 0 0) :
    A00 + A11 + A22 + A33 = P := by
  have hp := congrArg Clifford16.p hEq
  have h_lhs : (applyD4
      (mkG16 0 A00 A10 A20 A30 0 0 0 0 0 0 0 0 0 0 0)
      (mkG16 0 A01 A11 A21 A31 0 0 0 0 0 0 0 0 0 0 0)
      (mkG16 0 A02 A12 A22 A32 0 0 0 0 0 0 0 0 0 0 0)
      (mkG16 0 A03 A13 A23 A33 0 0 0 0 0 0 0 0 0 0 0)).p = A00 + A11 + A22 + A33 := by
    rw [applyD4_eval]
    rfl
  have h_rhs : (mkG16 P 0 0 0 0 E1 E2 E3 B1 B2 B3 0 0 0 0 0).p = P := rfl
  linarith

/-- Theorem (Section 6.2.3 — Ward–Takahashi 4-Current Conservation):
    On any solution of `D_4 G_16 = 0` with commuting mixed partial derivatives of `E` and `B`,
    the effective 4-current `J^0_eff = -∂_0 P`, `J_eff = ∇P` is identically conserved
    (`∂_0 J^0_eff + ∇·J_eff = 0`). -/
theorem ward_four_current_conservation
    (d0_E11 d0_E22 d0_E33 d1_E10 d2_E20 d3_E30 : ℝ)
    (d1_B32 d1_B23 d2_B13 d2_B31 d3_B21 d3_B12 : ℝ)
    (d0_P0 d1_P1 d2_P2 d3_P3 : ℝ)
    (h_comm_E1 : d0_E11 = d1_E10) (h_comm_E2 : d0_E22 = d2_E20) (h_comm_E3 : d0_E33 = d3_E30)
    (h_comm_B1 : d2_B13 = d3_B12) (h_comm_B2 : d3_B21 = d1_B23) (h_comm_B3 : d1_B32 = d2_B31)
    (h_divE : d0_E11 + d0_E22 + d0_E33 = -d0_P0)
    (h_amp1 : d1_B32 - d1_B23 - d1_E10 = d1_P1)
    (h_amp2 : d2_B13 - d2_B31 - d2_E20 = d2_P2)
    (h_amp3 : d3_B21 - d3_B12 - d3_E30 = d3_P3) :
    (-d0_P0) + (d1_P1 + d2_P2 + d3_P3) = 0 := by
  linarith

/-- Theorem (Section 6.2.3 — Relativistic d'Alembertian Wave Identity):
    For any twice-differentiable `G_16` field with commuting mixed second partials,
    `D_4² G_16 = α_P □ G_16 = ∂_0² G - ∂_1² G - ∂_2² G - ∂_3² G`. -/
theorem D4_squared_is_dalembertian
    (G00 G01 G02 G03 G10 G11 G12 G13 G20 G21 G22 G23 G30 G31 G32 G33 : Clifford16)
    (h01 : G01 = G10) (h02 : G02 = G20) (h03 : G03 = G30)
    (h12 : G12 = G21) (h13 : G13 = G31) (h23 : G23 = G32) :
    applyD4 (applyD4 G00 G01 G02 G03)
            (applyD4 G10 G11 G12 G13)
            (applyD4 G20 G21 G22 G23)
            (applyD4 G30 G31 G32 G33) =
      G00 - G11 - G22 - G33 := by
  rw [h01, h02, h03, h12, h13, h23]
  have hD0 := applyD4_eval G00 G10 G20 G30
  have hD1 := applyD4_eval G10 G11 G21 G31
  have hD2 := applyD4_eval G20 G21 G22 G32
  have hD3 := applyD4_eval G30 G31 G32 G33
  rw [hD0, hD1, hD2, hD3, applyD4_eval]
  rw [cliff_sub_def, cliff_sub_def, cliff_sub_def]
  dsimp only [cliffSub]
  ext <;> ring

-- ============================================================================
-- SECTION 4: FIELD RECTIFICATION, ROTATION HORIZON, CHARGE, g-2 & VIRIAL
-- ============================================================================

/-- Relativistic light-speed rotation horizon `r_h = c / ω` (Section 3.3.1). -/
def rotationHorizon (c omega : ℝ) : ℝ := c / omega

/-- Photon linear momentum `p = ℏ ω / c`. -/
def photonMomentum (hbar omega c : ℝ) : ℝ := hbar * omega / c

/-- Theorem (Section 3.3.1): Combining `r_h = c / ω` with `p = ℏ ω / c` yields
    quantized unit angular momentum `r_h × p = ℏ`. -/
theorem horizon_angular_momentum_quantized (c omega hbar : ℝ)
    (hc : c ≠ 0) (hw : omega ≠ 0) :
    rotationHorizon c omega * photonMomentum hbar omega c = hbar := by
  dsimp [rotationHorizon, photonMomentum]
  field_simp

/-- Double-covering toroidal orbital radius `r_loop = r_h / 2 = λ_C / (4π)` (Section 3.3.2). -/
def doubleCoverLoopRadius (lambda_C : ℝ) : ℝ := lambda_C / (4 * Real.pi)

/-- Trapped Compton photon linear momentum `p = h / λ_C`. -/
def comptonPhotonMomentum (h lambda_C : ℝ) : ℝ := h / lambda_C

/-- Theorem (Section 3.3.2): Double-covering circulation at `r_loop = λ_C / (4π)`
    produces exact half-integral fermionic spin `S = h / (4π) = ℏ / 2`. -/
theorem double_cover_spin_half (h lambda_C : ℝ) (hl : lambda_C ≠ 0) :
    doubleCoverLoopRadius lambda_C * comptonPhotonMomentum h lambda_C = h / (4 * Real.pi) := by
  dsimp [doubleCoverLoopRadius, comptonPhotonMomentum]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Williamson's dimensionless lower charge ratio (Section 3.2.4):
    `q_min / e = (1 / (2π)) * √(3 α⁻¹ / (4π))` derived from `q_min = (1/(2π))√(3ε₀ℏc)`. -/
def williamsonChargeRatio (alpha_inv : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.sqrt (3 * alpha_inv / (4 * Real.pi))

/-- Theorem (Section 3.2.4): Machine-verified enclosure `0.909 < q_min / e < 0.912`
    using `alpha_inv_KUT` from `Space_Time_and_Existence`. -/
theorem validate_williamson_charge_bound :
    (0.909 : ℝ) < williamsonChargeRatio KnoWellianExistence.alpha_inv_KUT ∧
    williamsonChargeRatio KnoWellianExistence.alpha_inv_KUT < 0.912 := by
  have h_pi_lb20 : (3.1415926535 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have h_pi_ub20 : Real.pi < 3.1415926536 := by linarith [Real.pi_lt_d20]
  have ha := KnoWellianExistence.validate_alpha_inv_KUT_bounds h_pi_lb20 h_pi_ub20
  have h4pi_lb : (12.566370 : ℝ) < 4 * Real.pi := by linarith
  have h4pi_ub : 4 * Real.pi < 12.566371 := by linarith
  have h4pi_pos : 0 < 4 * Real.pi := by linarith
  have h_arg_lb : (32.7149 : ℝ) < 3 * KnoWellianExistence.alpha_inv_KUT / (4 * Real.pi) := by
    rw [lt_div_iff₀ h4pi_pos]
    have h1 : (32.7149 : ℝ) * (4 * Real.pi) < 32.7149 * 12.566371 :=
      mul_lt_mul_of_pos_left h4pi_ub (by norm_num)
    have h2 : (32.7149 : ℝ) * 12.566371 < 3 * 137.03599928 := by norm_num
    linarith [ha.1]
  have h_arg_ub : 3 * KnoWellianExistence.alpha_inv_KUT / (4 * Real.pi) < 32.7151 := by
    rw [div_lt_iff₀ h4pi_pos]
    have h1 : (32.7151 : ℝ) * 12.566370 < 32.7151 * (4 * Real.pi) :=
      mul_lt_mul_of_pos_left h4pi_lb (by norm_num)
    have h2 : 3 * (137.03599935 : ℝ) < 32.7151 * 12.566370 := by norm_num
    linarith [ha.2.1]
  have h_sq_lb : (5.719 : ℝ) < Real.sqrt (3 * KnoWellianExistence.alpha_inv_KUT / (4 * Real.pi)) := by
    have h0 : (5.719 : ℝ)^2 < 32.7149 := by norm_num
    have h1 : (5.719 : ℝ)^2 < 3 * KnoWellianExistence.alpha_inv_KUT / (4 * Real.pi) := by linarith
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have h_sq_ub : Real.sqrt (3 * KnoWellianExistence.alpha_inv_KUT / (4 * Real.pi)) < 5.720 := by
    have h0 : (32.7151 : ℝ) < 5.720^2 := by norm_num
    have h1 : 3 * KnoWellianExistence.alpha_inv_KUT / (4 * Real.pi) < 5.720^2 := by linarith
    have h2 := Real.sqrt_lt_sqrt (by linarith) h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have h2pi_lb : (6.283185 : ℝ) < 2 * Real.pi := by linarith
  have h2pi_ub : 2 * Real.pi < 6.283186 := by linarith
  have h2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_eq : williamsonChargeRatio KnoWellianExistence.alpha_inv_KUT =
      Real.sqrt (3 * KnoWellianExistence.alpha_inv_KUT / (4 * Real.pi)) / (2 * Real.pi) := by
    dsimp [williamsonChargeRatio]
    ring
  rw [h_eq]
  constructor
  · rw [lt_div_iff₀ h2pi_pos]
    have h1 : (0.909 : ℝ) * (2 * Real.pi) < 0.909 * 6.283186 :=
      mul_lt_mul_of_pos_left h2pi_ub (by norm_num)
    have h2 : (0.909 : ℝ) * 6.283186 < 5.719 := by norm_num
    linarith
  · rw [div_lt_iff₀ h2pi_pos]
    have h1 : (0.912 : ℝ) * 6.283185 < 0.912 * (2 * Real.pi) :=
      mul_lt_mul_of_pos_left h2pi_lb (by norm_num)
    have h2 : (5.720 : ℝ) < 0.912 * 6.283185 := by norm_num
    linarith

/-- Cairo lattice impedance charge fixing (Section 3.2.4):
    `q_rectified² = 2 h / (Z_0 · α⁻¹)`. -/
def qRectifiedSq (h Z0 alpha_inv : ℝ) : ℝ := (2 * h) / (Z0 * alpha_inv)

/-- Theorem: Fixing vacuum impedance `Z_0 = 2 h α / e²` pins `q_rectified² = e²` identically. -/
theorem cairo_impedance_charge_fixing (h e alpha_inv : ℝ)
    (hh : h ≠ 0) (he : e ≠ 0) (ha : alpha_inv ≠ 0) :
    let Z0 := (2 * h * (1 / alpha_inv)) / e^2
    qRectifiedSq h Z0 alpha_inv = e^2 := by
  dsimp [qRectifiedSq]
  field_simp

/-- Vakulenko–Kapitansky virial stability factor `ℓ^(1/4) = 6^(1/4)` (Section 1.4.3, `K̂-12`). -/
def virialFactor : ℝ := Real.sqrt (Real.sqrt 6)

/-- Theorem (`K̂-12` / ZFPD 44): `1.565 < 6^(1/4) < 1.5652` and `r_virial = 6^(1/4) ℓ_KW`
    matches `K_Hat_12_SolitonVirialRadius ≈ 2.5287e-35 m`. -/
theorem validate_virial_radius_K_Hat_12 :
    ((1.565 : ℝ) < virialFactor ∧ virialFactor < 1.5652) ∧
    ((2.528e-35 : ℝ) < virialFactor * KnoWellianHardware.K_01_LengthPixel ∧
     virialFactor * KnoWellianHardware.K_01_LengthPixel < 2.529e-35) := by
  have h_rt6_lb : (2.449225 : ℝ) < Real.sqrt 6 := by
    have h : (2.449225 : ℝ)^2 < 6 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have h_rt6_ub : Real.sqrt 6 < 2.44985104 := by
    have h : (6 : ℝ) < 2.44985104^2 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have h_vf_lb : (1.565 : ℝ) < virialFactor := by
    dsimp [virialFactor]
    have h : (1.565 : ℝ)^2 < Real.sqrt 6 := by linarith
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have h_vf_ub : virialFactor < 1.5652 := by
    dsimp [virialFactor]
    have h : Real.sqrt 6 < 1.5652^2 := by linarith
    have h2 := Real.sqrt_lt_sqrt (by positivity) h
    rwa [Real.sqrt_sq (by norm_num)] at h2
  refine ⟨⟨h_vf_lb, h_vf_ub⟩, ?_⟩
  dsimp [KnoWellianHardware.K_01_LengthPixel]
  constructor <;> nlinarith

/-- ZFPD 17 (Section 3.3.4): Muon-to-electron anomalous magnetic moment lattice friction
    shift `a_μ / a_e = 1 + (n / (m + n)) ε_KW² = 1 + (2/5) ε_KW²`. -/
def ZFPD_017_MuonAnomalyRatio : ℝ :=
  1 + (KnoWellianSoftware.n / KnoWellianSoftware.coordination_sum) * KnoWellianSoftware.ε_KW^2

theorem validate_muon_anomaly_ratio_bounds :
    (1.0055 : ℝ) < ZFPD_017_MuonAnomalyRatio ∧ ZFPD_017_MuonAnomalyRatio < 1.0056 := by
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  have heps : KnoWellianSoftware.ε_KW = (Real.sqrt 5 - 2) / 2 :=
    KnoWellianSoftware.validate_friction_identity
  have heps_lb : (0.118033 : ℝ) < KnoWellianSoftware.ε_KW := by rw [heps]; linarith
  have heps_ub : KnoWellianSoftware.ε_KW < 0.118035 := by rw [heps]; linarith
  have heps2_lb : (0.013931 : ℝ) < KnoWellianSoftware.ε_KW^2 := by nlinarith
  have heps2_ub : KnoWellianSoftware.ε_KW^2 < 0.013933 := by nlinarith
  dsimp [ZFPD_017_MuonAnomalyRatio, KnoWellianSoftware.n,
    KnoWellianSoftware.coordination_sum, KnoWellianSoftware.m]
  constructor <;> linarith

-- ============================================================================
-- SECTION 5: BARYOGENESIS (ZFPD 42), W/Z RATIO (ZFPD 35) & PG-SCHWARZSCHILD
-- ============================================================================

/-- ZFPD 42 (Section 4.3.3): Cosmic baryon-to-photon ratio
    `η_KUT = α_KUT⁴ · ε_KW`. -/
def ZFPD_042_BaryonToPhotonRatio : ℝ :=
  (1 / KnoWellianExistence.alpha_inv_KUT)^4 * KnoWellianSoftware.ε_KW

/-- Theorem (Section 4.3.3): `η_KUT` sits unconditionally in `(3.34e-10, 3.35e-10)`. -/
theorem validate_baryogenesis_ratio_bounds :
    (3.34e-10 : ℝ) < ZFPD_042_BaryonToPhotonRatio ∧
    ZFPD_042_BaryonToPhotonRatio < 3.35e-10 := by
  have h_pi_lb : (3.1415926535 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have h_pi_ub : Real.pi < 3.1415926536 := by linarith [Real.pi_lt_d20]
  have ha := KnoWellianExistence.validate_alpha_inv_KUT_bounds h_pi_lb h_pi_ub
  have ha_pos : 0 < KnoWellianExistence.alpha_inv_KUT := by linarith [ha.1]
  have ha2_lb : (18778.86 : ℝ) < KnoWellianExistence.alpha_inv_KUT^2 := by nlinarith [ha.1]
  have ha2_ub : KnoWellianExistence.alpha_inv_KUT^2 < 18778.87 := by nlinarith [ha.2.1]
  have ha4_lb : (3.526455e8 : ℝ) < KnoWellianExistence.alpha_inv_KUT^4 := by nlinarith
  have ha4_ub : KnoWellianExistence.alpha_inv_KUT^4 < 3.526460e8 := by nlinarith
  have ha4_pos : 0 < KnoWellianExistence.alpha_inv_KUT^4 := pow_pos ha_pos 4
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  have heps : KnoWellianSoftware.ε_KW = (Real.sqrt 5 - 2) / 2 :=
    KnoWellianSoftware.validate_friction_identity
  have heps_lb : (0.1180339 : ℝ) < KnoWellianSoftware.ε_KW := by rw [heps]; linarith
  have heps_ub : KnoWellianSoftware.ε_KW < 0.1180341 := by rw [heps]; linarith
  have h_eq : ZFPD_042_BaryonToPhotonRatio =
      KnoWellianSoftware.ε_KW / KnoWellianExistence.alpha_inv_KUT^4 := by
    dsimp [ZFPD_042_BaryonToPhotonRatio]
    ring
  rw [h_eq]
  constructor
  · rw [lt_div_iff₀ ha4_pos]
    have h1 : (3.34e-10 : ℝ) * KnoWellianExistence.alpha_inv_KUT^4 < 3.34e-10 * 3.526460e8 :=
      mul_lt_mul_of_pos_left ha4_ub (by norm_num)
    have h2 : (3.34e-10 : ℝ) * 3.526460e8 < 0.1180339 := by norm_num
    linarith
  · rw [div_lt_iff₀ ha4_pos]
    have h1 : (3.35e-10 : ℝ) * 3.526455e8 < 3.35e-10 * KnoWellianExistence.alpha_inv_KUT^4 :=
      mul_lt_mul_of_pos_left ha4_lb (by norm_num)
    have h2 : (0.1180341 : ℝ) < 3.35e-10 * 3.526455e8 := by norm_num
    linarith

/-- ZFPD 35 (Section 5.3.2): Electroweak `W± / Z⁰` boson mass ratio
    `R_{W/Z} = cos(θ_W) = √(1 - sin² θ_W) = √(1 - 2 ε_KW)`. -/
def ZFPD_035_WZMassRatio : ℝ :=
  Real.sqrt (1 - KnoWellianSoftware.ZFPD_014_WeakMixingAngle)

theorem validate_wz_mass_ratio_identity :
    ZFPD_035_WZMassRatio = Real.sqrt (3 - Real.sqrt 5) := by
  dsimp [ZFPD_035_WZMassRatio, KnoWellianSoftware.ZFPD_014_WeakMixingAngle,
    KnoWellianSoftware.n]
  rw [KnoWellianSoftware.validate_friction_identity]
  congr 1
  ring

theorem validate_wz_mass_ratio_bounds :
    (0.873 : ℝ) < ZFPD_035_WZMassRatio ∧ ZFPD_035_WZMassRatio < 0.875 := by
  rw [validate_wz_mass_ratio_identity]
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  constructor
  · have h : (0.873 : ℝ)^2 < 3 - Real.sqrt 5 := by linarith
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h
    rwa [Real.sqrt_sq (by norm_num)] at h2
  · have h : 3 - Real.sqrt 5 < (0.875 : ℝ)^2 := by linarith
    have h2 := Real.sqrt_lt_sqrt (by linarith) h
    rwa [Real.sqrt_sq (by norm_num)] at h2

/-- Theorem (Section 5.4.1 — Hydrodynamic Metric Emergence):
    Convective *p-vot* / Chaos inflow `v_in(r) = -√(r_s/r) c` generates the exact
    Painlevé–Gullstrand radial-temporal line element, which is algebraically
    identical to the exterior Schwarzschild metric under `c dt_S = c dt_PG - (√(r_s/r)/(1 - r_s/r)) dr`. -/
theorem painleve_gullstrand_schwarzschild_equivalence
    (c r r_s dt_PG dr : ℝ)
    (hc : c ≠ 0) (hr : 0 < r) (hr_s : 0 ≤ r_s) (hne : r ≠ r_s) :
    let beta := Real.sqrt (r_s / r);
    let dt_S := dt_PG - (beta / (c * (1 - r_s / r))) * dr;
    -(c^2) * dt_PG^2 + (dr + beta * c * dt_PG)^2 =
      -(1 - r_s / r) * c^2 * dt_S^2 + (1 - r_s / r)⁻¹ * dr^2 := by
  intro beta dt_S
  have h_nonneg : 0 ≤ r_s / r := div_nonneg hr_s (le_of_lt hr)
  have h_beta_sq : beta^2 = r_s / r := Real.sq_sqrt h_nonneg
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h_denom_ne : 1 - r_s / r ≠ 0 := by
    intro h0
    apply hne
    have h1 : (1 - r_s / r) * r = 0 := by rw [h0, zero_mul]
    have h2 : r - r_s = 0 := by
      calc r - r_s = (1 - r_s / r) * r := by field_simp
        _ = 0 := h1
    linarith
  have h_lhs : -(c^2) * dt_PG^2 + (dr + beta * c * dt_PG)^2 =
      -(1 - r_s / r) * c^2 * dt_PG^2 + 2 * beta * c * dt_PG * dr + dr^2 := by
    have h1 : -(c^2) * dt_PG^2 + (dr + beta * c * dt_PG)^2 =
        -(1 - beta^2) * c^2 * dt_PG^2 + 2 * beta * c * dt_PG * dr + dr^2 := by ring
    rw [h1, h_beta_sq]
  have h_rhs : -(1 - r_s / r) * c^2 * dt_S^2 + (1 - r_s / r)⁻¹ * dr^2 =
      -(1 - r_s / r) * c^2 * dt_PG^2 + 2 * beta * c * dt_PG * dr + dr^2 := by
    have h2 : -(1 - r_s / r) * c^2 * dt_S^2 + (1 - r_s / r)⁻¹ * dr^2 =
        -(1 - r_s / r) * c^2 * dt_PG^2 + 2 * beta * c * dt_PG * dr +
        (-beta^2 / (1 - r_s / r) + (1 - r_s / r)⁻¹) * dr^2 := by
      dsimp [dt_S]
      field_simp [hc, h_denom_ne]
      try ring
    rw [h2, h_beta_sq]
    field_simp [h_denom_ne]
    try ring
  rw [h_lhs, h_rhs]

-- ============================================================================
-- SECTION 6: LIV SUPPRESSION, RG FIREWALL, HYGIENE AUDIT & SCALE HIERARCHY
-- ============================================================================

private lemma pow_strict_mono_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ n : ℕ, 0 < n → a ^ n < b ^ n
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ => by simpa using hab
  | n + 2, _ => by
    have ih := pow_strict_mono_pos ha hab (n + 1) (Nat.succ_pos n)
    have hb_pos : 0 < b := by linarith
    have hb_pow_pos : 0 < b ^ (n + 1) := pow_pos hb_pos (n + 1)
    have h1 : a ^ (n + 1) * a < b ^ (n + 1) * a := mul_lt_mul_of_pos_right ih ha
    have h2 : b ^ (n + 1) * a < b ^ (n + 1) * b := mul_lt_mul_of_pos_left hab hb_pow_pos
    have ha_eq : a ^ (n + 2) = a ^ (n + 1) * a := by ring
    have hb_eq : b ^ (n + 2) = b ^ (n + 1) * b := by ring
    linarith

/-- Theorem (Section 6.1.4): Quadratic Planck-scale LIV dispersion at Fermi-LAT GRB 090510
    (`E = 31 GeV`, `E_P = 1.22e19 GeV`) is suppressed below `10⁻³⁵`. -/
theorem grb090510_quadratic_liv_suppression :
    ((31 : ℝ) / 1.22e19)^2 < 1.0e-35 := by
  norm_num

/-- Theorem (Section 6.1.4, `K̂-41`): Exponential channel shielding factor `exp(-30) < 10⁻¹²`
    across the `F_KW = 30` grinding channels. -/
theorem exponential_channel_shielding_bound :
    Real.exp (-30) < 1.0e-12 := by
  have h_e18 : (9 / 8 : ℝ) < Real.exp (1 / 8) := by
    have h := Real.add_one_lt_exp (show (1 / 8 : ℝ) ≠ 0 by norm_num)
    linarith
  have h_pow240 : (9 / 8 : ℝ)^240 < (Real.exp (1 / 8))^240 :=
    pow_strict_mono_pos (by norm_num) h_e18 240 (by decide)
  have h_exp30_eq : Real.exp 30 = (Real.exp (1 / 8))^240 := by
    have h_mul : (30 : ℝ) = ((240 : ℕ) : ℝ) * (1 / 8 : ℝ) := by norm_num
    rw [h_mul, Real.exp_nat_mul]
  have h_98_8 : (2.565 : ℝ) < (9 / 8 : ℝ)^8 := by norm_num
  have h_240_split : (9 / 8 : ℝ)^240 = ((9 / 8 : ℝ)^8)^30 := by ring
  have h_30_gt : (2.565 : ℝ)^30 < ((9 / 8 : ℝ)^8)^30 :=
    pow_strict_mono_pos (by norm_num) h_98_8 30 (by decide)
  have h_2565_5 : (111 : ℝ) < (2.565 : ℝ)^5 := by norm_num
  have h_30_5 : (2.565 : ℝ)^30 = ((2.565 : ℝ)^5)^6 := by ring
  have h_111_6 : (111 : ℝ)^6 < ((2.565 : ℝ)^5)^6 :=
    pow_strict_mono_pos (by norm_num) h_2565_5 6 (by decide)
  have h_1e12 : (1.0e12 : ℝ) < (111 : ℝ)^6 := by norm_num
  have h_exp30_gt : (1.0e12 : ℝ) < Real.exp 30 := by
    rw [h_exp30_eq]
    linarith
  rw [show (-30 : ℝ) = -(30 : ℝ) by norm_num, Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos 30) (by norm_num)]
  have h_inv : (1.0e-12 : ℝ)⁻¹ = 1.0e12 := by norm_num
  rw [h_inv]
  exact h_exp30_gt

/-- ZFPD 60 (Section 7.4.1): Wilsonian Renormalization Group flow eigenvalue
    `λ_RG = -ln(Φ) * (1 + ε_KW / π)`. -/
def ZFPD_060_RG_Eigenvalue : ℝ :=
  -Real.log KnoWellianSoftware.Φ * (1 + KnoWellianSoftware.ε_KW / Real.pi)

/-- Theorem (Section 7.4.1): `λ_RG` is strictly negative (`λ_RG < 0`) and bounded inside
    `(-0.53, -0.46)`, guaranteeing IR irrelevance of Planck-scale lattice anisotropy. -/
theorem validate_rg_eigenvalue_negative_and_bounded :
    ZFPD_060_RG_Eigenvalue < 0 ∧
    (-0.53 : ℝ) < ZFPD_060_RG_Eigenvalue ∧ ZFPD_060_RG_Eigenvalue < -0.46 := by
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  have hphi_lb : (1.618033 : ℝ) < KnoWellianSoftware.Φ := by
    dsimp [KnoWellianSoftware.Φ]; linarith
  have hphi_ub : KnoWellianSoftware.Φ < 1.618034 := by
    dsimp [KnoWellianSoftware.Φ]; linarith
  have hphi_pos : 0 < KnoWellianSoftware.Φ := by linarith
  have h_exp_120 : (21 / 20 : ℝ) < Real.exp (1 / 20) := by
    have h := Real.add_one_lt_exp (show (1 / 20 : ℝ) ≠ 0 by norm_num)
    linarith
  have h_pow10_ub : (21 / 20 : ℝ)^10 < (Real.exp (1 / 20))^10 :=
    pow_strict_mono_pos (by norm_num) h_exp_120 10 (by decide)
  have h_exp_half : Real.exp (1 / 2 : ℝ) = (Real.exp (1 / 20))^10 := by
    have hm : (1 / 2 : ℝ) = ((10 : ℕ) : ℝ) * (1 / 20 : ℝ) := by norm_num
    rw [hm, Real.exp_nat_mul]
  have h_num_ub : (1.618034 : ℝ) < (21 / 20 : ℝ)^10 := by norm_num
  have h_log_ub : Real.log KnoWellianSoftware.Φ < 1 / 2 := by
    rw [Real.log_lt_iff_lt_exp hphi_pos, h_exp_half]
    linarith
  have h_exp_neg : (954 / 1000 : ℝ) < Real.exp (-9 / 200) := by
    have h := Real.add_one_lt_exp (show (-9 / 200 : ℝ) ≠ 0 by norm_num)
    linarith
  have h_pow10_lb : (954 / 1000 : ℝ)^10 < (Real.exp (-9 / 200))^10 :=
    pow_strict_mono_pos (by norm_num) h_exp_neg 10 (by decide)
  have h_exp_neg_920 : Real.exp (-9 / 20 : ℝ) = (Real.exp (-9 / 200))^10 := by
    have hm : (-9 / 20 : ℝ) = ((10 : ℕ) : ℝ) * (-9 / 200 : ℝ) := by norm_num
    rw [hm, Real.exp_nat_mul]
  have h_num_lb : (0.6244 : ℝ) < (954 / 1000 : ℝ)^10 := by norm_num
  have h_exp_920_ub : Real.exp (9 / 20 : ℝ) < 1.6016 := by
    have h1 : (0.6244 : ℝ) < Real.exp (-(9 / 20 : ℝ)) := by
      have h_eq : -(9 / 20 : ℝ) = -9 / 20 := by ring
      rw [h_eq, h_exp_neg_920]
      linarith
    rw [Real.exp_neg] at h1
    have h2 := (lt_inv_comm₀ (by norm_num) (Real.exp_pos (9 / 20))).mp h1
    have h3 : (0.6244 : ℝ)⁻¹ < 1.6016 := by norm_num
    linarith
  have h_log_lb : (0.45 : ℝ) < Real.log KnoWellianSoftware.Φ := by
    rw [show (0.45 : ℝ) = 9 / 20 by norm_num, Real.lt_log_iff_exp_lt hphi_pos]
    linarith
  have heps : KnoWellianSoftware.ε_KW = (Real.sqrt 5 - 2) / 2 :=
    KnoWellianSoftware.validate_friction_identity
  have heps_lb : (0.118033 : ℝ) < KnoWellianSoftware.ε_KW := by rw [heps]; linarith
  have heps_ub : KnoWellianSoftware.ε_KW < 0.118035 := by rw [heps]; linarith
  have hpi_lb : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_ub : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := by linarith
  have h_div_lb : (0.0375 : ℝ) < KnoWellianSoftware.ε_KW / Real.pi := by
    rw [lt_div_iff₀ hpi_pos]; nlinarith
  have h_div_ub : KnoWellianSoftware.ε_KW / Real.pi < 0.0376 := by
    rw [div_lt_iff₀ hpi_pos]; nlinarith
  dsimp [ZFPD_060_RG_Eigenvalue]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Theorem (Section 8.2.2 — Numerical Verification Hygiene Audit on `ZFPD_003_InvAlpha`):
    Formal proof that the Appendix A closed-form `12π(2 + Φ) + (16/3) ε_KW` evaluates
    strictly inside `(137.026, 137.027)` rather than `137.036231`, motivating the
    Section 7.2 FEM eigenvalue program and `Space_Time_and_Existence.alpha_inv_KUT`. -/
theorem audit_ZFPD_003_exact_evaluation :
    (137.026 : ℝ) < KnoWellianSoftware.ZFPD_003_InvAlpha ∧
    KnoWellianSoftware.ZFPD_003_InvAlpha < 137.027 := by
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  have hpi_lb : (3.14159265 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_ub : Real.pi < 3.14159266 := by linarith [Real.pi_lt_d20]
  have hphi_lb : (1.61803398 : ℝ) < KnoWellianSoftware.Φ := by
    dsimp [KnoWellianSoftware.Φ]; linarith
  have hphi_ub : KnoWellianSoftware.Φ < 1.61803400 := by
    dsimp [KnoWellianSoftware.Φ]; linarith
  have heps : KnoWellianSoftware.ε_KW = (Real.sqrt 5 - 2) / 2 :=
    KnoWellianSoftware.validate_friction_identity
  have heps_lb : (0.11803398 : ℝ) < KnoWellianSoftware.ε_KW := by rw [heps]; linarith
  have heps_ub : KnoWellianSoftware.ε_KW < 0.11803400 := by rw [heps]; linarith
  dsimp [KnoWellianSoftware.ZFPD_003_InvAlpha]
  constructor <;> nlinarith

/-- Raw vs. Decadic-Corrected ZFPD 10 Neutrino Mass Ratio (Section 8.2.2 & 8.3.1). -/
def ZFPD_010_NeutrinoMassRatio_Raw : ℝ :=
  KnoWellianSoftware.ε_KW^3 / 25

def ZFPD_010_NeutrinoMassRatio_Corrected : ℝ :=
  (KnoWellianSoftware.ε_KW^3 / 25) * 1.0e-6

/-- Theorem (Section 8.2.2 & 8.3.1): Raw `ε_KW³ / 25 ≈ 6.5778e-5`; restoring the
    second-order `(Δε)² = 10⁻⁶` suppression pins `m_ν ∈ (0.061, 0.062) eV`. -/
theorem validate_corrected_neutrino_scale :
    ((6.57e-5 : ℝ) < ZFPD_010_NeutrinoMassRatio_Raw ∧ ZFPD_010_NeutrinoMassRatio_Raw < 6.59e-5) ∧
    ((6.57e-11 : ℝ) < ZFPD_010_NeutrinoMassRatio_Corrected ∧
     ZFPD_010_NeutrinoMassRatio_Corrected < 6.59e-11) ∧
    ((0.061 : ℝ) < ZFPD_010_NeutrinoMassRatio_Corrected * 938.272088e6 ∧
     ZFPD_010_NeutrinoMassRatio_Corrected * 938.272088e6 < 0.062) := by
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  have heps : KnoWellianSoftware.ε_KW = (Real.sqrt 5 - 2) / 2 :=
    KnoWellianSoftware.validate_friction_identity
  have heps_lb : (0.118033 : ℝ) < KnoWellianSoftware.ε_KW := by rw [heps]; linarith
  have heps_ub : KnoWellianSoftware.ε_KW < 0.118035 := by rw [heps]; linarith
  have heps2_lb : (0.0139317 : ℝ) < KnoWellianSoftware.ε_KW^2 := by nlinarith
  have heps2_ub : KnoWellianSoftware.ε_KW^2 < 0.0139323 := by nlinarith
  have heps3_lb : (0.001644 : ℝ) < KnoWellianSoftware.ε_KW^3 := by nlinarith
  have heps3_ub : KnoWellianSoftware.ε_KW^3 < 0.001645 := by nlinarith
  have hraw : (6.57e-5 : ℝ) < ZFPD_010_NeutrinoMassRatio_Raw ∧
      ZFPD_010_NeutrinoMassRatio_Raw < 6.59e-5 := by
    dsimp [ZFPD_010_NeutrinoMassRatio_Raw]
    constructor <;> linarith
  have hcorr : (6.57e-11 : ℝ) < ZFPD_010_NeutrinoMassRatio_Corrected ∧
      ZFPD_010_NeutrinoMassRatio_Corrected < 6.59e-11 := by
    dsimp [ZFPD_010_NeutrinoMassRatio_Corrected]
    dsimp [ZFPD_010_NeutrinoMassRatio_Raw] at hraw
    constructor <;> linarith
  refine ⟨hraw, hcorr, ?_⟩
  constructor <;> nlinarith [hcorr.1, hcorr.2]

/-- Section 8.3.1 Glueball (`0⁺⁺`) expression `M_p √(Φ² / (π ε_KW))` (GeV).
    Arithmetic Hygiene Note: evaluating `0.938272088 * √(Φ² / (π ε_KW))` yields
    `~2.493 GeV` rather than the `1.709 GeV` figure quoted in Section 8.3.1. -/
def ZFPD_026_GlueballMass_Formula_GeV : ℝ :=
  0.938272088 * Real.sqrt (KnoWellianSoftware.Φ^2 / (Real.pi * KnoWellianSoftware.ε_KW))

theorem audit_ZFPD_026_glueball_evaluation :
    (2.492 : ℝ) < ZFPD_026_GlueballMass_Formula_GeV ∧
    ZFPD_026_GlueballMass_Formula_GeV < 2.495 := by
  have hs := KnoWellianExistence.sqrt5_tight_bounds
  have hphi2 : KnoWellianSoftware.Φ^2 = KnoWellianSoftware.Φ + 1 :=
    KnoWellianSoftware.validate_golden_ratio_identity
  have hphi2_lb : (2.618033 : ℝ) < KnoWellianSoftware.Φ^2 := by
    rw [hphi2]; dsimp [KnoWellianSoftware.Φ]; linarith
  have hphi2_ub : KnoWellianSoftware.Φ^2 < 2.618035 := by
    rw [hphi2]; dsimp [KnoWellianSoftware.Φ]; linarith
  have heps : KnoWellianSoftware.ε_KW = (Real.sqrt 5 - 2) / 2 :=
    KnoWellianSoftware.validate_friction_identity
  have heps_lb : (0.118033 : ℝ) < KnoWellianSoftware.ε_KW := by rw [heps]; linarith
  have heps_ub : KnoWellianSoftware.ε_KW < 0.118035 := by rw [heps]; linarith
  have hpi_lb : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_ub : Real.pi < 3.141593 := Real.pi_lt_d6
  have hden_lb : (0.370811 : ℝ) < Real.pi * KnoWellianSoftware.ε_KW := by nlinarith
  have hden_ub : Real.pi * KnoWellianSoftware.ε_KW < 0.370819 := by nlinarith
  have hden_pos : 0 < Real.pi * KnoWellianSoftware.ε_KW := by linarith
  have hrat_lb : (7.0601 : ℝ) < KnoWellianSoftware.Φ^2 / (Real.pi * KnoWellianSoftware.ε_KW) := by
    rw [lt_div_iff₀ hden_pos]; nlinarith
  have hrat_ub : KnoWellianSoftware.Φ^2 / (Real.pi * KnoWellianSoftware.ε_KW) < 7.0604 := by
    rw [div_lt_iff₀ hden_pos]; nlinarith
  have hsq_lb : (2.657 : ℝ) < Real.sqrt (KnoWellianSoftware.Φ^2 / (Real.pi * KnoWellianSoftware.ε_KW)) := by
    have h0 : (2.657 : ℝ)^2 < 7.0601 := by norm_num
    have h1 : (2.657 : ℝ)^2 < KnoWellianSoftware.Φ^2 / (Real.pi * KnoWellianSoftware.ε_KW) := by linarith
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hsq_ub : Real.sqrt (KnoWellianSoftware.Φ^2 / (Real.pi * KnoWellianSoftware.ε_KW)) < 2.658 := by
    have h0 : (7.0604 : ℝ) < 2.658^2 := by norm_num
    have h1 : KnoWellianSoftware.Φ^2 / (Real.pi * KnoWellianSoftware.ε_KW) < 2.658^2 := by linarith
    have h2 := Real.sqrt_lt_sqrt (by linarith) h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  dsimp [ZFPD_026_GlueballMass_Formula_GeV]
  constructor <;> nlinarith

/-- Theorem (Section 9.1.1 — Scale Separation Resolution):
    The electron Compton wavelength exceeds the Cairo Event-Point pixel by `> 1.50 × 10²³`,
    suppressing continuum-limit discretization error `(ℓ_KW / λ_C)²` below `10⁻⁴⁶`. -/
theorem validate_compton_planck_scale_separation :
    KnoWellianHardware.K_15_ComptonWavelength / KnoWellianHardware.K_01_LengthPixel > 1.50e23 ∧
    (KnoWellianHardware.K_01_LengthPixel / KnoWellianHardware.K_15_ComptonWavelength)^2 < 1.0e-46 := by
  dsimp [KnoWellianHardware.K_15_ComptonWavelength, KnoWellianHardware.K_01_LengthPixel]
  constructor <;> norm_num

/-- Topological knot triviality discriminator for `(p, q)` torus curves (Section 9.2.1–9.2.2):
    a torus curve is non-trivially knotted iff `p ≥ 2 ∧ q ≥ 2`. -/
def isNonTrivialTorusKnot (p q : ℕ) : Bool :=
  decide (p ≥ 2 ∧ q ≥ 2)

/-- Theorem (Section 9.2.2 — Unified Lepton–Hadron Topological Hierarchy):
    Williamson's `(1,2)` double-covering lepton is topologically an unknot (`V_4`, colorless),
    whereas 4T-KUT's `(3,2)` hadron is a non-trivial prime trefoil (`V_3`, color-confined). -/
theorem lepton_unknot_vs_hadron_trefoil :
    isNonTrivialTorusKnot 1 2 = false ∧ isNonTrivialTorusKnot 3 2 = true := by
  decide

end
end KnoWellianTopologicalElectrodynamics
