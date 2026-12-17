module

public import ANNS.ChapterIII.DolbeaultPair
public import Mathlib.Analysis.Distribution.TestFunction
public import ANNS.ChapterI.DistributionExtension

/-! # ANNS III.1.10. Distributional coordinate derivatives by I.6.49(ii) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

abbrev Test (Ω : Opens (H n)) := TestFunction Ω ℂ ⊤
abbrev Current (Ω : Opens (H n)) := StrongDual ℂ (Test Ω)

def testDirection (Ω : Opens (H n)) (v : H n) : Test Ω →L[ℂ] Test Ω :=
  TestFunction.lineDerivCLM ℂ v

variable {Ω : Opens (H n)}

theorem testDirection_eq (φ : Test Ω) (v : H n) :
    ⇑(testDirection Ω v φ) = fun x ↦ fderiv ℝ φ x v := by
  funext x
  rw [testDirection,TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv

theorem test_mixed (φ : Test Ω) (u v x : H n) :
    testDirection Ω u (testDirection Ω v φ) x = fderiv ℝ (fderiv ℝ φ) x u v := by
  rw [testDirection_eq,testDirection_eq]
  have h := (φ.contDiff.contDiffAt (x := x) |>.fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x u = _
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

theorem test_comm (Ω : Opens (H n)) (u v : H n) (φ : Test Ω) :
    testDirection Ω u (testDirection Ω v φ) = testDirection Ω v (testDirection Ω u φ) := by
  apply TestFunction.ext
  intro x
  rw [test_mixed,test_mixed]
  exact φ.contDiff.contDiffAt.isSymmSndFDerivAt (x := x) (by simp) u v

def currentDirection (Ω : Opens (H n)) (v : H n) : Module.End ℂ (Current Ω) :=
  (ANNS.Distribution.extend (-testDirection Ω v)).toLinearMap

theorem currentDirection_apply (T : Current Ω) (v : H n) (φ : Test Ω) :
    currentDirection Ω v T φ = -T (testDirection Ω v φ) := by
  change T (-(testDirection Ω v φ)) = _
  rw [map_neg]

theorem current_comm (Ω : Opens (H n)) (u v : H n) (T : Current Ω) :
    currentDirection Ω u (currentDirection Ω v T) = currentDirection Ω v (currentDirection Ω u T) := by
  apply ContinuousLinearMap.ext
  intro φ
  simp only [currentDirection_apply,test_comm Ω u v]

end ANNS.ChapterIII.Bidegree
