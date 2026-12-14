module

public import ANNS.ChapterI.RadialDirac
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Wirtinger derivatives and real/complex test-function currents
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}
open scoped ContDiff Laplacian
open Radial TopologicalSpace
variable {Ω : Opens ℂ}

abbrev Test (Ω : Opens ℂ) := TestFunction Ω ℂ ⊤
abbrev RealTest (Ω : Opens ℂ) := TestFunction Ω ℝ ⊤

def direction (e : ℂ) : Test Ω →L[ℂ] Test Ω := TestFunction.lineDerivCLM ℂ e

theorem direction_apply (e : ℂ) (φ : Test Ω) : ⇑(direction e φ) = D e φ := by
  funext z
  rw [direction,TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv

theorem direction_mixed (φ : Test Ω) (e w z : ℂ) :
    direction e (direction w φ) z = fderiv ℝ (fderiv ℝ φ) z e w := by
  rw [direction_apply,direction_apply]
  have h := ((φ.contDiff.contDiffAt (x := z) |>.fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)).hasFDerivAt
  unfold D
  rw [(h.clm_apply (hasFDerivAt_const w z (𝕜 := ℝ))).fderiv]
  simp

theorem direction_comm (φ : Test Ω) (e w : ℂ) :
    direction e (direction w φ) = direction w (direction e φ) := by
  ext z
  rw [direction_mixed,direction_mixed,
      φ.contDiff.contDiffAt.isSymmSndFDerivAt (x := z) (by simp) e w]

def testScale (a : ℂ) : Test Ω →L[ℂ] Test Ω :=
  TestFunction.postcompCLM (a • ContinuousLinearMap.id ℂ ℂ)

theorem testScale_apply (a : ℂ) (φ : Test Ω) : testScale a φ = a • φ := rfl

def dz : Test Ω →L[ℂ] Test Ω :=
  (testScale (2 : ℂ)⁻¹).comp (direction 1 - (testScale Complex.I).comp (direction Complex.I))

def dbar : Test Ω →L[ℂ] Test Ω :=
  (testScale (2 : ℂ)⁻¹).comp (direction 1 + (testScale Complex.I).comp (direction Complex.I))

theorem wirtinger (φ : Test Ω) (z : ℂ) :
    dz (dbar φ) z = (4 : ℂ)⁻¹ * Δ (⇑φ) z := by
  have e : Δ (⇑φ) z = direction 1 (direction 1 φ) z +
      direction Complex.I (direction Complex.I φ) z := by
    rw [lap_at φ.contDiff.contDiffAt,direction_apply,direction_apply,direction_apply,direction_apply]
  rw [e]
  simp only [dz,dbar,ContinuousLinearMap.comp_apply,testScale_apply,add_apply,
    sub_apply,map_smul,map_add,direction_comm φ Complex.I 1,smul_apply,smul_eq_mul]
  linear_combination - (direction Complex.I (direction Complex.I φ) z) / 4 * Complex.I_sq

def current (Ω : Opens ℂ) (v : ℂ → ℝ) : StrongDual ℂ (Test Ω) :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume (fun z ↦ (v z : ℂ))

theorem current_apply (hv : LocallyIntegrableOn v Ω) (φ : Test Ω) :
    current Ω v φ = ∫ z,v z • φ z := by
  unfold current
  refine (TestFunction.integralAgainstBilinCLM_eq_integral (f := φ) (B := ContinuousLinearMap.mul ℂ ℂ)
    (show LocallyIntegrableOn (fun z ↦ (v z : ℂ)) Ω from Complex.ofRealCLM.locallyIntegrableOn_comp hv)).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp [Complex.real_smul,mul_comm])

/-- With dz ∧ dż = −2i dx ∧ dy, the current i∂∂̄ is twice the mixed derivative. -/
def iDDbar (Ω : Opens ℂ) (v : ℂ → ℝ) : StrongDual ℂ (Test Ω) :=
  (2 : ℂ) • ((current Ω v).comp (dz.comp dbar))

theorem iDDbar_apply (hv : LocallyIntegrableOn v Ω) (φ : Test Ω) :
    iDDbar Ω v φ = (2 : ℂ)⁻¹ * ∫ z,v z • Δ (⇑φ) z := by
  change (2 : ℂ) * current Ω v (dz (dbar φ)) = _
  rw [current_apply hv]
  simp_rw [wirtinger,Complex.real_smul,mul_left_comm _ (4:ℂ)⁻¹]
  rw [integral_const_mul]
  ring

end ANNS.OneVariable
