module

public import Oka.Cusp
public import Oka.FiniteAlgebra
public import ANNS.ChapterIII.OrdersOfVanishing
public import ANNS.ChapterIII.AxisPrime

/-! # ANNS III.2.64. Pullback to the normalization in Oka.Cusp and the missing parameter -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace PlaneCusp

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Coordinate VanishingOrder Atlas
open scoped ENat Weierstrass

abbrev swapModel := (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm
def path (t : ℂ) : H 2 := swapModel (Oka.Cusp.param t)

@[simp] theorem path_zero : path 0 = 0 := by simp [path]

theorem path_analytic (t : ℂ) : AnalyticAt ℂ path t :=
  (swapModel.analyticAt _).comp (Oka.Cusp.param_analytic t)

def pull : HolGerm (H 2) →+* HolGerm ℂ :=
  Oka.Third.baseChange path path_zero (path_analytic 0)

abbrev tau := ofFun (id : ℂ → ℂ) (analyticAt_id (𝕜 := ℂ))

/-- A function on the ambient plane cannot pull back to the normalizing parameter. -/
theorem missing (a : HolGerm (H 2)) : pull a ≠ tau := by
  let f := a.representative ∘ swapModel
  have hf : AnalyticAt ℂ f 0 :=
    a.representative_analytic.comp_of_eq (swapModel.analyticAt 0) (map_zero _)
  have h := Oka.Cusp.no_regular_parameter
    (Oka.Third.residue Oka.Cusp.curve 0 (Oka.germAt f 0 hf))
  rw [Oka.Cusp.parametrization.regular_value hf] at h
  change Oka.germAt (a.representative ∘ path) 0 (a.representative_analytic.comp_of_eq (path_analytic 0) path_zero) ≠ tau
  rw [Oka.germAt_zero_center]
  exact h

theorem pull_coord (π : ℂ → H 2) (h : π 0 = 0) (hp : AnalyticAt ℂ π 0) (i : Fin 2) :
    (Oka.Third.baseChange π h hp (variableAt i)).val =
      ((fun t ↦ π t i) : Germ (𝓝 (0 : ℂ)) ℂ) := by
  change (Oka.germAt ((variableAt i).representative ∘ π) 0 ((variableAt i).representative_analytic.comp_of_eq hp h)).val = _
  rw [Oka.germAt_zero_center]
  apply Germ.coe_eq.mpr
  have ht := hp.continuousAt.tendsto
  rw [h] at ht
  exact ht.eventually (Germ.coe_eq.mp (representative_germ (variableAt i)))

theorem pull_x : pull (variableAt 0) = tau ^ 2 := by
  apply Subtype.ext
  unfold pull
  rw [pull_coord]
  exact (Germ.coe_pow (f := (id : ℂ → ℂ)) (n := 2))

theorem pull_y : pull (variableAt 1) = tau ^ 3 := by
  apply Subtype.ext
  unfold pull
  rw [pull_coord]
  exact (Germ.coe_pow (f := (id : ℂ → ℂ)) (n := 3))

end PlaneCusp

end ANNS.ChapterIII.ComplexGeometry
