module

public import ANNS.ChapterIII.PivotAxis
public import ANNS.ChapterIII.AdjunctionArea

/-! # ANNS Exercise III.3. Signs of the three affine coordinate frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

abbrev Plane := ProjectiveMetric.Space 2
abbrev Ind := Fin 3

def triple (x y z : H 3) : ℂ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) +
    x 2 * (y 0 * z 1 - y 1 * z 0)

def sign (i : Ind) : ℂ := (-1) ^ (i : ℕ)

theorem sign_ne (i : Ind) : sign i ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

def slope (i : Ind) : H 2 →L[ℂ] H 3 :=
  (pivot i).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ ℂ (H 2))

theorem normalize_add (i : Ind) (z w : H 2) :
    normalizedVec i (z+w) = normalizedVec i z + slope i w := by
  change (pivot i).symm (1,z+w) = (pivot i).symm (1,z) + (pivot i).symm (0,w)
  rw [← map_add]
  simp

theorem normalize_derivative (i : Ind) (z : H 2) :
    HasFDerivAt (normalizedVec i) (slope i) z := by
  refine ((slope i).hasFDerivAt.const_add (normalizedVec i 0)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun w => by simpa using normalize_add i 0 w

theorem signed_area (i : Ind) (z v w : H 2) :
    triple (normalizedVec i z) (slope i v) (slope i w) = sign i * Adjunction.area v w := by
  change triple ((pivot i).symm (1,z)) ((pivot i).symm (0,v)) ((pivot i).symm (0,w)) = _
  have e₀ (a : ℂ) (v : H 2) : (pivot (0 : Ind)).symm (a,v) = ![a,v 0,v 1] := by
    funext k; fin_cases k <;> rfl
  have e₁ (a : ℂ) (v : H 2) : (pivot (1 : Ind)).symm (a,v) = ![v 0,a,v 1] := by
    funext k; fin_cases k <;> rfl
  have e₂ (a : ℂ) (v : H 2) : (pivot (2 : Ind)).symm (a,v) = ![v 0,v 1,a] := by
    funext k; fin_cases k <;> rfl
  fin_cases i <;> simp [e₀,e₁,e₂,triple,sign,Adjunction.area]

theorem triple_change (x y z : H 3) (a b c : ℂ) :
    triple (a • x) (b • x + a • y) (c • x + a • z) = a^3 * triple x y z := by
  simp only [triple,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
