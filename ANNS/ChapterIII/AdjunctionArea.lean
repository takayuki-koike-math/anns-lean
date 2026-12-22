module

public import ANNS.ChapterIII.CanonicalTransition
public import ANNS.ChapterIII.LineCechPull

/-! # ANNS III.2.145 and Exercise III.3(i). Changing the local transverse vector on a complex surface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

/-- The two columns are tangent and transverse in that order. -/
def area (v w : H 2) : ℂ := v 0 * w 1 - v 1 * w 0

theorem area_change (G : Matrix (Fin 2) (Fin 2) ℂ) (v w : H 2) :
    area (G.mulVec v) (G.mulVec w) = G.det * area v w := by
  simp only [area,Matrix.det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem area_smul (c : ℂ) (v w : H 2) : area (c • v) w = c * area v w := by
  simp only [area,Pi.smul_apply,smul_eq_mul]
  ring

theorem area_relation (v w z : H 2) :
    area v w • z - area v z • w = area z w • v := by
  funext i
  fin_cases i <;> simp [area] <;> ring

theorem area_separates {v : H 2} (h : ∀ z,area v z = 0) : v = 0 := by
  funext i
  fin_cases i
  · simpa [area] using h ![0,1]
  · simpa [area] using h ![1,0]

def ratio (d : H 2 →L[ℂ] ℂ) (v w : H 2) : ℂ := area v w / d w

variable {d : H 2 →L[ℂ] ℂ} {v w : H 2}

theorem ratio_apply (t : d v = 0) (e : d w ≠ 0) (z : H 2) :
    area v z = ratio d v w * d z := by
  have H := congrArg d (area_relation v w z)
  rw [map_sub,map_smul,map_smul,map_smul,t,smul_zero,smul_eq_mul,smul_eq_mul,sub_eq_zero] at H
  rw [ratio,div_mul_eq_mul_div,eq_div_iff e,H]

theorem ratio_ne (t : d v = 0) (e : d w ≠ 0) (hv : v ≠ 0) : ratio d v w ≠ 0 := by
  intro hz
  apply hv
  exact area_separates fun z => by rw [ratio_apply t e,hz,zero_mul]

theorem ratio_independent (t : d v = 0) (e : d w ≠ 0) {w' : H 2} (e' : d w' ≠ 0) :
    ratio d v w = ratio d v w' := by
  exact mul_right_cancel₀ e' ((ratio_apply t e w').symm.trans (ratio_apply t e' w'))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction