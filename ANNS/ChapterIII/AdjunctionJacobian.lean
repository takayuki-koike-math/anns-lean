module

public import ANNS.ChapterIII.AdjunctionRegion

/-! # ANNS III.2.145 and Exercise III.3(i). Determinants on ambient and curve frames -/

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

open Atlas
variable {x p q : X} {n : ℕ} (a : A.Pure n)

def jac (p q x : X) : ℂ :=
  factor (Tangent.canonical a) p q x

theorem jac_eq (hp : x ∈ (a.coord p).source) (hq : x ∈ (a.coord q).source) :
    jac a p q x =
      (ANNS.ChapterIII.Jacobian.hol ((a.coord p).symm.trans (a.coord q)) (a.coord p x)).det :=
  Tangent.canonical_transition a p q hp hq

theorem velocity_area (b : A.Pure 2) (hp : x ∈ (b.coord p).source)
    (hq : x ∈ (b.coord q).source) (v w : H 2) :
    area (b.velocity p q x v) (b.velocity p q x w) = jac b p q x * area v w := by
  rw [← b.velocity_matrix,← b.velocity_matrix,area_change,jac_eq b hp hq]

theorem velocity_one (b : A.Pure 1) (hp : x ∈ (b.coord p).source)
    (hq : x ∈ (b.coord q).source) : b.velocity p q x 1 = jac b p q x • (1:H 1) := by
  rw [← b.velocity_matrix,jac_eq b hp hq,Matrix.det_fin_one]
  funext i
  fin_cases i
  simp [Matrix.mulVec,dotProduct]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction