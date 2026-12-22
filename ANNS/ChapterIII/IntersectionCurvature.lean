module

public import ANNS.ChapterIII.IntersectionNumber
public import ANNS.ChapterIII.IntersectionPullback

/-! # ANNS III.2.142. The normalization formula (199) for the curvature period, including reducible curves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open HolBundle Picard.Curve
variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X}

variable {Z₀ : Set A.object.space} (c : Curve A.object Z₀) (a : A.Pure 2)
    (r : Sources A.object Z₀) (L : HolBundle.Object A 1)

abbrev onComponent (P : Components.components A.object Z₀) :=
  term c A.manifold (A.pure_iff.mpr a) r P

abbrev Triangulations :=
  ∀ P : Components.components A.object Z₀, (onComponent c a r P).Triangles

def intersection : Picard.Classes A.object →+ ℤ :=
  number c A.manifold (A.pure_iff.mpr a) r

def curvatureSum (t : Triangulations c a r) (g : L.data.Metric) : ℝ :=
  ∑ P ∈ indices c A.manifold, (onComponent c a r P).integral L (t P) g

theorem formula_199 (t : Triangulations c a r) (g : L.data.Metric) :
    curvatureSum c a r L t g = (intersection c a r (Line.cl L) : ℝ) := by
  rw [curvatureSum,intersection,number_eq,Int.cast_sum]
  exact Finset.sum_congr rfl fun P _ => Branch.integral_eq _ _ _ _

theorem curvature_independent (t t' : Triangulations c a r) (g g' : L.data.Metric) :
    curvatureSum c a r L t g = curvatureSum c a r L t' g' := by
  rw [formula_199,formula_199]

theorem integral_actual (t : Triangulations c a r)
    (g : ∀ P, ((onComponent c a r P).pulled L).data.Metric) :
    (∑ P ∈ indices c A.manifold, (onComponent c a r P).period (t P)
      ((onComponent c a r P).pulled L) (g P)) =
    (intersection c a r (Line.cl L) : ℝ) := by
  rw [intersection,number_eq,Int.cast_sum]
  exact Finset.sum_congr rfl fun P _ => Branch.normalized _ _ _ _

theorem integral_tensor (t : Triangulations c a r)
    (M N : HolBundle.Object A 1) (he : (Line.cl N : Picard.Classes A.object) =
      (Line.cl L : Picard.Classes A.object) + Line.cl M)
    (g : L.data.Metric) (k : M.data.Metric) (j : N.data.Metric) :
    curvatureSum c a r N t j = curvatureSum c a r L t g + curvatureSum c a r M t k := by
  rw [formula_199,formula_199,formula_199,he,map_add,Int.cast_add]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection