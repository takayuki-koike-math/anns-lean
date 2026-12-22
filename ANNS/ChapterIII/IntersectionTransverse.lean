module

public import ANNS.ChapterIII.IntersectionCount

/-! # ANNS III.2.143. Transverse intersections with a reduced effective divisor -/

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

open IsLocalRing AnalyticGeometry.Codimension Principal
variable {x : R.space}

open Cartier.Pullback Cartier.Puncture Components
variable (c : Curve R Z) (h : IsComplexManifold R) (b : PureDim R 2)
    (r : Sources R Z) (P : components R Z)

variable {D : Weil.Divisor R} (hd : Weil.Effective D)
    (t : Transverse R Z (Weil.support D))

include t in
theorem proposition_2_143 (d : Reduced D) :
    (Z ∩ Weil.support D).Finite ∧
      number c h b r (lineOf h D) = ((Z ∩ Weil.support D).ncard : ℤ) := by
  obtain ⟨I,hi,e⟩ := weighted c h b r d.effective t
  rw [← hi]
  refine ⟨I.finite_toSet,?_⟩
  rw [e,Set.ncard_coe_finset]
  calc
    _ = ∑ _ ∈ I,(1:ℤ) := Finset.sum_congr rfl fun x hx => by
      rw [d.weight_eq (hi.le hx).2,Nat.cast_one]
    _ = _ := by simp

include hd in
theorem disjoint_zero (hdis : Disjoint Z (Weil.support D)) :
    number c h b r (lineOf h D) = 0 := by
  have t' : Transverse R Z (Weil.support D) :=
    fun _ hx => False.elim ((Set.disjoint_left.mp hdis hx.1) hx.2)
  obtain ⟨I,hi,e⟩ := weighted c h b r hd t'
  have hI : I = ∅ := Finset.coe_injective (by rw [hi,Finset.coe_empty,Set.disjoint_iff_inter_eq_empty.mp hdis])
  rw [e,hI,Finset.sum_empty]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection