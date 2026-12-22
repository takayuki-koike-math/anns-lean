module

public import ANNS.ChapterIII.CurveIndexFormula

/-! # ANNS III.2, (197). The finite support and the sum indexed by actual points of the curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Weil Principal
variable (h : IsComplexManifold R) (b : PureDim R 1)

def order (D : Weil.Divisor R) (x : R.space) : ℤ := D.val (point h b x)

theorem order_ne (D : Weil.Divisor R) (x : R.space) :
    order h b D x ≠ 0 ↔ x ∈ Weil.support D := by
  constructor
  · exact fun hp => ⟨point h b x,hp,rfl⟩
  rintro ⟨P,hP,hx⟩
  rwa [order,point_eq h b x P hx]

variable [CompactSpace R.space]
def pointSupport (D : Weil.Divisor R) : Finset R.space :=
  (points D).map (pointEquiv h b).symm.toEmbedding

theorem mem_pointSupport (D : Weil.Divisor R) (x : R.space) :
    x ∈ pointSupport h b D ↔ x ∈ Weil.support D := by
  rw [← order_ne h b D x,pointSupport,Finset.mem_map]
  constructor
  · rintro ⟨P,hP,rfl⟩
    change D.val (pointEquiv h b ((pointEquiv h b).symm P)) ≠ 0
    rw [Equiv.apply_symm_apply]
    exact (mem_points D P).mp hP
  · exact fun hx => ⟨pointEquiv h b x,(mem_points D _).mpr hx,Equiv.symm_apply_apply _ _⟩

theorem mass_sum (D : Weil.Divisor R) :
    mass R D = ∑ x ∈ pointSupport h b D, order h b D x := by
  rw [pointSupport,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro P _
  change D.val P = D.val (pointEquiv h b ((pointEquiv h b).symm P))
  rw [Equiv.apply_symm_apply]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex