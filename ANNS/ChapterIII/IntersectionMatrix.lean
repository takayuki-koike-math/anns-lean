module

public import ANNS.ChapterIII.IntersectionPrime

/-! # ANNS III.2.144. A matrix for the compact divisor pairing and its symmetry criterion -/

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

open Weil Principal Modification

variable (h : IsComplexManifold R) (b : PureDim R 2) (r : Resolver R)

def entry (P Q : Component R) : ℤ := componentDegree h b r P (lineOf h (single Q))

theorem entry_eq (P Q : Component R) (hc : IsCompact P.val) :
    entry h b r P Q = pair h b r (unitCycle P hc) (single Q) := by
  rw [entry,componentDegree,dite_eq_left hc,pair_prime]

theorem double_sum (D E : Cycle R) :
    pair h b r D E.val = ∑ P ∈ active D.val D.compact,∑ Q ∈ active E.val E.compact,
      D.val.val P * E.val.val Q * entry h b r P Q := by
  rw [definition_2_144,lineOf_sum h E.val E.compact]
  apply Finset.sum_congr rfl
  intro P _
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id,mul_assoc]
  rfl

theorem pair_comm_of_entries (s : Resolver R) (D E : Cycle R)
    (hs : ∀ P ∈ active D.val D.compact, ∀ Q ∈ active E.val E.compact,
      entry h b r P Q = entry h b s Q P) :
    pair h b r D E.val = pair h b s E D.val := by
  rw [double_sum,double_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Q hq
  apply Finset.sum_congr rfl
  intro P hp
  rw [hs P hp Q hq,mul_comm (D.val.val P)]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection