module

public import ANNS.ChapterIII.IntersectionPrimes
public import ANNS.ChapterIII.IntersectionMatrix

/-! # ANNS III.2.144. Symmetry for transverse supports, with unrelated choices of resolutions -/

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

variable (D E : Cycle R) (t : Transverse R (Weil.support D.val) (Weil.support E.val))

include t in
theorem entry_count {P Q : Component R}
    (hp : P ∈ active D.val D.compact) (hq : Q ∈ active E.val E.compact) :
    entry h b r P Q = ((P.val ∩ Q.val).ncard : ℤ) := by
  rw [entry_eq h b r P Q (active_compact D P hp)]
  exact prime_transverse h b r P Q _
    (t.primes h ((mem_active _ _ _).mp hp) ((mem_active _ _ _).mp hq))

include t in
theorem signed_count :
    pair h b r D E.val = ∑ P ∈ active D.val D.compact,∑ Q ∈ active E.val E.compact,
      D.val.val P * E.val.val Q * ((P.val ∩ Q.val).ncard : ℤ) := by
  rw [double_sum]
  refine Finset.sum_congr rfl fun P hp => Finset.sum_congr rfl fun Q hq => ?_
  rw [entry_count h b r D E t hp hq]

include t in
theorem transverse_symmetry (s : Resolver R) :
    pair h b r D E.val = pair h b s E D.val := by
  apply pair_comm_of_entries
  intro P hp Q hq
  rw [entry_count h b r D E t hp hq,entry_count h b s E D t.symm hq hp,inter_comm]

include t in
theorem transverse_independent (s : Resolver R) :
    pair h b r D E.val = pair h b s D E.val := by
  rw [signed_count h b r D E t,signed_count h b s D E t]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection