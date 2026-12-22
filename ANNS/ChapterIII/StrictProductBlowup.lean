module

public import ANNS.ChapterIII.StrictProductGraph

/-! # ANNS III.2.71–72. The product of a universal blow-up and a reduced complex space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L N : LocRingSpC}
variable (P : Data R T)

open Cartier Cartier.Pullback Modification

variable {I : DefiningIdeal T} {π : S ⟶ T}

theorem Data.blowsUp (Q : Data R S) (d : BlowsUp I π) :
    BlowsUp (extendIdeal P.right I) (P.change Q π) := by
  refine ⟨Q.complex,P.complex,?_,?_⟩
  · rw [← extend_comp,P.change_right,extend_comp]
    exact invertible_on_reduced Q.right Q.complex Q.reduced d.invertible
      (Q.dense (StrictBlowup.dense d.source d.invertible))
  intro L f h hi
  rw [← extend_comp] at hi
  obtain ⟨u,hu,hv⟩ := d.universal (f ≫ P.right) h hi
  refine ⟨Q.pair h (f ≫ P.left) u,?_,?_⟩
  · apply P.ext h
    · rw [Category.assoc,P.change_left,Q.pair_left]
    · rw [Category.assoc,P.change_right,← Category.assoc,Q.pair_right,hu]
  intro w hw
  apply Q.ext h
  · rw [Q.pair_left,← hw,Category.assoc,P.change_left]
  rw [Q.pair_right]
  apply hv
  rw [Category.assoc,← P.change_right,← Category.assoc,hw]

theorem Data.over (Q : Data R S) (a : Over π I.support) (d : BlowsUp I π) :
    Over (P.change Q π) (extendIdeal P.right I).support := by
  apply over_of_blowup (P.blowsUp Q d) P.reduced Q.reduced _ _ (P.proper Q π a.proper)
  · rw [extend_support]
    exact analytic_preimage a.analytic _
  rw [extend_support]
  exact P.dense a.downstairs

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
