module

public import ANNS.ChapterIII.StrictFiberVanish

/-! # ANNS III.2.71–72. Product with the closed subspace as the inverse image closed subspace -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1540000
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

open ANNS.ChapterIII.Coherence
variable {J : DefiningIdeal T}

variable (Q : Data R J.object)

theorem Data.cancel_subset (h : IsComplexSpace S) {f g : S ⟶ Q.obj}
    (he : f ≫ P.subset Q = g ≫ P.subset Q) : f = g := by
  apply Q.ext h
  · rw [← P.subset_left Q,← Category.assoc,← Category.assoc,he]
  apply (cancel_mono J.inclusionMap).mp
  rw [Category.assoc,Category.assoc,← P.subset_right Q,← Category.assoc,← Category.assoc,he]

theorem Data.subset_factor (h : IsComplexSpace S) {f : S ⟶ P.obj}
    (hf : (extendIdeal P.right J).Vanishes f) :
    ∃ u : S ⟶ Q.obj, u ≫ P.subset Q = f := by
  rw [pull_vanishes] at hf
  obtain ⟨v,hv,_⟩ := (J.universal _).mp hf
  refine ⟨Q.pair h (f ≫ P.left) v,P.ext h ?_ ?_⟩
  · rw [Category.assoc,P.subset_left,Q.pair_left]
  rw [Category.assoc,P.subset_right,← Category.assoc,Q.pair_right,hv]

theorem Data.fiber_iso (hj : LocallyFinitelyGenerated J.asModule) :
    ∃ e : (extendIdeal P.right J).object ≅ Q.obj,
      e.hom ≫ P.subset Q = (extendIdeal P.right J).inclusionMap := by
  let K := extendIdeal P.right J
  let l := K.lift _ (P.subset_vanishes Q)
  have hl : l ≫ K.inclusionMap = P.subset Q := K.lift_comp _ _
  obtain ⟨u,hu⟩ := P.subset_factor Q (K.closed_space P.complex (extend_finite _ hj))
    (IteratedQuotient.vanishes_self K)
  refine ⟨⟨u,l,?_,?_⟩,hu⟩
  · apply (cancel_mono K.inclusionMap).mp
    rw [Category.assoc,hl,hu,Category.id_comp]
  apply P.cancel_subset Q Q.complex
  rw [Category.assoc,hu,hl,Category.id_comp]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
