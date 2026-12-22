module

public import ANNS.ChapterIII.StrictProductBlowup

/-! # ANNS III.2.71–72. Strict transformation of the graph constructs the blow-up of any pullback with dense unit locus -/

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

open Cartier Cartier.Pullback Modification

variable {I : DefiningIdeal T} {π : S ⟶ T}

variable {J : DefiningIdeal R}

/-- Existence of the reduced proper modification and the universal property
tested on every complex space. -/
def Admits (J : DefiningIdeal R) : Prop :=
  ∃ (L : LocRingSpC) (q : L ⟶ R), Over q J.support ∧ BlowsUp J q

theorem graph_transform (P : Data R T) (Q : Data R S) (a : Over π I.support) (d : BlowsUp I π)
    (h : IsComplexSpace R) (hr : Reduced R) (f : R ⟶ T)
    (hd : Dense (f.val.base ⁻¹' I.supportᶜ)) :
    Admits (extendIdeal f I) := by
  have he : extendIdeal (P.graph h f) (extendIdeal P.right I) = extendIdeal f I := by
    rw [← extend_comp,P.graph_right]
  have hs : (P.graph h f).val.base ⁻¹' (extendIdeal P.right I).support =
      (extendIdeal f I).support := by
    rw [← extend_support,he]
  have hn : Dense ((P.graph h f).val.base ⁻¹' (extendIdeal P.right I).supportᶜ) := by
    rw [preimage_compl,hs,extend_support]
    exact hd
  obtain ⟨q,_,hq,dq⟩ := restrict_blowup (P.over Q a d) (P.blowsUp Q d)
    (P.closed h f) rfl h hr (P.analytic h f) hn
  exact ⟨_,q,hs ▸ hq,he ▸ dq⟩

theorem Admits.pull (hi : Admits I) (h : IsComplexSpace R) (hr : Reduced R)
    (f : R ⟶ T) (hd : Dense (f.val.base ⁻¹' I.supportᶜ)) :
    Admits (extendIdeal f I) := by
  obtain ⟨S,π,a,d⟩ := hi
  obtain ⟨P⟩ := exists_data h hr a.target a.targetReduced
  obtain ⟨Q⟩ := exists_data h hr a.source a.sourceReduced
  exact graph_transform P Q a d h hr f hd

theorem Admits.point (h : IsComplexSpace T) (hr : Reduced T) (p : T.space)
    (hd : Dense ({p} : Set T.space)ᶜ) : Admits (vanishing T {p}) := by
  obtain ⟨S,π,a,d⟩ := Coordinates.point h hr hd
  exact ⟨_,π,by rw [support_vanishing a.analytic]; exact a,d⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
