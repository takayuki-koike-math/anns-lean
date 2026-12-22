module

public import ANNS.ChapterIII.BlowupGluingTotal

/-! # ANNS III.2.71–72. Separation and second countability descend along the entire inverse images -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open Product (Admits)
open ANNS.ChapterIII.Coherence
attribute [local instance] OpenLift.incl_open
variable {R T S L : LocRingSpC} {I : DefiningIdeal R}

attribute [local instance] Piece.enter_open
variable {ι : Type} (P : ι → Piece I)

attribute [local instance] enter_open

def Covers : Prop := ∀ x : R.space, ∃ i, x ∈ (P i).region

theorem hausdorff (h : IsComplexSpace R) : T2Space (total P).space := by
  let _ := h.hausdorff
  constructor
  intro x y hxy
  by_cases e : (projection P).val.base x = (projection P).val.base y
  · obtain ⟨i,p,hp⟩ := cover P x
    let _ := (P i).complex.hausdorff
    have he : x ∈ range (enter P i).val.base := ⟨p,hp⟩
    apply separate_in (enter P i) hxy he
    rw [enter_range,mem_preimage,← e]
    exact (enter_range P i).le he
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation (X := R.space) e
  exact ⟨_,_,hu.preimage (projection P).val.base.hom.continuous,
    hv.preimage (projection P).val.base.hom.continuous,hx,hy,hd.preimage _⟩

theorem countable (h : IsComplexSpace R) (c : Covers P) :
    SecondCountableTopology (total P).space := by
  let _ := h.countable
  obtain ⟨A,hA,hc⟩ := isLindelof_univ.elim_countable_subcover
    (fun i => ((P i).region : Set R.space)) (fun i => (P i).region.isOpen)
    (fun x _ => mem_iUnion.mpr (c x))
  let _ := hA.to_subtype
  let V := fun i : A => (range (enter P i.val).val.base : Set (total P).space)
  have hv (i : A) : IsOpen (V i) := (embedding (enter P i.val)).isOpen_range
  have ht (i : A) : SecondCountableTopology (V i) := by
    let _ := (P i.val).complex.countable
    let e : (P i.val).obj.space ≃ₜ V i := (embedding (enter P i.val)).isEmbedding.toHomeomorph
    exact e.symm.secondCountableTopology
  apply secondCountableTopology_of_countable_cover hv
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hc (mem_univ ((projection P).val.base x)))
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,(enter_range P i).ge hx⟩

theorem complex (h : IsComplexSpace R) (c : Covers P) : IsComplexSpace (total P) := by
  refine ⟨hausdorff P h,countable P h c,?_⟩
  intro x
  obtain ⟨i,y,rfl⟩ := cover P x
  exact space_in (enter P i) (P i).complex y

theorem reduced (hr : ∀ i, Reduced (P i).obj) : Reduced (total P) := by
  intro x
  obtain ⟨i,y,rfl⟩ := cover P x
  exact reduced_in (enter P i) (hr i) y

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing
