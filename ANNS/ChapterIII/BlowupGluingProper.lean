module

public import ANNS.ChapterIII.BlowupGluingComplex

/-! # ANNS III.2.71–72. Properness over every compact subset by a finite subcover -/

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

theorem compact_over (i : ι) (hp : (P i).Proper) {K : Set R.space}
    (hs : K ⊆ (P i).region) (hk : IsCompact K) :
    IsCompact ((projection P).val.base ⁻¹' K) := by
  have he : (projection P).val.base ⁻¹' K =
      (enter P i).val.base '' ((P i).proj.val.base ⁻¹' K) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := (enter_range P i).ge (show x ∈
        (projection P).val.base ⁻¹' ((P i).region : Set R.space) from hs hx)
      rw [mem_preimage,enter_base] at hx
      exact ⟨_,hx,rfl⟩
    rintro ⟨y,hy,rfl⟩
    rw [mem_preimage,enter_base]
    exact hy
  rw [he]
  exact (hp _ hs hk).image (enter P i).val.base.hom.continuous

theorem proper (h : IsComplexSpace R) (c : Covers P) (hp : ∀ i, (P i).Proper) :
    IsProperMap (projection P).val.base := by
  let _ := h.hausdorff
  let _ := remark_2_30 h
  have local_compact (x : R.space) : ∃ D : Set R.space,
      x ∈ interior D ∧ IsCompact ((projection P).val.base ⁻¹' D) := by
    obtain ⟨i,hi⟩ := c x
    obtain ⟨D,hd,hx,hs⟩ := exists_compact_subset (P i).region.isOpen hi
    exact ⟨D,hx,compact_over P i (hp i) hs hd⟩
  choose D hx hd using local_compact
  refine (isProperMap_iff_isCompact_preimage (X := (total P).space) (Y := R.space)).mpr
    ⟨(projection P).val.base.hom.continuous,fun K hk => ?_⟩
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun x => interior (D x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  apply (t.finite_toSet.isCompact_biUnion (fun x _ => hd x)).of_isClosed_subset
    (hk.isClosed.preimage (projection P).val.base.hom.continuous)
  intro y hy
  obtain ⟨x,hxt,hxy⟩ := mem_iUnion₂.mp (ht hy)
  exact mem_iUnion₂.mpr ⟨x,hxt,show (projection P).val.base y ∈ D x from interior_subset hxy⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing
