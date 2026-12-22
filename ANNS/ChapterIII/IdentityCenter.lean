module

public import ANNS.ChapterIII.IdentityBlowup
public import ANNS.ChapterIII.SequenceOver

/-! # ANNS III.2.71–72. Extending a blow-up at a smooth closed center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
open Cartier Cartier.Pullback LocalEquation Fractions
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable {I : DefiningIdeal R}

theorem smooth_on (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hw : AnalyticSubset R W) (h : W ⊆ range i.val.base)
    (hs : Smooth T (i.val.base ⁻¹' W)) : Smooth R W := by
  refine ⟨hw,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := h hx
  obtain ⟨n,hn⟩ := hs.2 y hx
  exact ⟨n,(SmoothLocus.open_iff i W).mpr hn⟩

theorem extend_universal (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base) (a : Over ρ (i.val.base ⁻¹' W))
    (d : BlowsUp (vanishing T (i.val.base ⁻¹' W)) ρ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Over π W ∧
      BlowsUp (vanishing R W) π ∧ Nonempty (Square i ρ π) := by
  obtain ⟨G,π,m,⟨D⟩⟩ := extend_modification i h hr hw hs a
  refine ⟨G,π,m,D.blowsUp ?_ ?_ ?_,⟨D⟩⟩
  · rwa [support_vanishing hw]
  · rwa [support_vanishing hw]
  · rwa [vanishing_pull]

theorem extend_center (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base) {Z : Set T.space} (hz : Z ⊆ i.val.base ⁻¹' W)
    (a : Over ρ Z) (s : Smooth T Z) (d : BlowsUp (vanishing T Z) ρ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Stage π (i.val.base '' Z) ∧
      Nonempty (Square i ρ π) := by
  have hm := analytic_image i hw hs a.analytic hz
  have e := Set.preimage_image_eq Z (embedding i).injective
  have hi : i.val.base '' Z ⊆ range i.val.base := image_subset_range _ _
  obtain ⟨G,π,m,k,D⟩ := extend_universal (ρ := ρ) i h hr hm hi (by rwa [e]) (by rwa [e])
  exact ⟨G,π,.universal m (smooth_on i hm hi (by rwa [e])) k,D⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
