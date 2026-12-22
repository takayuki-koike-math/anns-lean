module

public import ANNS.ChapterIII.TowerIdentityMaps

/-! # ANNS III.2.72. Extending locally finite towers by the identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Extend
variable {b : M ⟶ R} [LocallyRingedSpace.IsOpenImmersion b.val]
variable {Z : Set T.space}

/-- Enlarging the open on which the identity is glued need not enlarge the
exceptional set. This is needed when the remaining centres leave a compact set. -/
theorem small_over (D : Square i ρ π) (B : Square b (𝟙 M) π)
    (h : IsComplexSpace R) (hr : Reduced R)
    (hw : AnalyticSubset R W) (hd : Dense Wᶜ)
    (hs : W ⊆ range i.val.base) (hb : range b.val.base = Wᶜ)
    (hz : Z ⊆ i.val.base ⁻¹' W) (a : Over ρ Z) :
    Over π (i.val.base '' Z) := by
  have hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base := by
    intro x
    by_cases hx : x ∈ W
    · exact Or.inl (hs hx)
    exact Or.inr (hb.ge hx)
  have ha := analytic_image i hw hs a.analytic hz
  have hm : Over ρ (i.val.base ⁻¹' (i.val.base '' Z)) := by
    rwa [Set.preimage_image_eq _ (embedding i).injective]
  obtain ⟨N,τ,k,⟨E⟩⟩ := extend_modification i h hr ha (image_subset_range _ _) hm
  have m := k.enlarge hw hd (image_subset_iff.mpr hz)
  obtain ⟨C⟩ := off_square m
  have hi : range (inclusion R (outside m.analytic)).val.base = Wᶜ :=
    OpenLift.incl_range _ _
  obtain ⟨e,he⟩ := compare_open b (inclusion R (outside m.analytic)) (hb.trans hi.symm)
  have ho := iso_open e
  have C' : Nonempty (Square b (𝟙 M) τ) := by
    refine ⟨⟨e.hom ≫ C.lift,comp_open _ _,?_,?_⟩⟩
    · rw [Category.assoc,C.on_id,he,Category.id_comp]
    · rw [hb,← hi,← C.full]
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨e.hom.val.base y,rfl⟩
      rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := (underlyingHomeo e).surjective y
      exact ⟨z,rfl⟩
  obtain ⟨u,hu⟩ := compare D E B C'.some hc
  have iso := iso_over (D.source B hc h a.source) k.source
    (D.reduced B hc hr a.sourceReduced) k.sourceReduced u
  rw [← hu]
  exact iso.comp k ha k.downstairs Subset.rfl (empty_subset _)

theorem small_stage (D : Square i ρ π) (B : Square b (𝟙 M) π)
    (h : IsComplexSpace R) (hr : Reduced R)
    (hw : AnalyticSubset R W) (hd : Dense Wᶜ)
    (hs : W ⊆ range i.val.base) (hb : range b.val.base = Wᶜ)
    (hz : Z ⊆ i.val.base ⁻¹' W) (s : Stage ρ Z) :
    Stage π (i.val.base '' Z) := by
  have k := small_over D B h hr hw hd hs hb hz s.over
  have he := Set.preimage_image_eq Z (embedding i).injective
  have hin : i.val.base '' Z ⊆ range i.val.base := image_subset_range _ _
  refine .universal k (smooth_on i k.analytic hin (by rw [he];exact s.smooth)) ?_
  apply D.blowsUp
  · rwa [support_vanishing k.analytic]
  · rwa [support_vanishing k.analytic]
  rw [vanishing_pull,he]
  exact RegularCenter.universal s

end Extend

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
