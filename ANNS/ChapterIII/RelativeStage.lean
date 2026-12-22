module

public import ANNS.ChapterIII.RelativePoint

/-! # ANNS III.2.71–72. Extending the exact stage of a locally finite tower -/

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
variable {A : Set T.space} {n : ℕ}

open PointBlowup

theorem extend_single (a : Stage ρ A) (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base) (ho : SmoothOff R W) (ha : A ⊆ i.val.base ⁻¹' W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Stage π (i.val.base '' A) ∧
      Nonempty (Square i ρ π) := by
  cases a with
  | @point T k x n hp =>
    let := k.hausdorff
    let e := k.chart.identification
    have := iso_open e
    have := comp_open e.hom i
    have hm := manifold_of_open i h hs ho k
    obtain ⟨G,π,g,⟨D⟩⟩ := canonical_extension (origin k hp) (e.hom ≫ i) hm
    rw [image_singleton]
    exact ⟨G,π,g,Square.pre_iso e i D⟩
  | @chart X _ _ _ M p n c =>
    rw [image_singleton]
    exact canonical_extension c i (manifold_of_open i h hs ho M.manifold)
  | universal m s d =>
    exact extend_center i h hr hw hs ha m s d

/-- The admissible edge of a tower, including an isomorphism used for padding. -/
def Edge (ρ : S ⟶ T) (A : Set T.space) : Prop :=
  Over ρ ∅ ∨ ∃ Z, Stage ρ Z ∧ Z ⊆ A

theorem extend_edge (a : Edge ρ A) (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base) (ho : SmoothOff R W) (ha : A ⊆ i.val.base ⁻¹' W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Edge π W ∧ Nonempty (Square i ρ π) := by
  rcases a with m | ⟨Z,b,hz⟩
  · exact ⟨R,𝟙 R,.inl (identity_over h hr),Square.over_id i m⟩
  obtain ⟨G,π,d,D⟩ := extend_single b i h hr hw hs ho (hz.trans ha)
  exact ⟨G,π,.inr ⟨_,d,image_subset_iff.mpr (hz.trans ha)⟩,D⟩

theorem Edge.modification (a : Edge ρ A) (ha : AnalyticSubset T A) (hd : Dense Aᶜ) :
    Over ρ A := by
  rcases a with m | ⟨Z,b,hz⟩
  · exact m.enlarge ha hd (empty_subset _)
  · exact b.over.enlarge ha hd hz

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
