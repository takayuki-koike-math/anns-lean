module

public import ANNS.ChapterIII.IdentitySmoothOutside

/-! # ANNS III.2.71–72. Composition of full open squares and the isomorphism case -/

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

namespace Square

def compose {N : LocRingSpC} {τ : C ⟶ S} {σ : N ⟶ G}
    (D : Square i ρ π) (E : Square D.lift τ σ) :
    Square i (τ ≫ ρ) (σ ≫ π) where
  lift := E.lift
  immersion := E.immersion
  comm := by rw [← Category.assoc,E.comm,Category.assoc,D.comm,Category.assoc]
  full := by rw [E.full,D.full]; rfl

theorem over_id (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : Over ρ ∅) : Nonempty (Square i ρ (𝟙 R)) := by
  obtain ⟨e,rfl⟩ := iso_of_empty a
  have := iso_open e
  refine ⟨⟨e.hom ≫ i,comp_open _ _,Category.comp_id _,?_⟩⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨e.hom.val.base y,rfl⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (underlyingHomeo e).surjective y
    exact ⟨z,hy⟩

end Square

theorem extend_stage (a : Stage ρ A) (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base) (ho : SmoothOff R W) (ha : A ⊆ i.val.base ⁻¹' W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π W 1 ∧ Nonempty (Square i ρ π) := by
  cases a with
  | point k hp =>
    exact extend_point k hp i (manifold_of_open i h hs ho k) (ha (mem_singleton _))
  | @chart X _ _ _ M p n c =>
    exact extend_chart c i (manifold_of_open i h hs ho M.manifold) (ha (mem_singleton _))
  | universal m s d =>
    obtain ⟨G,π,g,D⟩ := extend_center i h hr hw hs ha m s d
    exact ⟨G,π,.single g (image_subset_iff.mpr ha),D⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
