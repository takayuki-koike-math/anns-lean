module

public import ANNS.ChapterIII.IdentitySteps
public import ANNS.ChapterIII.AnalyticFiniteUnion
public import ANNS.ChapterIII.IrreducibleClosedSpace

/-! # ANNS III.2.71–72. Irreducible components in an open containing the full support -/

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

open Components

theorem irreducible_in (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hw : AnalyticSubset R W) (hs : W ⊆ range i.val.base)
    (hW : Components.Irreducible R W) :
    Components.Irreducible T (i.val.base ⁻¹' W) := by
  have k := space_out i h
  have hi := analytic_preimage hw i
  have ha (A : Set T.space) (a : AnalyticSubset T A) :
      AnalyticSubset R (i.val.base '' ((i.val.base ⁻¹' W) ∩ A)) := by
    apply analytic_image i hw hs _ inter_subset_left
    exact Branches.analytic_all.mpr fun x => Branches.germs_inter k
      (Branches.analytic_germ hi x) (Branches.analytic_germ a x)
  have hm (A : Set T.space) (s : W ⊆ i.val.base '' ((i.val.base ⁻¹' W) ∩ A)) :
      i.val.base ⁻¹' W ⊆ A := by
    intro x hx
    obtain ⟨y,hy,e⟩ := s hx
    exact (embedding i).injective e ▸ hy.2
  constructor
  · obtain ⟨x,hx⟩ := hW.1
    obtain ⟨y,rfl⟩ := hs hx
    exact ⟨y,hx⟩
  intro A B a b u
  refine (hW.2 _ _ (ha A a) (ha B b) ?_).imp (hm A) (hm B)
  intro x hx
  obtain ⟨y,rfl⟩ := hs hx
  exact (u hx).imp (fun ha => ⟨y,⟨hx,ha⟩,rfl⟩) (fun hb => ⟨y,⟨hx,hb⟩,rfl⟩)

theorem component_in (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hw : AnalyticSubset R W) (hs : W ⊆ range i.val.base)
    {Z : Set R.space} (hz : Z ∈ Components.components R W) :
    i.val.base ⁻¹' Z ∈ Components.components T (i.val.base ⁻¹' W) := by
  have has : Z ⊆ range i.val.base := hz.1.2.2.trans hs
  refine ⟨⟨analytic_preimage hz.1.1 i,irreducible_in i h hz.1.1 has hz.1.2.1,
    Set.preimage_mono hz.1.2.2⟩,?_⟩
  intro A hA hle
  have ht : i.val.base '' A ∈ parts R W :=
    ⟨analytic_image i hw hs hA.1 hA.2.2,Components.Irreducible.image i hA.2.1,
      image_subset_iff.mpr hA.2.2⟩
  have hu : Z ⊆ i.val.base '' A := by
    rw [← Set.image_preimage_eq_of_subset has]
    exact image_mono hle
  exact image_subset_iff.mp (hz.2 ht hu)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
