module

public import ANNS.ChapterIII.PrincipalDiscreteChart

/-! # ANNS III.2.71–72. Transporting simple crossings over the full divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.VanishingOrder IsLocalRing ComplexTangent
open PointBlowup
open QuotientCoherence (germAt)
open scoped ENat nonZeroDivisors
variable {n m k : ℕ} {I : DefiningIdeal R} {x : R.space}
open IdentityGluing
open Crossings LocalCoordinates
variable {W Z : Set R.space} {π : T ⟶ R} {ρ : S ⟶ T}

open Components

theorem component_image (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hw : AnalyticSubset R W) (hs : W ⊆ range i.val.base)
    {A : Set T.space} (ha : A ∈ components T (i.val.base ⁻¹' W)) :
    i.val.base '' A ∈ components R W := by
  refine ⟨⟨analytic_image i hw hs ha.1.1 ha.1.2.2,ha.1.2.1.image i,
    image_subset_iff.mpr ha.1.2.2⟩,?_⟩
  intro B hb he
  have hb' : i.val.base ⁻¹' B ∈ parts T (i.val.base ⁻¹' W) :=
    ⟨analytic_preimage hb.1 i,irreducible_in i h hb.1 (hb.2.2.trans hs) hb.2.1,
      preimage_mono hb.2.2⟩
  have k := image_mono (f := i.val.base) (ha.2 hb' (image_subset_iff.mp he))
  rwa [Set.image_preimage_eq_of_subset (hb.2.2.trans hs)] at k

theorem simple_pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (g : IsComplexManifold T) (hs : W ⊆ range i.val.base) (a : Simple R W) :
    Simple T (i.val.base ⁻¹' W) := by
  have hw := a.1.1.2.1
  refine ⟨⟨⟨g,analytic_preimage hw i,?_⟩,fun y hy => normal_pull i (a.1.2 _ hy)⟩,?_⟩
  · intro y hy
    rw [← codim_open i]
    exact a.1.1.2.2 _ hy
  intro A ha y hy
  have hac := component_image i (example_2_31_i a.1.1.1) hw hs ha
  obtain ⟨k,hk⟩ := a.2 _ hac _ (mem_image_of_mem _ hy)
  have hm := (SmoothLocus.open_iff i _).mp hk
  rw [Set.preimage_image_eq _ (embedding i).injective] at hm
  exact ⟨k,hm⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
