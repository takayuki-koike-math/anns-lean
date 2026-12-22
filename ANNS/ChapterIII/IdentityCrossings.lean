module

public import ANNS.ChapterIII.IdentityComponents
public import ANNS.ChapterIII.CrossingSlice

/-! # ANNS III.2.71–72. Descent of simple normal crossings on the full support -/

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

open Crossings

theorem codim_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (W : Set R.space) (x : T.space) :
    Codimension.atPoint R W (i.val.base x) = Codimension.atPoint T (i.val.base ⁻¹' W) x := by
  unfold Codimension.atPoint Codimension.ambient Codimension.inside
  rw [Dimension.open_eq i x,Branches.open_dimension i x W]

theorem simple_in (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) (hw : AnalyticSubset R W) (hs : W ⊆ range i.val.base)
    (a : Simple T (i.val.base ⁻¹' W)) : Simple R W := by
  refine ⟨⟨⟨h,hw,?_⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := hs hx
    rw [codim_open i]
    exact a.1.1.2.2 y hx
  · intro x hx
    obtain ⟨y,rfl⟩ := hs hx
    exact NormalAt.open_image i (a.1.2 y hx)
  · intro Z hz x hx
    obtain ⟨y,rfl⟩ := hs (hz.1.2.2 hx)
    have hm := component_in i (example_2_31_i h) hw hs hz
    obtain ⟨n,hn⟩ := a.2 _ hm y hx
    exact ⟨n,(SmoothLocus.open_iff i Z).mpr hn⟩

namespace Square

variable (D : Square i ρ π)

include D in
theorem simple (h : IsComplexManifold G) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base)
    (a : Simple S (ρ.val.base ⁻¹' (i.val.base ⁻¹' W))) :
    Simple G (π.val.base ⁻¹' W) := by
  apply simple_in D.lift h (analytic_preimage hw π) (D.above_support hs)
  rwa [← D.compare_set]

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
