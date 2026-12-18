module

public import Oka.HyperProperFamily

/-! Properness of the first map and of the image over a further base, for a prescribed total support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : TopCat.of Y ⟶ TopCat.of Z} {E : Set X}

theorem proper_first [T2Space Y] [LocallyCompactSpace Y] (p : IsProperMap (fun x : E => g (f x.val))) :
    IsProperMap (fun x : E => f x.val) := by
  let F := fun x : E => f x.val
  have h : Continuous F := f.hom.continuous.comp continuous_subtypeVal
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨h,?_⟩
  intro B b
  exact (p.isCompact_preimage (b.image g.hom.continuous)).of_isClosed_subset
    (b.isClosed.preimage h) (fun x e => ⟨F x,e,rfl⟩)

theorem proper_second (p : IsProperMap (fun x : E => g (f x.val))) :
    IsProperMap (fun y : f '' E => g y.val) := by
  let F : E → f '' E := fun x => ⟨f x.val,x.val,x.property,rfl⟩
  let G : f '' E → Z := fun y => g y.val
  have h : Continuous F :=
    (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _
  have k : Function.Surjective F := by
    rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨g.hom.continuous.comp continuous_subtypeVal,?_,?_⟩
  · intro B e
    have b : IsClosed (G '' (F '' (F ⁻¹' B))) := by
      rw [image_image]
      exact p.isClosedMap _ (e.preimage h)
    rwa [image_preimage_eq B k] at b
  · intro z
    have b : IsCompact (F '' (F ⁻¹' (G ⁻¹' {z}))) :=
      (p.isCompact_preimage (isCompact_singleton (x := z))).image h
    rwa [image_preimage_eq _ k] at b
end Oka.Grauert.Hyper
