module

public import ANNS.ChapterI.IntegralSimplicialCochainIso

/-! # Actual pullback composition and transport across simplicial squares -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.Integral.SimplicialCochains

universe u v
variable {X Y Z : SSet.{u}} (F : Type v) [AddCommGroup F]

theorem cohomologyPullback_id (n : ℕ) (x : Cohomology X F n) : cohomologyPullback F (𝟙 X) n x=x := by
  obtain ⟨c,rfl⟩ := (NonnegativeCohomology.boundaries (differential X F) (differential_square X F) n).mkQ_surjective x
  rfl

theorem cohomologyPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : Cohomology Z F n) :
    cohomologyPullback F (f ≫ g) n x=cohomologyPullback F f n (cohomologyPullback F g n x) := by
  obtain ⟨c,rfl⟩ := (NonnegativeCohomology.boundaries (differential Z F) (differential_square Z F) n).mkQ_surjective x
  rfl

variable {X' Y' : SSet.{u}} (eX : X ≅ X') (eY : Y ≅ Y') (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : eX.hom ≫ g=f ≫ eY.hom)

include h in
theorem cohomology_square (n : ℕ) (x : Cohomology Y' F n) :
    cohomologyPullback F f n (cohomologyIso F eY n x)=
      cohomologyIso F eX n (cohomologyPullback F g n x) := by
  change cohomologyPullback F f n (cohomologyPullback F eY.hom n x)=
    cohomologyPullback F eX.hom n (cohomologyPullback F g n x)
  rw [← cohomologyPullback_comp,← cohomologyPullback_comp,h]

include h in
theorem cohomologyPullback_bijective_of_square (n : ℕ)
    (hg : Function.Bijective (cohomologyPullback F g n)) :
    Function.Bijective (cohomologyPullback F f n) := by
  have he : cohomologyPullback F f n=(cohomologyIso F eX n).toLinearMap.comp
      ((cohomologyPullback F g n).comp (cohomologyIso F eY n).symm.toLinearMap) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (cohomologyIso F eY n).surjective x
    change cohomologyPullback F f n (cohomologyIso F eY n y)=
      cohomologyIso F eX n (cohomologyPullback F g n ((cohomologyIso F eY n).symm (cohomologyIso F eY n y)))
    rw [LinearEquiv.symm_apply_apply]
    exact cohomology_square F eX eY f g h n y
  rw [he]
  exact (cohomologyIso F eX n).bijective.comp (hg.comp (cohomologyIso F eY n).symm.bijective)

theorem cohomologyPullback_bijective_of_restriction_square
    {P Q R S : SSet.{u}} (i : P ⟶ Q) (j : R ⟶ S) (a : P ⟶ R) (b : Q ⟶ S)
    (hs : i ≫ b=a ≫ j) (n : ℕ)
    (hi : Function.Bijective (cohomologyPullback F i n))
    (hj : Function.Bijective (cohomologyPullback F j n))
    (ha : Function.Bijective (cohomologyPullback F a n)) :
    Function.Bijective (cohomologyPullback F b n) := by
  let e := LinearEquiv.ofBijective (cohomologyPullback F i n) hi
  have he : cohomologyPullback F b n=e.symm.toLinearMap.comp
      ((cohomologyPullback F a n).comp (cohomologyPullback F j n)) := by
    apply LinearMap.ext
    intro x
    apply e.injective
    change cohomologyPullback F i n (cohomologyPullback F b n x)=
      e (e.symm (cohomologyPullback F a n (cohomologyPullback F j n x)))
    rw [LinearEquiv.apply_symm_apply,← cohomologyPullback_comp,← cohomologyPullback_comp,hs]
  rw [he]
  exact e.symm.bijective.comp (ha.comp hj)

end ANNS.Integral.SimplicialCochains
