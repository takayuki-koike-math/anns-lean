module

public import ANNS.ChapterII.CechBaseColimit

/-! # ANNS II.3.79–81. Composition and identities hold on cochains, on each cover and on the colimit. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.BaseMap

universe u

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext enough
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {n m : ℕ}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}

variable (f : Y ⟶ X) (a : F ⟶ (push f).obj G)


abbrev identity (F : AbSheaf X) : F ⟶ (push (𝟙 X)).obj F := 𝟙 F

abbrev compose (g : Z ⟶ Y) (b : G ⟶ (push g).obj B) : F ⟶ (push (g ≫ f)).obj B :=
  a ≫ (push f).map b

theorem onCoh_id (x : Hc F U n) :
    onCoh (𝟙 X) (identity F) U n x = x := by
  obtain ⟨z,hz,rfl⟩ := cl_surj x
  rw [cl_onC]
  rfl

theorem onC_comp (g : Z ⟶ Y) (b : G ⟶ (push g).obj B) (x : A F U n) :
    onC (g ≫ f) (compose f a g b) U n x =
      onC g b (family f U) n (onC f a U n x) := rfl

theorem onCoh_comp (g : Z ⟶ Y) (b : G ⟶ (push g).obj B) (x : Hc F U n) :
    onCoh (g ≫ f) (compose f a g b) U n x =
      onCoh g b (family f U) n (onCoh f a U n x) := by
  obtain ⟨z,hz,rfl⟩ := cl_surj x
  rw [cl_onC,cl_onC,cl_onC]
  rfl

theorem pullGlobal_id (x : Global F n) : pullGlobal (𝟙 X) (identity F) n x = x := by
  obtain ⟨D,z,rfl⟩ := global_rep _ _ x
  rw [pullGlobal_leg,onCoh_id]
  rfl

theorem pullGlobal_comp (g : Z ⟶ Y) (b : G ⟶ (push g).obj B) (x : Global F n) :
    pullGlobal (g ≫ f) (compose f a g b) n x =
      pullGlobal g b n (pullGlobal f a n x) := by
  obtain ⟨D,z,rfl⟩ := global_rep _ _ x
  rw [pullGlobal_leg,pullGlobal_leg,pullGlobal_leg,onCoh_comp]
  rfl

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
