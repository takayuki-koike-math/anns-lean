module

public import ANNS.ChapterII.SoftRingModules

/-! # ANNS II.3.64. Sheaf endomorphisms given by central scalar multiplication -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable (F : SheafOfModules.{u} R)

def Central (a : R.obj.obj (op ⊤)) : Prop :=
  ∀ (U : Opens X) (r : R.obj.obj (op U)), Commute (R.obj.map (homOfLE (le_top : U ≤ ⊤)).op a) r

def scaleApp (a : R.obj.obj (op ⊤)) (ha : Central R a) (U : Opens X) :
    F.val.obj (op U) ⟶ F.val.obj (op U) :=
  ModuleCat.ofHom
    { toFun := scaleSection R F a
      map_add' _ _ := smul_add _ _ _
      map_smul' r x := by
        change _ • (r • x) = r • (_ • x)
        rw [← mul_smul,← mul_smul,(ha U r).eq] }

def scaleEndo (a : R.obj.obj (op ⊤)) (ha : Central R a) : F ⟶ F where
  val := {
    app := fun U ↦ scaleApp R F a ha U.unop
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      ext x
      let j : op (⊤ : Opens X) ⟶ U := (homOfLE (le_top : U.unop ≤ ⊤)).op
      change R.obj.map (j ≫ i) a • (F.val.map i x : F.val.obj V) =
        (F.val.map i (R.obj.map j a • x) : F.val.obj V)
      rw [PresheafOfModules.map_smul, R.obj.map_comp]
      rfl }

theorem scale_stalk (a : R.obj.obj (op ⊤)) (ha : Central R a) (x : X) (z : stalkObj R x F) :
    (stalkMap R x (scaleEndo R F a ha)).hom z = scalarGerm R x a • z := by
  obtain ⟨U,hx,s,hs⟩ := TopCat.Presheaf.exists_germ_eq F.val.presheaf (x := x) z
  have h : family R F (U := U) s x = z := (family_eq R F _ x hx).trans hs
  rw [← h]
  exact (mapFamily_eq R (scaleEndo R F a ha) (U := U) s x hx).trans (scale_germ R F a s x hx)

theorem scale_support (a : R.obj.obj (op ⊤)) (ha : Central R a)
    {D : Set X} (hd : IsClosed D) (h : ∀ x ∉ D, scalarGerm R x a = 0) :
    endSupport R F (scaleEndo R F a ha) ⊆ D := by
  refine closure_minimal ?_ hd
  intro x hx
  by_contra hn
  apply hx
  apply ModuleCat.hom_ext
  ext z
  rw [scale_stalk,h x hn,zero_smul]
  rfl

end SheafModules

end ANNS.ChapterII
