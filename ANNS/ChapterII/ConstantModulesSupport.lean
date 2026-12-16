module

public import ANNS.ChapterII.ConstantModulesRestore
public import ANNS.ChapterII.AbelianSupportsComparison
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.AB

/-! # ANNS II.3.58, II.3.66. The module of supported sections for an actual sheaf valued in modules. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.ConstantRing

universe u
variable {X : TopCat.{u}} {A : Type u} [Ring A]
variable (Φ : Supports X)
attribute [local instance] lemma_3_69

abbrev constMap (X : TopCat.{u}) (A : Type u) [Ring A] :
    constRing X A ⟶ (ring X A).obj :=
  toSheafify (Opens.grothendieckTopology X) (constRing X A)

abbrev fixed (F : modules X A) :=
  extend (R := ring X A) (constMap X A) F

def withSupport (F : modules X A) : Submodule A (F.obj.obj (op ⊤)) where
  carrier := {s | supp (ring X A) (F := fixed F) s ∈ Φ.sets}
  zero_mem' := (supported (ring X A) Φ (fixed F)).zero_mem
  add_mem' := (supported (ring X A) Φ (fixed F)).add_mem
  smul_mem' a s hs := by
    have h := (supported (ring X A) Φ (fixed F)).smul_mem ((constMap X A).app (op ⊤) a)
      (show s ∈ supported (ring X A) Φ (fixed F) from hs)
    have e := ((unitHom (constMap X A) F).hom.app (op ⊤)).hom.map_smul a s
    exact (congrArg (fun x : (fixed F).val.obj (op ⊤) ↦
      x ∈ supported (ring X A) Φ (fixed F)) e).mpr h

theorem support_mem (F : modules X A) (s : F.obj.obj (op ⊤)) :
    s ∈ withSupport Φ F ↔ AbelianSupports.support ((forgetAction X A).obj F) s ∈ Φ.sets := by
  rw [← AbelianSupports.support_eq]
  rfl

def induced {F G : modules X A} (f : F ⟶ G) :
    withSupport Φ F →ₗ[A] withSupport Φ G where
  toFun s := ⟨f.hom.app (op ⊤) s.val,
    (supportedMap (ring X A) (extendMap (constMap X A) f) Φ s).property⟩
  map_add' _ _ := Subtype.ext (map_add (f.hom.app (op ⊤)).hom _ _)
  map_smul' _ _ := Subtype.ext (map_smul (f.hom.app (op ⊤)).hom _ _)

def Γ (A : Type u) [Ring A] (Φ : Supports X) : modules X A ⥤ ModuleCat.{u} A where
  obj F := ModuleCat.of A (withSupport Φ F)
  map f := ModuleCat.ofHom (induced Φ f)
  map_id _ := rfl
  map_comp _ _ := rfl

instance Γ_additive : (Γ A Φ).Additive where
  map_add := by intro M N f g; rfl

end ANNS.ChapterII.SheafModules.ConstantRing
