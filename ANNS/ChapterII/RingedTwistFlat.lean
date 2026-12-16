module

public import ANNS.ChapterII.RingedTwistAssoc

/-! # II.3.105. Tensoring with any invertible module is an exact equivalence -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}

theorem whisker_bijective (C : pre X) (f : A ⟶ B) (U : Opens X)
    (hf : Function.Bijective (f.app (op U))) :
    Function.Bijective ((C ◁ f).app (op U)) := by
  let g : (show ModuleCat (R X U) from A.obj (op U)) ⟶
      (show ModuleCat (R X U) from B.obj (op U)) := f.app' (op U)
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).mpr hf
  exact (ConcreteCategory.isIso_iff_bijective
    ((tensorLeft (show ModuleCat (R X U) from C.obj (op U))).map g)).mp inferInstance

def productIso (c : Framing M) (e : Framing N) :
    raw (base M ⊗ base N) ≅ Modules.tensor (c.prodAtlas e).moduleSheaf := by
  let f := c.preTensor e
  letI : ∀ L, IsIso ((rawMap f).app L) := fun L ↦
    local_iso (base L ◁ f) (Atlas.common_total c.atlas e.atlas)
      (fun i U h ↦ whisker_bijective _ _ _ (c.joint_bijective e i h))
  have : IsIso (rawMap f) := NatIso.isIso_of_isIso_app _
  exact asIso (rawMap f)

def cancelIso (c : Framing M) (e : Framing N)
    (i : (Modules.tensor N).obj M ≅ SheafOfModules.unit (ring X)) :
    Modules.tensor M ⋙ Modules.tensor N ≅ 𝟭 (Modules.Mod X) :=
  (double M e).symm ≪≫ productIso c e ≪≫
    rawIso ((underlying X).mapIso ((c.tensorIso e).symm ≪≫ i)) ≪≫ tensorUnit X

def equivalence (h : Modules.Invertible M) : Modules.Mod X ≌ Modules.Mod X :=
  let c := framing ⟨M,h⟩
  let e := framing ⟨inverseLine h,inverse_invertible h⟩
  CategoryTheory.Equivalence.mk (Modules.tensor M) (Modules.tensor (inverseLine h))
    (cancelIso c e (cancel h).some).symm (cancelIso e c (cancel' h).some)

theorem invertible_flat (h : Modules.Invertible M) : Modules.Flat M :=
  ⟨inferInstanceAs (PreservesFiniteLimits (equivalence h).functor),
    inferInstanceAs (PreservesFiniteColimits (equivalence h).functor)⟩

end Twist
end Descent
end ANNS.ChapterII.Ringed
