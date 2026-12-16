module

public import ANNS.ChapterII.RingedRankLinear
public import ANNS.ChapterII.RingedGlue
public import ANNS.ChapterII.RingedTuples

/-! # ANNS II.3.103, II.3.108. Linear families natural on every subopen. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}

abbrev Families (M N : Modules.Mod X) (U : Opens X) :=
  ∀ i : {V : Opens X // V ≤ U}, sec M i.val →ₗ[R X i.val] sec N i.val

instance familyModule (M N : Modules.Mod X) (U : Opens X) :
    Module (R X U) (Families M N U) :=
  letI (i : {V : Opens X // V ≤ U}) :
      Module (R X U) (sec M i.val →ₗ[R X i.val] sec N i.val) :=
    Module.compHom _ (resR i.property)
  inferInstanceAs (Module (R X U)
    (∀ i : {V : Opens X // V ≤ U}, sec M i.val →ₗ[R X i.val] sec N i.val))

def sections (M N : Modules.Mod X) (U : Opens X) : Submodule (R X U) (Families M N U) where
  carrier := {f | ∀ {V T : Opens X} (i : V ≤ U) (j : T ≤ V) (s : sec M V),
    resM j (f ⟨V,i⟩ s) = f ⟨T,j.trans i⟩ (resM j s)}
  zero_mem' := by
    intro V T i j s
    exact map_zero (N.val.map (homOfLE j).op).hom
  add_mem' := by
    intro f g hf hg V T i j s
    exact (res_add j _ _).trans (congrArg₂ (· + ·) (hf i j s) (hg i j s))
  smul_mem' := by
    intro r f hf V T i j s
    change resM j (resR i r • f ⟨V,i⟩ s) = resR (j.trans i) r • f ⟨T,j.trans i⟩ (resM j s)
    rw [res_smul,Atlas.compR,hf i j s]

abbrev atOpen (f : sections M N U) (h : V ≤ U) : sec M V →ₗ[R X V] sec N V :=
  f.val ⟨V,h⟩

theorem natural (f : sections M N U) (i : V ≤ U) (j : T ≤ V) (s : sec M V) :
    resM j (atOpen f i s) = atOpen f (j.trans i) (resM j s) := f.property i j s

theorem ext {f g : sections M N U}
    (h : ∀ {V : Opens X} (i : V ≤ U) (s : sec M V), atOpen f i s = atOpen g i s) : f = g :=
  Subtype.ext (funext fun i ↦ LinearMap.ext (h i.property))

def restrict (h : V ≤ U) : sections M N U →+ sections M N V where
  toFun f := ⟨fun i ↦ atOpen f (i.property.trans h),fun i j ↦ natural f (i.trans h) j⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restrict_smul (i : V ≤ U) (r : R X U) (f : sections M N U) :
    restrict i (r • f) = resR i r • restrict i f := by
  apply ext
  intro T k s
  exact congrArg (fun a ↦ a • atOpen f (k.trans i) s) (Atlas.compR k i r).symm

def groups (M N : Modules.Mod X) : X.carrier.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (sections M N U.unop)
  map i := AddCommGrpCat.ofHom (restrict i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

end ANNS.ChapterII.Ringed.InternalHom
