module

public import ANNS.ChapterII.RingedGlue

/-! # II.3.104. Gluing compatible isomorphisms of modules -/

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

namespace LocalMap
variable (f : LocalMap M N P) (hp : iSup P = ⊤)

def Bijective : Prop := ∀ i {T : Opens X} (h : T ≤ P i), Function.Bijective (f.map i h)

variable (hf : f.Bijective)

def equiv (i : ι) (h : T ≤ P i) : sec M T ≃ₗ[R X T] sec N T :=
  LinearEquiv.ofBijective (f.map i h) (hf i h)

def inverse : LocalMap N M P where
  map i _ h := (f.equiv hf i h).symm.toLinearMap
  natural := by
    intro i D T h k a
    apply (hf i (k.trans h)).injective
    change f.map i (k.trans h) (resM k ((f.equiv hf i h).symm a)) =
      f.equiv hf i (k.trans h) ((f.equiv hf i (k.trans h)).symm _)
    rw [← f.natural i h k,LinearEquiv.apply_symm_apply]
    exact congrArg (resM k) ((f.equiv hf i h).apply_symm_apply a)
  agree := by
    intro i j T h k a
    apply (hf i h).injective
    rw [f.agree i j h k ((f.equiv hf j k).symm.toLinearMap a)]
    exact ((f.equiv hf i h).apply_symm_apply a).trans ((f.equiv hf j k).apply_symm_apply a).symm

theorem comp_eq (g : LocalMap N M P) (h : ∀ i {T : Opens X} (k : T ≤ P i) (a : sec M T),
    g.map i k (f.map i k a) = a) : f.hom hp ≫ g.hom hp = 𝟙 M := by
  ext T a
  change g.app hp (f.app hp a) = a
  apply sec_ext hp
  intro i
  rw [g.formula hp _ i _ inf_le_right, f.formula hp _ i _ inf_le_right,h]

def iso : M ≅ N where
  hom := f.hom hp
  inv := (f.inverse hf).hom hp
  hom_inv_id := f.comp_eq hp _ (fun i _ k a ↦ (f.equiv hf i k).symm_apply_apply a)
  inv_hom_id := (f.inverse hf).comp_eq hp _ (fun i _ k a ↦ (f.equiv hf i k).apply_symm_apply a)

end LocalMap
end Descent
end ANNS.ChapterII.Ringed
