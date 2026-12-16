module

public import ANNS.ChapterII.RingedProduct

/-! # II.3.103–104. The identity and the inverse line

The inverse is constructed by gluing the reciprocals of the transition functions.
Tensor cancellation is an isomorphism of module sheaves. -/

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

def trivial (X : RingedSpace.{u}) : Framing (SheafOfModules.unit (ring X)) where
  I := Opens X
  family U := U
  total := top_unique (le_iSup (fun U : Opens X ↦ U) ⊤)
  frame _ := Iso.refl _

theorem unit_invertible (X : RingedSpace.{u}) :
    Modules.Invertible (SheafOfModules.unit (ring X)) := Framing.frames_iff.mp ⟨trivial X⟩

theorem unit_class (X : RingedSpace.{u}) :
    lineClass _ (unit_invertible X) = 0 := by
  apply (remark_3_104 X).injective
  rw [map_zero,remark_3_104_apply _ (trivial X)]
  have ha : (trivial X).a = 0 := by
    funext t
    apply (unitSection X _).injective
    apply Additive.toMul.injective
    exact Units.ext rfl
  have hz : cl (trivial X).a (trivial X).closed = 0 :=
    (cl_zero_iff _ _).mpr ⟨0,(map_zero _).trans ha.symm⟩
  exact (congrArg (leg (units X).obj 1 (trivial X).total) hz).trans (map_zero _)

def inverseLine (h : Modules.Invertible M) : Modules.Mod X :=
  (framing ⟨M,h⟩).atlas.dual.moduleSheaf

theorem inverse_invertible (h : Modules.Invertible M) : Modules.Invertible (inverseLine h) :=
  (framing ⟨M,h⟩).atlas.dual.invertible

theorem inverse_class (h : Modules.Invertible M) :
    lineClass _ (inverse_invertible h) = -lineClass M h := by
  apply (remark_3_104 X).injective
  rw [map_neg,remark_3_104_apply h (framing ⟨M,h⟩)]
  exact (ofData_cech (framing ⟨M,h⟩).atlas.dual).trans (Atlas.dual_cech _)

theorem class_eq_iff (h : Modules.Invertible M) (k : Modules.Invertible N) :
    lineClass M h = lineClass N k ↔ Nonempty (M ≅ N) :=
  ⟨fun e ↦ Quotient.exact e,fun e ↦ Quotient.sound e⟩

theorem cancel (h : Modules.Invertible M) :
    Nonempty ((Modules.tensor (inverseLine h)).obj M ≅ SheafOfModules.unit (ring X)) := by
  apply (class_eq_iff (Framing.invertible_tensor h (inverse_invertible h))
    (unit_invertible X)).mp
  rw [Framing.remark_3_104_tensor h (inverse_invertible h),inverse_class,unit_class,add_neg_cancel]

theorem cancel' (h : Modules.Invertible M) :
    Nonempty ((Modules.tensor M).obj (inverseLine h) ≅ SheafOfModules.unit (ring X)) := by
  apply (class_eq_iff (Framing.invertible_tensor (inverse_invertible h) h)
    (unit_invertible X)).mp
  rw [Framing.remark_3_104_tensor (inverse_invertible h) h,inverse_class,unit_class,neg_add_cancel]

end Descent
end ANNS.ChapterII.Ringed
