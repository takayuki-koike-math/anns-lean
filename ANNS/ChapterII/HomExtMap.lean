module

public import ANNS.ChapterII.SplittingClassCech
public import ANNS.ChapterII.TensorHomAdjunction
public import ANNS.ChapterII.StalkBasisFree
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! # ANNS II.3.47, II.3.61, II.3.108. Apply the exact internal Hom functor and evaluate the extension at the identity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.HomExt

open Modules InternalHom SheafModules
open OrderedCech OrderedCech.Comparison CategoryTheory.Abelian
attribute [local instance] ANNS.ChapterII.sections_additive has_ext enough
universe u
variable {X : RingedSpace.{u}} {L M N P : Modules.Mod X}
    {C : ShortComplex (Modules.Mod X)} {n : ℕ} (hm : FiniteLocallyFree M)

abbrev F (M : Modules.Mod X) := functor M ⋙ Underlying.forgetAb (ring X)

abbrev H (M N : Modules.Mod X) (n : ℕ) := Underlying.H (homSheaf M N) n

include hm in
theorem injective (N : Modules.Mod X) [h : Injective N] :
    Injective (homSheaf M N) := by
  have := (StalkBasis.flat hm.locallyFree).1
  exact (TensorHom.adjunction M).map_injective N h

include hm in
theorem exact : ExactFunctor (F M) := by
  obtain ⟨h,k⟩ := proposition_3_108_exact hm
  exact ⟨inferInstance,inferInstance⟩

def origin (M : Modules.Mod X) : H M M 0 :=
  (Sheaf.H.equiv₀.{u} ((F M).obj M) (isTerminalTop (α := Opens X))).symm
    (globals M M (𝟙 M))

def send (N : Modules.Mod X) (n : ℕ) : Ext.{u} M N n →+ H M N n := by
  obtain ⟨h,k⟩ := exact hm
  exact {
    toFun := fun x ↦ (origin M).comp (Ext.mapExactFunctor.{u} (F M) x) (zero_add n)
    map_zero' := by rw [Ext.mapExactFunctor_zero,Ext.comp_zero]
    map_add' := by intro x y; rw [Ext.mapExactFunctor_add,Ext.comp_add] }

end ANNS.ChapterII.Ringed.HomExt
