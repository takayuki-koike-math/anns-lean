module

public import ANNS.ChapterI.ExtPresentations
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! # Concrete finite-sum interfaces for mathlib Ext -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace ANNS.ExtFiniteSums

universe w u
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]

/-- Ext is contravariantly invariant under an isomorphism of its first argument. -/
def congrLeft {X Y : C} (e : X ≅ Y) (Z : C) (n : ℕ) : Ext X Z n ≃+ Ext Y Z n where
  toFun x := (Ext.mk₀ e.inv).comp x (zero_add n)
  invFun y := (Ext.mk₀ e.hom).comp y (zero_add n)
  left_inv x := by simp [Ext.mk₀_comp_mk₀_assoc]
  right_inv y := by simp [Ext.mk₀_comp_mk₀_assoc]
  map_add' x y := by simp

variable {R : Type u} [Ring R]

/-- Ext of an ordinary product type, using mathlib's binary biproduct theorem. -/
def prod (X Y Z : ModuleCat.{u} R) (n : ℕ) :
    Ext (ModuleCat.of R (X × Y)) Z n ≃+ Ext X Z n × Ext Y Z n :=
  (congrLeft (ModuleCat.biprodIsoProd X Y).symm Z n).trans Ext.biprodAddEquiv

/-- Ext of an ordinary finite dependent product, using the finite biproduct theorem. -/
def pi {ι : Type} [Fintype ι] (X : ι → ModuleCat.{u} R) (Z : ModuleCat.{u} R) (n : ℕ) :
    Ext (ModuleCat.of R (∀ i, X i)) Z n ≃+ ∀ i, Ext (X i) Z n :=
  (congrLeft (ModuleCat.biproductIsoPi X).symm Z n).trans
    (Ext.biproductAddEquiv (biproduct.isBilimit X) Z n)

end ANNS.ExtFiniteSums
