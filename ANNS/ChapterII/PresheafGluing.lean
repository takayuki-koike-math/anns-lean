module

public import Mathlib.Topology.Sheaves.SheafCondition.EqualizerProducts
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # ANNS II.3.50–53. Presheaves, restrictions and descent by equalizers -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u v w

variable {X : TopCat.{u}} {C : Type v} [Category.{w} C]

abbrev definition_3_50 (X : TopCat.{u}) (C : Type v) [Category.{w} C] :=
  (Opens X)ᵒᵖ ⥤ C

def definition_3_50_restrict (F : X.Presheaf C) {U V : Opens X} (h : V ≤ U) :
    F.obj (op U) ⟶ F.obj (op V) :=
  F.map (homOfLE h).op

theorem definition_3_50_trans (F : X.Presheaf C) {U V W : Opens X}
    (h : V ≤ U) (k : W ≤ V) :
    definition_3_50_restrict F h ≫ definition_3_50_restrict F k =
      definition_3_50_restrict F (k.trans h) := by
  unfold definition_3_50_restrict
  rw [← F.map_comp]
  rfl

def remark_3_51 (F : X.Sheaf C) : IsTerminal (F.obj.obj (op ⊥)) :=
  TopCat.Sheaf.isTerminalOfEmpty F

theorem remark_3_51_zero [HasZeroObject C] [HasZeroMorphisms C] (F : X.Sheaf C) :
    IsZero (F.obj.obj (op ⊥)) :=
  (isZero_zero C).of_iso ((remark_3_51 F).uniqueUpToIso (isZero_zero C).isTerminal)

theorem remark_3_52 [HasProducts.{u} C] (F : X.Presheaf C) :
    F.IsSheaf ↔ F.IsSheafEqualizerProducts :=
  F.isSheaf_iff_isSheafEqualizerProducts

def remark_3_53 (C : Type v) [Category.{w} C] (X : TopCat.{u}) :
    (TopCat.Sheaf.forget C X).FullyFaithful :=
  CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _

section Concrete
variable {FC : C → C → Type*} {CC : C → Type*}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory C FC]
    [HasLimitsOfSize.{u,u} C] [(forget C).ReflectsIsomorphisms]
    [PreservesLimitsOfSize.{u,u} (forget C)]

theorem definition_3_50_gluing (F : X.Presheaf C) :
    F.IsSheaf ↔ ∀ ⦃I : Type u⦄ (U : I → Opens X) (s : ∀ i, ToType (F.obj (op (U i)))),
      F.IsCompatible U s → ∃! t, F.IsGluing U s t :=
  F.isSheaf_iff_isSheafUniqueGluing

theorem remark_3_52_gluing (F : X.Presheaf C) :
    F.IsSheafUniqueGluing ↔ F.IsSheafEqualizerProducts :=
  (F.isSheaf_iff_isSheafUniqueGluing).symm.trans (remark_3_52 F)

end Concrete

end ANNS.ChapterII
