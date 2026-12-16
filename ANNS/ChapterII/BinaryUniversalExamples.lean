module

public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Topology.Category.TopCat.Limits.Products

/-! # ANNS II.3.31–32. Concrete binary products and disjoint unions -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v

def example_3_31 (X Y : Type u) : Limits.prod X Y ≅ X × Y :=
  Types.binaryProductIso X Y

def example_3_31_pairing (T X Y : Type*) : (T → X × Y) ≃ (T → X) × (T → Y) where
  toFun f := (Prod.fst ∘ f, Prod.snd ∘ f)
  invFun g t := (g.1 t,g.2 t)
  left_inv _ := rfl
  right_inv _ := rfl

def example_3_31_top (X Y : TopCat.{u}) : Limits.prod X Y ≅ TopCat.of (X × Y) :=
  TopCat.prodIsoProd X Y

def example_3_31_grp (X Y : GrpCat.{u}) : Limits.prod X Y ≅ GrpCat.of (X × Y) :=
  limit.isoLimitCone (GrpCat.binaryProductLimitCone X Y)

def example_3_31_mod {R : Type u} [Ring R] (X Y : ModuleCat.{v} R) :
    Limits.prod X Y ≅ ModuleCat.of R (X × Y) :=
  limit.isoLimitCone (ModuleCat.binaryProductLimitCone X Y)

def example_3_32 (X Y : Type u) : Limits.coprod X Y ≅ X ⊕ Y :=
  Types.binaryCoproductIso X Y

def example_3_32_cases (X Y T : Type*) : (X ⊕ Y → T) ≃ (X → T) × (Y → T) where
  toFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  invFun g := Sum.elim g.1 g.2
  left_inv _ := by funext z; cases z <;> rfl
  right_inv _ := rfl

theorem example_3_32_unique {X Y T : Type*} (a : X → T) (b : Y → T) :
    ∃! f : X ⊕ Y → T, f ∘ Sum.inl = a ∧ f ∘ Sum.inr = b :=
  ⟨Sum.elim a b, ⟨rfl,rfl⟩, fun _ h ↦ (example_3_32_cases X Y T).injective
    (Prod.ext h.1 h.2)⟩

end ANNS.ChapterII
