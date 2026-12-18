module

public import Oka.HyperIntervalDerived

/-! Naturality of the boundary under simultaneous changes of the three endpoints. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 149000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable (K : CochainComplex.Plus C)
variable {a b c d e f : EInt} {i j k : ℤ}
open DerivedCategory
variable (l : a ≤ b) (r : b ≤ c)
variable (u : d ≤ e) (v : e ≤ f) (p : a ≤ d) (q : b ≤ e) (s : c ≤ f)

omit [HasDerivedCategory.{w} C] in
def cutMap : cut K.obj l r ⟶ cut K.obj u v where
  τ₁ := move K.obj p q
  τ₂ := move K.obj p s
  τ₃ := move K.obj q s
  comm₁₂ := by
    symm
    change move K.obj (a := a) le_rfl r ≫ move K.obj p s =
      move K.obj p q ≫ move K.obj (a := d) le_rfl v
    rw [move_comp,move_comp]
  comm₂₃ := by
    symm
    change move K.obj l (b := c) le_rfl ≫ move K.obj q s =
      move K.obj p s ≫ move K.obj u (b := f) le_rfl
    rw [move_comp,move_comp]

theorem connect_natural : connecting K l r ≫ (Plus.ι.map (step K p q))⟦(1 : ℤ)⟧' =
    Plus.ι.map (step K q s) ≫ connecting K u v :=
  triangleOfSESδ_naturality (cut_exact K.obj l r) (cut_exact K.obj u v)
    (cutMap K l r u v p q s)

theorem delta_natural : delta K l r ≫ (step K p q)⟦(1 : ℤ)⟧' =
    step K q s ≫ delta K u v := by
  apply Plus.ι.map_injective
  rw [Functor.map_comp,Functor.map_comp]
  apply (cancel_mono ((Plus.ι.commShiftIso (1 : ℤ)).hom.app (piece K d e))).mp
  rw [assoc,assoc,delta_image]
  have t := (Plus.ι.commShiftIso (1 : ℤ)).hom.naturality (step K p q)
  simp only [Functor.comp_map] at t
  rw [t,← assoc,delta_image,connect_natural]
end Oka.Grauert.Hyper.Terms
