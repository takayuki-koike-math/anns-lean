module

public import Oka.HyperIntervalFunctor
public import Oka.HyperTermPage

/-! Chain maps give morphisms of the triangulated spectral objects for the cochain filtration. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 147000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {K L M : CochainComplex.Plus C}
variable {a b c d e f : EInt} {i j k : ℤ}
open DerivedCategory
variable (u : K ⟶ L)

def induced (a b : EInt) : piece K a b ⟶ piece L a b :=
  Plus.Q.map (ObjectProperty.homMk (bandMap u.hom a b))

theorem induced_step (l : a ≤ c) (r : b ≤ d) :
    induced u a b ≫ step L l r = step K l r ≫ induced u c d := by
  apply Plus.ι.map_injective
  rw [Functor.map_comp,Functor.map_comp]
  change Q.map (bandMap u.hom a b) ≫ Q.map (move L.obj l r) =
    Q.map (move K.obj l r) ≫ Q.map (bandMap u.hom c d)
  rw [← Q.map_comp,← Q.map_comp,bandMap_move]

theorem induced_connect (l : a ≤ b) (r : b ≤ c) :
    connecting K l r ≫ (Plus.ι.map (induced u a b))⟦(1 : ℤ)⟧' =
      Plus.ι.map (induced u b c) ≫ connecting L l r :=
  triangleOfSESδ_naturality (cut_exact K.obj l r) (cut_exact L.obj l r)
    (splitMap u.hom l r)

theorem induced_delta (l : a ≤ b) (r : b ≤ c) :
    delta K l r ≫ (induced u a b)⟦(1 : ℤ)⟧' = induced u b c ≫ delta L l r := by
  apply Plus.ι.map_injective
  rw [Functor.map_comp,Functor.map_comp]
  apply (cancel_mono ((Plus.ι.commShiftIso (1 : ℤ)).hom.app (piece L a b))).mp
  rw [assoc,assoc,delta_image]
  have t := (Plus.ι.commShiftIso (1 : ℤ)).hom.naturality (induced u a b)
  simp only [Functor.comp_map] at t
  rw [t,← assoc,delta_image,induced_connect]

def towerMap : tower K ⟶ tower L where
  hom :=
    { app D := induced u (D.obj' 0) (D.obj' 1)
      naturality _ _ φ := (induced_step u (leOfHom (φ.app 0)) (leOfHom (φ.app 1))).symm }
  comm f g := induced_delta u (leOfHom f) (leOfHom g)
end Oka.Grauert.Hyper.Terms
