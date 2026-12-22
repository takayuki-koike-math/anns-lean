module

public import Oka.HyperIntervalNatural

/-! The filtration by cochain degree as a spectral object in the bounded-below derived category. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable (K : CochainComplex.Plus C)
variable {a b c d e f : EInt} {i j k : ℤ}
open DerivedCategory

def segments : ComposableArrows EInt 1 ⥤ DerivedCategory.Plus C where
  obj D := piece K (D.obj' 0) (D.obj' 1)
  map φ := step K (leOfHom (φ.app 0)) (leOfHom (φ.app 1))
  map_id D := step_id K _ _
  map_comp φ ψ := (step_comp K (leOfHom (φ.app 0)) (leOfHom (φ.app 1))
    (leOfHom (ψ.app 0)) (leOfHom (ψ.app 1))).symm

def tower : Triangulated.SpectralObject (DerivedCategory.Plus C) EInt where
  ω₁ := segments K
  δ' :=
    { app D := delta K (leOfHom (D.map' 0 1)) (leOfHom (D.map' 1 2))
      naturality D E φ := (delta_natural K
        (leOfHom (D.map' 0 1)) (leOfHom (D.map' 1 2))
        (leOfHom (E.map' 0 1)) (leOfHom (E.map' 1 2))
        (leOfHom (φ.app 0)) (leOfHom (φ.app 1)) (leOfHom (φ.app 2))).symm }
  distinguished' D := distinguished K (leOfHom (D.map' 0 1)) (leOfHom (D.map' 1 2))
end Oka.Grauert.Hyper.Terms
