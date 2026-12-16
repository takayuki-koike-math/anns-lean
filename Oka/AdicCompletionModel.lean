module

public import Oka.AdicIdealAction
public import Oka.AdicMathlibTower
public import Oka.AdicFormalFunctions

/-! Explicit model of the completed stalk by mathlib AdicCompletion, with compatibility on every germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Parameter ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {L K N : SheafOfModules.{0} S} {l m : List (Coeff S ⊤)}


abbrev ideal (l : List (Coeff S ⊤)) : Ideal (Coeff S ⊤) := Ideal.span {x | x ∈ l}

variable (L) (l)

def model :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p L
    let _ := scalarTower D c p L
    AdicCompletion (ideal l) (G c L p) ≃ₗ[ℂ] completed D c p L l :=
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p L
  let _ := scalarTower D c p L
  Tower.identified (generated l) (fun n => multiples D c p L (mixed l n))
    (power_submodule D c p L l) (powers D c p L l).arrows (fun _ _ _ => rfl)

theorem model_of (x : G c L p) (n : ℕ) :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p L
    let _ := scalarTower D c p L
    (model D c p L l (AdicCompletion.of (ideal l) (G c L p) x)).val n =
      Submodule.Quotient.mk x :=
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p L
  let _ := scalarTower D c p L
  Tower.identified_of (generated l) (fun n => multiples D c p L (mixed l n))
    (power_submodule D c p L l) (powers D c p L l).arrows (fun _ _ _ => rfl) x n

end Oka.Grauert.Adic
