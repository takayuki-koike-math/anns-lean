module

public import Oka.RingedArrowQuotient

/-! Linear form of the arrow on stalks, with the analytic pullback on local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)

theorem pull_eq {A : Functions X} {B : Functions Y}
    {T : Thickening R A} {D : Thickening S B} {g : Map A B f} (u : Layers.Lift T D g) :
    scalar u.σ x = RegularSequence.pullAt u x := rfl

def linear :
    let _ := structureAt c M (f x)
    let _ := structureAt d N x
    let _ := Module.compHom (G d N x) (scalar σ x)
    G c M (f x) →ₗ[StalkRing.stalk S (f x)] G d N x :=
  let _ := structureAt c M (f x)
  let _ := structureAt d N x
  let _ := Module.compHom (G d N x) (scalar σ x)
  { toFun := stalkMap σ c d x v
    map_add' := (stalkMap σ c d x v).map_add
    map_smul' := on_act σ c d x v }

theorem linear_apply (z : G c M (f x)) :
    linear σ c d x v z = stalkMap σ c d x v z := rfl

theorem ideal_smul {J : Ideal (StalkRing.stalk S (f x))} (z : G c M (f x)) :
    let _ := structureAt c M (f x)
    let _ := structureAt d N x
    let _ := Module.compHom (G d N x) (scalar σ x)
    z ∈ J • (⊤ : Submodule (StalkRing.stalk S (f x)) (G c M (f x))) →
    stalkMap σ c d x v z ∈ J • (⊤ : Submodule (StalkRing.stalk S (f x)) (G d N x)) := by
  let _ := structureAt c M (f x)
  let _ := structureAt d N x
  let _ := Module.compHom (G d N x) (scalar σ x)
  dsimp only
  intro h
  have hz : linear σ c d x v z ∈ Submodule.map (linear σ c d x v)
      (J • (⊤ : Submodule (StalkRing.stalk S (f x)) (G c M (f x)))) := ⟨z,h,rfl⟩
  rw [Submodule.map_smul''] at hz
  exact Submodule.smul_mono le_rfl le_top hz
end Oka.Grauert.Ringed
