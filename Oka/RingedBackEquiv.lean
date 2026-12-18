module

public import Oka.RingedBackInverses
public import Oka.IdealOverTensor

/-! The stalks of mathlib pullback are tensor products, including over nonreduced spaces. -/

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
variable {A : Functions X} {B : Functions Y}
variable (T : Thickening R A) (D : Thickening S B)
open StalkRing
open scoped TensorProduct

variable (M)

theorem unit_tensor :
    Function.Bijective (IdealOver.tensor σ c d x (unit σ M) T D) :=
  ⟨(backInv_left σ c d x M T D).injective,(backInv_right σ c d x M T D).surjective⟩

/-- Scalar extension of the stalk is the stalk of the mathlib pullback. -/
def stalkEquiv :
    let _ := ring D (f x)
    let _ := ring T x
    let _ := (scalar σ x).toAlgebra
    let _ := structureAt c M (f x)
    let _ := structureAt d ((back σ).obj M) x
    stalk R x ⊗[stalk S (f x)] G c M (f x) ≃ₗ[stalk R x] G d ((back σ).obj M) x := by
  let _ := ring D (f x)
  let _ := ring T x
  let _ := (scalar σ x).toAlgebra
  let _ := structureAt c M (f x)
  let _ := structureAt d ((back σ).obj M) x
  exact LinearEquiv.ofBijective _ (unit_tensor σ c d x M T D)

theorem stalkEquiv_tmul (a : stalk R x) (z : G c M (f x)) :
    let _ := ring D (f x)
    let _ := ring T x
    let _ := (scalar σ x).toAlgebra
    let _ := structureAt c M (f x)
    let _ := structureAt d ((back σ).obj M) x
    stalkEquiv σ c d x M T D (a ⊗ₜ[stalk S (f x)] z) =
      a • stalkMap σ c d x (unit σ M) z :=
  IdealOver.tensor_tmul σ c d x (unit σ M) T D a z
end Oka.Grauert.Ringed
