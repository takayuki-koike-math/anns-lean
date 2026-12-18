module

public import Oka.RingedBackEquiv
public import Oka.ClosedChangeStalk

/-! The sheaf adjoint on stalks is extension of scalars of the direct-image map. -/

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

theorem adjoint_stalk :
    let _ := ring D (f x)
    let _ := ring T x
    let _ := (scalar σ x).toAlgebra
    let _ := structureAt c M (f x)
    let _ := structureAt d ((back σ).obj M) x
    ∀ z : stalk R x ⊗[stalk S (f x)] G c M (f x),
      morph d x (adjoint σ v) (stalkEquiv σ c d x M T D z) =
        IdealOver.tensor σ c d x v T D z := by
  let _ := ring D (f x)
  let _ := ring T x
  let _ := (scalar σ x).toAlgebra
  let _ := structureAt c M (f x)
  let _ := structureAt d ((back σ).obj M) x
  dsimp only
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w h k => rw [map_add,map_add,h,k,map_add]
  | tmul a t =>
    rw [stalkEquiv_tmul,IdealOver.tensor_tmul]
    change morph d x (adjoint σ v) (act a _) = act a _
    rw [act_natural,adjoint_apply]

theorem adjoint_bijective :
    Function.Bijective (morph d x (adjoint σ v)) ↔
      Function.Bijective (IdealOver.tensor σ c d x v T D) := by
  let _ := ring D (f x)
  let _ := ring T x
  let _ := (scalar σ x).toAlgebra
  let _ := structureAt c M (f x)
  let _ := structureAt d ((back σ).obj M) x
  rw [← Function.Bijective.of_comp_iff _ (stalkEquiv σ c d x M T D).bijective,
    show morph d x (adjoint σ v) ∘ stalkEquiv σ c d x M T D = IdealOver.tensor σ c d x v T D from
      funext (adjoint_stalk σ c d x v T D)]

theorem adjoint_iso :
    IsIso (adjoint σ v) ↔ ∀ x, Function.Bijective (IdealOver.tensor σ c d x v T D) := by
  rw [ClosedChange.iso_iff d]
  exact forall_congr' fun x => adjoint_bijective σ c d x v T D
end Oka.Grauert.Ringed
