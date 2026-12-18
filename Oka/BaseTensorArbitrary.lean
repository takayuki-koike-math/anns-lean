module

public import Oka.BaseTensorCompare
public import Oka.FlatnessSeparation

/-! An actual extension of scalars gives an isomorphism after tensor by any module over the new ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable {E E' M N : Type}
variable [AddCommGroup E] [Module S E] [AddCommGroup E'] [Module S E']
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
open scoped TensorProduct
variable {φ} (v : M →ₛₗ[φ] N)

theorem of_extension (h : Function.Bijective (ChangeScalars.extend v))
    (E : Type) [AddCommGroup E] [Module S E] :
    Function.Bijective (compare v E) := by
  let _ := φ.toAlgebra
  let _ := Module.compHom E φ
  let _ : IsScalarTower R S E := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let j := LinearEquiv.ofBijective _ h
  let e := (AlgebraTensorModule.cancelBaseChange R S S E M).symm.trans (j.lTensor E)
  have eq : ∀ z : res φ E ⊗[R] M, compare v E z = e z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul y x =>
      let t : E := y
      change t ⊗ₜ[S] v x = e (t ⊗ₜ[R] x)
      unfold e
      rw [LinearEquiv.trans_apply,AlgebraTensorModule.cancelBaseChange_symm_tmul,
        LinearEquiv.lTensor_tmul]
      exact congrArg (fun w : N => t ⊗ₜ[S] w) (ChangeScalars.on_unit v x).symm
  rw [show ⇑(compare v E) = ⇑e from funext eq]
  exact e.bijective
end Oka.Grauert.BaseTensor
