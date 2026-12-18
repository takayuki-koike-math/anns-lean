module

public import Oka.BaseTensorLength

/-! Tensor a semilinear arrow with any module over the new ring. -/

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

def pairing (E : Type) [AddCommGroup E] [Module S E] :
    res φ E →ₗ[R] M →ₗ[R] res φ (E ⊗[S] N) where
  toFun y := {
    toFun z := (show E from y) ⊗ₜ[S] v z
    map_add' := by
      intro x z
      change (show E from y) ⊗ₜ[S] v (x+z) = _ + _
      rw [map_add,TensorProduct.tmul_add]
    map_smul' := by
      intro r z
      change (show E from y) ⊗ₜ[S] v (r • z) = φ r • ((show E from y) ⊗ₜ[S] v z)
      rw [v.map_smulₛₗ,TensorProduct.tmul_smul] }
  map_add' := by
    intro y z
    ext x
    exact TensorProduct.add_tmul (show E from y) z (v x)
  map_smul' := by
    intro r y
    ext x
    exact TensorProduct.smul_tmul' (φ r) (show E from y) (v x)

def compare (E : Type) [AddCommGroup E] [Module S E] :
    res φ E ⊗[R] M →+ E ⊗[S] N :=
  (TensorProduct.lift (pairing v E)).toAddMonoidHom

theorem compare_tmul (y : E) (z : M) :
    compare v E ((show res φ E from y) ⊗ₜ[R] z) = y ⊗ₜ[S] v z := rfl

theorem natural (l : E →ₗ[S] E') (z : res φ E ⊗[R] M) :
    compare v E' ((map φ l).rTensor M z) = l.rTensor N (compare v E z) := by
  induction z using TensorProduct.inductionOn with
  | tmul y x => rfl
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
end Oka.Grauert.BaseTensor
