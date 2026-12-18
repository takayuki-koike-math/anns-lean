module

public import Oka.FlatnessSeparation
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.TensorProduct.Basic

/-! Linear extension of a semilinear arrow, using precisely the given scalar homomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ChangeScalars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N P Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
variable [Module R M] [Module S N] [Module R P] [Module S Q]
variable {φ : R →+* S} (v : M →ₛₗ[φ] N)
open scoped TensorProduct

def extend :
    let _ := φ.toAlgebra
    S ⊗[R] M →ₗ[S] N := by
  let _ := φ.toAlgebra
  let _ := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let u : M →ₗ[R] N := {
    toFun := v
    map_add' := map_add v
    map_smul' := fun r m => v.map_smulₛₗ r m }
  exact u.liftBaseChange S

theorem on_tmul (s : S) (x : M) :
    let _ := φ.toAlgebra
    extend v (s ⊗ₜ[R] x) = s • v x := by
  let _ := φ.toAlgebra
  let _ := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  unfold extend
  exact LinearMap.liftBaseChange_tmul _ _ _ _

theorem on_unit (x : M) :
    let _ := φ.toAlgebra
    extend v (1 ⊗ₜ[R] x) = v x :=
  (on_tmul v 1 x).trans (one_smul S _)

theorem range :
    let _ := φ.toAlgebra
    (extend v).range = Submodule.span S (Set.range v) := by
  let _ := φ.toAlgebra
  let _ := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  unfold extend
  exact LinearMap.range_liftBaseChange _ _
end Oka.Grauert.ChangeScalars
