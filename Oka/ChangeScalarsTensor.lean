module

public import Oka.ChangeScalarsRead

/-! Congruences for modules obtained by actual extension of scalars. -/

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

variable {I : Ideal R} {J : Ideal S} (h : QuotientTest φ I J)

include h in
theorem tensor_lift (a : let _ := φ.toAlgebra; Function.Surjective (extend v)) (y : N) :
    ∃ x : M, v x - y ∈ J • (⊤ : Submodule S N) := by
  let _ := φ.toAlgebra
  obtain ⟨z,rfl⟩ := a y
  obtain ⟨x,hx⟩ := residue (M := M) J h.onto z
  have m := Submodule.mem_map_of_mem (f := extend v) hx
  rw [Submodule.map_smul'',map_sub,on_unit] at m
  refine ⟨x,?_⟩
  rw [← neg_sub]
  exact Submodule.neg_mem _ (Submodule.smul_mono le_rfl le_top m)

include h in
theorem tensor_reflect (a : let _ := φ.toAlgebra; Function.Bijective (extend v))
    (x : M) (e : v x ∈ J • (⊤ : Submodule S N)) :
    x ∈ I • (⊤ : Submodule R M) := by
  let _ := φ.toAlgebra
  let t := LinearEquiv.ofBijective (extend v) a
  have m := Submodule.mem_map_of_mem (f := t.symm.toLinearMap) e
  rw [Submodule.map_smul''] at m
  have b : t ((1 : S) ⊗ₜ[R] x) = v x := on_unit v x
  rw [← b,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at m
  exact unit_reflect h x (Submodule.smul_mono le_rfl le_top m)
end Oka.Grauert.ChangeScalars
