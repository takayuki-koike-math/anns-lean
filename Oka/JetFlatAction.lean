module

public import Oka.FlatnessResidue

/-! The map from a tensor product with an ideal loses exactly one order on its image when the coefficient module is flat. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetFlat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct IsLocalRing
open scoped TensorProduct
variable {R : Type} [CommRing R] {F M N : Type}
variable [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable (I : Ideal R) (f : F →ₗ[R] M)

variable (M) in
def action : (M ⊗[R] I) →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap.comp (I.subtype.lTensor M)

theorem action_tmul (m : M) (r : I) : action M I (m ⊗ₜ[R] r) = (r : R) • m := rfl

theorem natural (x : F ⊗[R] I) : action M I (f.rTensor I x) = f (action F I x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m r => rw [LinearMap.rTensor_tmul,action_tmul,action_tmul,map_smul]
  | add x y l r => rw [map_add,map_add,map_add,map_add,l,r]

theorem covers (M : Type) [AddCommGroup M] [Module R M] :
    I • (⊤ : Submodule R M) ≤ LinearMap.range (action M I) := by
  rw [Submodule.smul_le]
  exact fun r hr m _ => ⟨m ⊗ₜ[R] (⟨r,hr⟩ : I),action_tmul I m _⟩

theorem order [Module.Flat R F] (x : F ⊗[R] I) (n : ℕ)
    (h : action F I x ∈ I ^ (n+1) • (⊤ : Submodule R F)) :
    x ∈ I ^ n • (⊤ : Submodule R (F ⊗[R] I)) := by
  have t : I ^ (n+1) • (⊤ : Submodule R F) ≤
      (I ^ n • (⊤ : Submodule R (F ⊗[R] I))).map (action F I) := by
    rw [pow_succ,Submodule.mul_smul,Submodule.map_smul'',Submodule.map_top]
    exact smul_mono_right _ (covers I F)
  obtain ⟨z,hz,e⟩ := t h
  have inj : Function.Injective (action F I) := (TensorProduct.rid R F).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ I.subtype_injective)
  exact inj e ▸ hz
end Oka.Grauert.JetFlat
