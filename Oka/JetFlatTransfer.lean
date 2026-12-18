module

public import Oka.JetFlatAction

/-! Descent of injectivity modulo all powers of an ideal along a linear map inducing isomorphisms on the quotients. -/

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

def Dense : Prop :=
  ∀ n : ℕ, ∀ y : M, ∃ x : F, y - f x ∈ I ^ n • (⊤ : Submodule R M)

def Reflects : Prop :=
  ∀ n : ℕ, ∀ x : F, f x ∈ I ^ n • (⊤ : Submodule R M) →
    x ∈ I ^ n • (⊤ : Submodule R F)

theorem tensor_dense (d : Dense I f) (n : ℕ) (x : M ⊗[R] N) :
    ∃ t : F ⊗[R] N, x - f.rTensor N t ∈ I ^ n • (⊤ : Submodule R (M ⊗[R] N)) := by
  induction x using TensorProduct.inductionOn with
  | tmul m z =>
    obtain ⟨s,hs⟩ := d n m
    let l := (TensorProduct.mk R M N).flip z
    have h : (I ^ n • (⊤ : Submodule R M)).map l ≤
        I ^ n • (⊤ : Submodule R (M ⊗[R] N)) := by
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top
    refine ⟨s ⊗ₜ[R] z,?_⟩
    rw [LinearMap.rTensor_tmul,← TensorProduct.sub_tmul]
    exact h ⟨_,hs,rfl⟩
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s + t,?_⟩
    rw [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hs ht

theorem kernel_order [Module.Flat R F] (d : Dense I f) (q : Reflects I f)
    {x : M ⊗[R] I} (hx : I.subtype.lTensor M x = 0) (n : ℕ) :
    x ∈ I ^ n • (⊤ : Submodule R (M ⊗[R] I)) := by
  have z : action M I x = 0 := by rw [action,LinearMap.comp_apply,hx,map_zero]
  obtain ⟨t,ht⟩ := tensor_dense I f d (n+1) x
  have m : action M I (x - f.rTensor I t) ∈ I ^ (n+1) • (⊤ : Submodule R M) := by
    have l : (I ^ (n+1) • (⊤ : Submodule R (M ⊗[R] I))).map (action M I) ≤
        I ^ (n+1) • (⊤ : Submodule R M) := by
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top
    exact l ⟨_,ht,rfl⟩
  rw [map_sub,z,zero_sub,natural,Submodule.neg_mem_iff] at m
  have s := order I t n (q _ _ m)
  have l : (I ^ n • (⊤ : Submodule R (F ⊗[R] I))).map (f.rTensor I) ≤
      I ^ n • (⊤ : Submodule R (M ⊗[R] I)) := by
    rw [Submodule.map_smul'']
    exact smul_mono_right _ le_top
  have w := l (Submodule.mem_map_of_mem s)
  have h : x - f.rTensor I t ∈ I ^ n • (⊤ : Submodule R (M ⊗[R] I)) :=
    Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ n)) le_rfl ht
  exact (Submodule.sub_mem_iff_left _ w).mp h
end Oka.Grauert.JetFlat
