module

public import Oka.ChangeScalarsExtension

/-! Reduction of tensors and maps modulo matching ideals, without flatness. -/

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

variable (I : Ideal R) (J : Ideal S)

theorem smul_map (x : M) (h : x ∈ I • (⊤ : Submodule R M)) (l : ∀ r ∈ I, φ r ∈ J) :
    v x ∈ J • (⊤ : Submodule S N) := by
  refine Submodule.smul_induction_on h ?_ ?_
  · intro r hr y _
    rw [v.map_smulₛₗ]
    exact Submodule.smul_mem_smul (l r hr) Submodule.mem_top
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

theorem one_smul_mem (x : M) (h : x ∈ I • (⊤ : Submodule R M)) (l : ∀ r ∈ I, φ r ∈ J) :
    let _ := φ.toAlgebra
    (1 : S) ⊗ₜ[R] x ∈ J • (⊤ : Submodule S (S ⊗[R] M)) := by
  let _ := φ.toAlgebra
  refine Submodule.smul_induction_on (p := fun y =>
    (1 : S) ⊗ₜ[R] y ∈ J • (⊤ : Submodule S (S ⊗[R] M))) h ?_ ?_
  · intro r hr y _
    have e : (r • (1 : S)) = φ r := (Algebra.smul_def _ _).trans (mul_one _)
    rw [← TensorProduct.smul_tmul,e]
    have a := Submodule.smul_mem_smul (l r hr)
      (Submodule.mem_top (x := (1 : S) ⊗ₜ[R] y) (R := S))
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at a
    exact a
  · intro y z hy hz
    rw [TensorProduct.tmul_add]
    exact Submodule.add_mem _ hy hz

theorem residue (l : ∀ s : S, ∃ r : R, s - φ r ∈ J) :
    let _ := φ.toAlgebra
    ∀ z : S ⊗[R] M, ∃ x : M, z - (1 : S) ⊗ₜ[R] x ∈ J • (⊤ : Submodule S (S ⊗[R] M)) := by
  let _ := φ.toAlgebra
  intro _ z
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
    obtain ⟨r,hr⟩ := l s
    refine ⟨r • x,?_⟩
    have e : (r • (1 : S)) = φ r := (Algebra.smul_def _ _).trans (mul_one _)
    rw [← TensorProduct.smul_tmul,e,← TensorProduct.sub_tmul]
    have a := Submodule.smul_mem_smul hr
      (Submodule.mem_top (x := (1 : S) ⊗ₜ[R] x) (R := S))
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at a
    exact a
  | add u w hu hw =>
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,hy⟩ := hw
    refine ⟨x+y,?_⟩
    rw [TensorProduct.tmul_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
end Oka.Grauert.ChangeScalars
