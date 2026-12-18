module

public import Oka.FlatLiftWeights

/-! A coefficient factorization controls the kernel of the linearized comparison by testing finitely many old quotient classes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open FibreTensor
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable {φ : R →+* S} {I : Ideal R} {J L : Ideal S}
variable {P Q W : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup W]
variable (v : M →ₛₗ[φ] N) (b : Factorization φ I J L)
open scoped TensorProduct

variable (q : M →+ P) (a : Fin b.rank → N →+ P)
variable (e : ∀ i s x, a i (s • v x) = q (b.weight i s • x))

include e in
theorem expand :
    let _ := φ.toAlgebra
    ∀ z : S ⊗[R] M, ∃ x : Fin b.rank → M,
      (∀ i, q (x i) = a i (ChangeScalars.extend v z)) ∧
      BaseTensor.reduce φ J M z = ∑ i, project φ J (b.coeff i) ⊗ₜ[R] x i := by
  let _ := φ.toAlgebra
  intro _ z
  induction z using TensorProduct.inductionOn with
  | tmul s y =>
    refine ⟨fun i => b.weight i s • y,fun i => ?_,b.tmul s y⟩
    rw [ChangeScalars.on_tmul,e]
  | add z w hz hw =>
    obtain ⟨x,hx,ex⟩ := hz
    obtain ⟨y,hy,ey⟩ := hw
    refine ⟨fun i => x i + y i,fun i => ?_,?_⟩
    · rw [map_add,hx,hy,map_add,map_add]
    · rw [map_add,ex,ey,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => (TensorProduct.tmul_add _ _ _).symm)

include e in
theorem kernel (K : Ideal R) (h : ∀ r ∈ K, φ r ∈ J)
    (k : ∀ x, q x = 0 → x ∈ K • (⊤ : Submodule R M)) :
    let _ := φ.toAlgebra
    LinearMap.ker (ChangeScalars.extend v) ≤ J • (⊤ : Submodule S (S ⊗[R] M)) := by
  let _ := φ.toAlgebra
  intro _ z hz
  obtain ⟨x,hx,eq⟩ := expand v b q a e z
  apply BaseTensor.mem_of_zero φ J
  rw [eq]
  refine Finset.sum_eq_zero fun i _ => tensor_vanish φ K J h _ (k _ ?_)
  rw [hx,LinearMap.mem_ker.mp hz,map_zero]
end Oka.Grauert.FlatLift
