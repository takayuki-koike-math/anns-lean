module

public import Oka.FlatLiftExpand

/-! Surjectivity from a finite-stage decomposition with liftable old components and a sufficiently small target kernel. -/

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

variable (q : M →+ P) (down : Q →+ P) (new : N →+ W)
variable (a : Fin b.rank → N →+ Q) (s : Fin b.rank → P →+ W)
variable (liftable : ∀ x, ∃ y, q y = down x)
variable (forward : ∀ i x, s i (q x) = new (b.coeff i • v x))
variable (total : ∀ z, ∑ i, s i (down (a i z)) = new z)

include liftable forward total in
theorem approximate :
    let _ := φ.toAlgebra
    ∀ z, ∃ x : S ⊗[R] M, new (ChangeScalars.extend v x) = new z := by
  let _ := φ.toAlgebra
  intro _ z
  choose y hy using fun i => liftable (a i z)
  refine ⟨∑ i, b.coeff i ⊗ₜ[R] y i,?_⟩
  rw [map_sum,map_sum,← total z]
  exact Finset.sum_congr rfl (fun i _ => by rw [ChangeScalars.on_tmul,← forward,hy])

include liftable forward total in
theorem onto [Module.Finite S N] (U : Ideal S) (h : U ≤ Ring.jacobson S)
    (k : ∀ z, new z = 0 → z ∈ U • (⊤ : Submodule S N)) :
    Function.Surjective (ChangeScalars.extend v) := by
  let _ := φ.toAlgebra
  apply LinearMap.range_eq_top.mp
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top h
  intro z _
  obtain ⟨x,hx⟩ := approximate v b q down new a s liftable forward total z
  have c := k (z - ChangeScalars.extend v x) (by rw [map_sub,hx,sub_self])
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,c,add_sub_cancel _ _⟩
end Oka.Grauert.FlatLift
