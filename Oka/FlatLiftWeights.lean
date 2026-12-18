module

public import Oka.FlatLiftLocal
public import Oka.BaseTensorReduce

/-! Coordinate representatives from a finite factorization decompose simple tensors modulo the target ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open FibreTensor
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
variable {F Q : Type} [AddCommGroup F] [AddCommGroup Q] [Module R F] [Module R Q]
variable (φ : R →+* S) (I : Ideal R) (J L : Ideal S)
open scoped TensorProduct

variable {φ I J L} (b : Factorization φ I J L)

def Factorization.weight (i : Fin b.rank) (s : S) : R := rep I (b.coord i (Ideal.Quotient.mk L s))

theorem Factorization.decompose (s : S) :
    project φ J s = ∑ i, b.weight i s • project φ J (b.coeff i) := by
  have h := (Ideal.Quotient.eq.mpr (b.congruent s)).symm
  rw [map_sum] at h
  exact h

theorem Factorization.tmul (s : S) (x : F) :
    project φ J s ⊗ₜ[R] x =
      ∑ i, project φ J (b.coeff i) ⊗ₜ[R] (b.weight i s • x) := by
  rw [b.decompose s,TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl (fun _ _ => TensorProduct.smul_tmul _ _ _)

variable (φ I J) in
theorem tensor_vanish (h : ∀ x ∈ I, φ x ∈ J) (y : BaseTensor.res φ (S ⧸ J))
    {x : F} (hx : x ∈ I • (⊤ : Submodule R F)) : y ⊗ₜ[R] x = 0 := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr z _
    rw [← TensorProduct.smul_tmul,kills φ I J h r hr,TensorProduct.zero_tmul]
  · intro a b ha hb
    rw [TensorProduct.tmul_add,ha,hb,zero_add]
end Oka.Grauert.FlatLift
