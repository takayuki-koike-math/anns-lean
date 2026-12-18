module

public import Oka.FlatLiftFactorization

/-! Coordinate form of a continuous lift through a finite presentation. -/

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

variable (t : ∀ r ∈ I, ∀ y : BaseTensor.res φ (S ⧸ J), r • y = 0)

theorem factor_of_lift {k : ℕ} (v : Fin k → BaseTensor.res φ (S ⧸ J))
    (a : BaseTensor.res φ S →ₗ[R] (Fin k → R ⧸ I))
    (e : ∀ s, combine I t v (a s) = project φ J s)
    (h : ∀ s ∈ L, a s = 0) : Nonempty (Factorization φ I J L) := by
  choose c hc using fun i => project_onto φ J (v i)
  obtain ⟨b,hb⟩ := descend φ L a h
  refine ⟨⟨k,c,fun i => (LinearMap.proj i).comp b,fun s => ?_⟩⟩
  apply Ideal.Quotient.eq.mp
  rw [map_sum]
  refine Eq.trans ?_ (e s)
  change (∑ i, Ideal.Quotient.mk J
      (φ (rep I (b (Ideal.Quotient.mk L s) i)) * (show S from c i))) =
    ∑ i, rep I (a s i) • v i
  rw [hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hc i,← map_smul (project φ J)]
  rfl

theorem kills (h : ∀ x ∈ I, φ x ∈ J) :
    ∀ r ∈ I, ∀ y : BaseTensor.res φ (S ⧸ J), r • y = 0 := by
  intro r hr y
  obtain ⟨s,rfl⟩ := project_onto φ J y
  rw [← map_smul]
  exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr
    (J.mul_mem_right (show S from s) (h r hr))
end Oka.Grauert.FlatLift
