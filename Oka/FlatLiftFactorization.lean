module

public import Oka.FlatLiftTheorem
public import Oka.FibreTensorGenerators
public import Oka.BaseTensorRestrict

/-! A factorization between two finite orders with explicit coordinates on the old base. -/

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

/-- A lowering of order on the new base factors through a finite free
module over an old base quotient. -/
structure Factorization where
  rank : ℕ
  coeff : Fin rank → S
  coord : Fin rank → (BaseTensor.res φ (S ⧸ L) →ₗ[R] R ⧸ I)
  congruent : ∀ s : S,
    (∑ i, φ (rep I (coord i (Ideal.Quotient.mk L s))) * coeff i) - s ∈ J

/-- The intermediate order on the old base may be chosen arbitrarily deep. -/
def Factors : Prop :=
  ∀ n a : ℕ, n ≤ a → ∃ m ≥ n, Nonempty (Factorization φ (I ^ a) (J ^ n) (J ^ m))

def project : BaseTensor.res φ S →ₗ[R] BaseTensor.res φ (S ⧸ J) :=
  BaseTensor.map φ J.mkQ

theorem project_apply (s : S) :
    project φ J s = (show BaseTensor.res φ (S ⧸ J) from Ideal.Quotient.mk J s) := rfl

theorem project_onto : Function.Surjective (project φ J) :=
  (show Function.Surjective (Ideal.Quotient.mk J) from Ideal.Quotient.mk_surjective)

theorem descend (a : BaseTensor.res φ S →ₗ[R] F) (h : ∀ s ∈ L, a s = 0) :
    ∃ b : BaseTensor.res φ (S ⧸ L) →ₗ[R] F, ∀ s : S, b (Ideal.Quotient.mk L s) = a s := by
  have sub : (project φ L).ker ≤ a.ker := by
    intro x hx
    exact h x (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  let b := ((project φ L).ker.liftQ a sub).comp
    (LinearMap.quotKerEquivOfSurjective (project φ L) (project_onto φ L)).symm.toLinearMap
  refine ⟨b,fun s => ?_⟩
  let e := LinearMap.quotKerEquivOfSurjective (project φ L) (project_onto φ L)
  change (project φ L).ker.liftQ a sub (e.symm (e ((project φ L).ker.mkQ s))) = a s
  rw [LinearEquiv.symm_apply_apply]
  rfl
end Oka.Grauert.FlatLift
