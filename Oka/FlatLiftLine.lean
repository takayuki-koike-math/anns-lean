module

public import Oka.FlatLiftWeights

/-! The map out of a cyclic module determined by the image of its distinguished generator. -/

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

def line (h : ∀ x ∈ I, φ x ∈ J) (s : S) :
    (R ⧸ I) →ₗ[R] BaseTensor.res φ (S ⧸ J) :=
  I.liftQ ((LinearMap.id : R →ₗ[R] R).smulRight (project φ J s))
    (fun x hx => kills φ I J h x hx _)

theorem line_one (h : ∀ x ∈ I, φ x ∈ J) (s : S) :
    line φ I J h s 1 = project φ J s :=
  one_smul R (project φ J s)

theorem line_mk (h : ∀ x ∈ I, φ x ∈ J) (s : S) (x : R) :
    line φ I J h s (Ideal.Quotient.mk I x) = x • project φ J s := rfl
end Oka.Grauert.FlatLift
