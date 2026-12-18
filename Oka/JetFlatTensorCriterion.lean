module

public import Oka.JetFlatReflection

/-! Flatness of a local algebra from finite relations and approximation of its closed fibre by a second algebra over a field. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetFlat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct IsLocalRing
open scoped TensorProduct
variable (K : Type) [Field K]
variable {R S P : Type} [CommRing R] [CommRing S] [CommRing P]
variable [Algebra K R] [Algebra K S] [Algebra S P]
variable (i : R →+* P)
variable (e : ∀ z : K, i (algebraMap K R z) = algebraMap S P (algebraMap K S z))

variable [IsLocalRing S] [IsLocalRing P] [IsNoetherianRing S] [IsNoetherianRing P]
variable [IsLocalHom (algebraMap S P)]
include K e

theorem of_tensor (h : JetTensor.DenseFibre i (algebraMap S P) (maximalIdeal S))
    (q : ∀ n : ℕ, Test K i (maximalIdeal S ^ n)) : Module.Flat S P := by
  have := Module.Flat.baseChange K S R
  exact flat_algebra P (linear K i e) (approx K i e _ h) (fun n => reflect K i e _ (q n))
end Oka.Grauert.JetFlat
