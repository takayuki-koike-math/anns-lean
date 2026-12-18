module

public import Oka.FlatLiftFinite
public import Oka.BaseTensorLength
public import Oka.ArtinSquareQuotient

/-! Continuous factorizations over Noetherian local targets with unchanged residue field. -/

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

open IsLocalRing
variable (K) [Algebra K R] [IsNoetherianRing S] [IsLocalRing R] [IsLocalRing S]

theorem adic_factors
    (h : ∀ x ∈ maximalIdeal R, φ x ∈ maximalIdeal S)
    (s : ∀ y : S, ∃ x : R, y - φ x ∈ maximalIdeal S)
    (e : ∀ n : ℕ, Module.Finite K (R ⧸ maximalIdeal R ^ n))
    (w : Module.Flat R (BaseTensor.res φ S)) :
    Factors φ (maximalIdeal R) (maximalIdeal S) := by
  refine factors K φ _ _ h e ?_ w
  intro n
  have l := BaseTensor.finite φ h s
    (Flatness.quotient_length (maximalIdeal S ^ n) (n := n) le_rfl)
  let _ := (isFiniteLength_iff_isNoetherian_isArtinian.mp l).1
  infer_instance
end Oka.Grauert.FlatLift
