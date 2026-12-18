module

public import Oka.ArtinSquareExtension
public import Oka.ArtinSquareNilpotence
public import Oka.ArtinSquareRigidity

/-! A converse to the local Artin lifting test. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ArtinSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S A B E C : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [CommRing E] [CommRing C]
open scoped TensorProduct
variable [Algebra R A] [Algebra S B] [Algebra S E]
variable {φ : R →+* S} (ψ : A →+* B)
variable (w : A →ₛₗ[φ] B) (e : ∀ a, w a = ψ a)

include e in
theorem lifts_of_jets [IsLocalRing S]
    (f : ∀ n : ℕ, Function.Bijective (BaseTensor.compare w (S ⧸ maximalIdeal S ^ n))) :
    Lifts φ ψ := by
  intro C _ _ _ i j _ hj t
  obtain ⟨n,hn⟩ := kills_power j hj
  let q := Ideal.Quotient.lift (maximalIdeal S ^ n) j hn
  exact extension ψ w e (f n) i q t
end Oka.Grauert.ArtinSquare
