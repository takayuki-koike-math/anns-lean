module

public import Oka.ArtinSquareQuotient
public import Oka.BaseTensorOnto

/-! The two tests use different information. Closed-fibre surjectivity and Artin lifting suffice for an isomorphism at every infinitesimal level. -/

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

variable [IsLocalRing R] [IsLocalRing A] [IsLocalRing S]
variable [IsNoetherianRing A] [IsNoetherianRing S]
variable (l : ∀ r ∈ maximalIdeal R, φ r ∈ maximalIdeal S)
variable (s : ∀ y : S, ∃ r, y - φ r ∈ maximalIdeal S)
variable (L : Lifts φ ψ)


include L e l s in
theorem jet_iso
    (a : ∀ y : B, ∃ x : A, ψ x - y ∈ maximalIdeal S • (⊤ : Submodule S B)) (n : ℕ) :
    Function.Bijective (BaseTensor.compare w (S ⧸ maximalIdeal S ^ n)) := by
  refine ⟨injective_jet ψ w e l s L n,
    BaseTensor.onto_length w (BaseTensor.onto_residue w (maximalIdeal S) ?_)
      (Flatness.quotient_length _ (n := n) le_rfl)⟩
  intro y
  obtain ⟨x,hx⟩ := a y
  exact ⟨x,by rw [e]; exact hx⟩
end Oka.Grauert.ArtinSquare
