module

public import Oka.ArtinSquareInjective

/-! Local Artin lifts imply injectivity of the comparison for every jet of the new base. -/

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

omit [IsLocalRing R] [IsNoetherianRing S] in
include s in
theorem nil_quotient (n : ℕ) (y : S ⧸ maximalIdeal S ^ n) :
    ∃ r, IsNilpotent (y - algebraMap S (S ⧸ maximalIdeal S ^ n) (φ r)) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r,hr⟩ := s x
  refine ⟨r,n,?_⟩
  rw [Ideal.Quotient.algebraMap_eq,← map_sub,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow hr n

include L e l s in
theorem injective_jet (n : ℕ) :
    Function.Injective (BaseTensor.compare w (S ⧸ maximalIdeal S ^ n)) := by
  let J := maximalIdeal S ^ n
  have len := BaseTensor.finite φ l s (Flatness.quotient_length J (n := n) le_rfl)
  let _ := (isFiniteLength_iff_isNoetherian_isArtinian.mp len).1
  exact injective ψ w e L inferInstance (nil_quotient s n) n (fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr hx)
end Oka.Grauert.ArtinSquare
