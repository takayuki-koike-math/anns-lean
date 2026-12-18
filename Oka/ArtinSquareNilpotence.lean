module

public import Oka.ArtinSquareTest
public import Mathlib.RingTheory.Artinian.Ring

/-! A local homomorphism to an Artin local ring factors through a finite order neighbourhood. -/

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

variable [IsLocalRing C] [IsArtinianRing C]

theorem power_zero (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] :
    ∃ n : ℕ, maximalIdeal C ^ n = ⊥ := by
  rw [← jacobson_eq_maximalIdeal (⊥ : Ideal C) bot_ne_top, Ideal.jacobson_bot]
  exact IsArtinianRing.isNilpotent_jacobson C

theorem kills_power [IsLocalRing S] (j : S →+* C) (l : IsLocalHom j) :
    ∃ n : ℕ, maximalIdeal S ^ n ≤ RingHom.ker j := by
  obtain ⟨n,hn⟩ := power_zero C
  have a : Ideal.map j (maximalIdeal S) ≤ maximalIdeal C :=
    ((local_hom_tfae j).out 1 3).mp l
  refine ⟨n,(Ideal.map_eq_bot_iff_le_ker j).mp ?_⟩
  rw [Ideal.map_pow]
  exact eq_bot_iff.mpr ((Ideal.pow_right_mono a n).trans hn.le)
end Oka.Grauert.ArtinSquare
