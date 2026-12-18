module

public import Oka.ArtinSquareConverse

/-! Infinitesimal comparisons imply unique lifts even for arbitrary maps from the old total ring. -/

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

/-- Only the new base test map needs to be local. -/
def UniqueLifts (φ : R →+* S) (ψ : A →+* B) :=
  ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C]
    (i : A →+* C) (j : S →+* C), IsLocalHom j →
    (∀ r, i (algebraMap R A r) = j (φ r)) →
      ∃! k : B →+* C, (∀ a, k (ψ a) = i a) ∧ ∀ s, k (algebraMap S B s) = j s

theorem UniqueLifts.lifts (t : UniqueLifts φ ψ) : Lifts φ ψ := by
  intro C _ _ _ i j _ hj e
  exact (t C i j hj e).exists

include e in
theorem unique_of_jets [IsLocalRing S]
    (f : ∀ n : ℕ, Function.Bijective (BaseTensor.compare w (S ⧸ maximalIdeal S ^ n))) :
    UniqueLifts φ ψ := by
  intro C _ _ _ i j hj t
  obtain ⟨n,hn⟩ := kills_power j hj
  let q := Ideal.Quotient.lift (maximalIdeal S ^ n) j hn
  obtain ⟨k,hk,hj⟩ := extension ψ w e (f n) i q t
  refine ⟨k,⟨hk,hj⟩,?_⟩
  rintro u ⟨a,b⟩
  exact rigidity ψ w e (f n).2 u k q (fun x => (a x).trans (hk x).symm) b hj
end Oka.Grauert.ArtinSquare
