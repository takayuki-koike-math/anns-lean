module

public import Oka.ArtinSquareUnique

/-! Exact characterization of the jet comparison. Existence already forces uniqueness when the closed fibre map is onto. -/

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

omit [IsLocalRing R] [IsLocalRing A] [IsNoetherianRing A] [IsNoetherianRing S] in
include s e in
theorem closed_of_jets
    (f : ∀ n : ℕ, Function.Bijective (BaseTensor.compare w (S ⧸ maximalIdeal S ^ n)))
    (y : B) : ∃ x : A, ψ x - y ∈ maximalIdeal S • (⊤ : Submodule S B) := by
  have g := f 1
  rw [pow_one] at g
  obtain ⟨z,hz⟩ := g.2 ((1 : S ⧸ maximalIdeal S) ⊗ₜ[S] y)
  obtain ⟨x,rfl⟩ := BaseTensor.generate φ (maximalIdeal S) s z
  refine ⟨x,(FiniteLayer.unit_ker (maximalIdeal S) _).mp ?_⟩
  rw [TensorProduct.tmul_sub,← e]
  exact sub_eq_zero.mpr hz

include e l s in
theorem jets_iff :
    (∀ n : ℕ, Function.Bijective (BaseTensor.compare w (S ⧸ maximalIdeal S ^ n))) ↔
      Lifts φ ψ ∧ ∀ y : B, ∃ x : A, ψ x - y ∈ maximalIdeal S • (⊤ : Submodule S B) :=
  ⟨fun f => ⟨lifts_of_jets ψ w e f,closed_of_jets ψ w e s f⟩,
    fun t => jet_iso ψ w e l s t.1 t.2⟩

include e l s in
theorem unique_iff
    (a : ∀ y : B, ∃ x : A, ψ x - y ∈ maximalIdeal S • (⊤ : Submodule S B)) :
    UniqueLifts φ ψ ↔ Lifts φ ψ :=
  ⟨fun t => t.lifts ψ,fun t => unique_of_jets ψ w e (jet_iso ψ w e l s t a)⟩
end Oka.Grauert.ArtinSquare
