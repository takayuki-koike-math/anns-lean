module

public import Oka.FlatLiftOnto

/-! Additive finite-stage inputs for the passage to an isomorphism of germ modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open FibreTensor
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable {φ : R →+* S} {I : Ideal R} {J L : Ideal S}
variable {P Q W : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup W]
variable (v : M →ₛₗ[φ] N) (b : Factorization φ I J L)
open scoped TensorProduct

/-- Additive coefficients at finite order, with their maps from the germ module. -/
structure Levels (M : Type) [AddCommGroup M] where
  group : ℕ → AddCommGrpCat.{0}
  send : ∀ n, M →+ group n
  down : ∀ {n a}, n ≤ a → group a →+ group n

variable (F : Levels M) (G : Levels N)

/-- The two estimates in the theorem on formal functions. -/
def Estimates (I : Ideal R) : Prop :=
  ∀ n : ℕ, ∃ a : ℕ, ∃ h : n ≤ a,
    (∀ x, F.send a x = 0 → x ∈ I ^ n • (⊤ : Submodule R M)) ∧
    ∀ x, ∃ y, F.send n y = F.down h x

/-- Evaluation on lifted coordinates commutes with the old and new specializations.
The last condition is a sum identity at finite order. -/
def Transports (I : Ideal R) (J : Ideal S) : Prop :=
  ∀ {n a m : ℕ} (h : n ≤ a), n ≤ m →
    ∀ c : Factorization φ (I ^ a) (J ^ n) (J ^ m),
    ∃ (r : Fin c.rank → N →+ F.group a) (s : Fin c.rank → F.group n →+ G.group n),
      (∀ i y x, r i (y • v x) = F.send a (c.weight i y • x)) ∧
      (∀ i x, s i (F.send n x) = G.send n (c.coeff i • v x)) ∧
      ∀ z, ∑ i, s i (F.down h (r i z)) = G.send n z
end Oka.Grauert.FlatLift
