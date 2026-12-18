module

public import Oka.DepthLift

/-! Codimension of the nonprojectivity locus on a closed fibre, by one step of descent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup L] [Module R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}
variable {f : M →ₗ[R] N} {g : N →ₗ[R] L}
variable {B : Type} [CommRing B] [Algebra R B] {J : Ideal B}
open scoped TensorProduct
variable [Nontrivial R] [Module.Finite R M] [Module.Finite R N] [Module.Free R N]
variable [IsNoetherianRing B] [IsLocalRing B]

def obstruction (R B M : Type) [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup M] [Module R M] : WithBot ℕ∞ :=
  ringKrullDim (B ⧸ (projectiveIdeal R M).map (algebraMap R B))

omit [Module.Finite R N] [Module.Finite R M] [Nontrivial R] in
theorem obstruction_le (B : Type) [CommRing B] [Algebra R B]
    (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g) :
    ringKrullDim (B ⧸ splitIdeal (f.baseChange B)) ≤ obstruction R B L := by
  rw [obstruction,projective_eq u a v]
  exact quotient_le (change_split B f)

theorem necessary (b : Function.Surjective (algebraMap R B))
    (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g)
    (i : Function.Injective (f.baseChange B))
    (t : RegularThrough B (B ⊗[R] L) k)
    (r : ringKrullDim B ≤ n) (s : (n : ℕ∞) ≤ value B B)
    (m : obstruction R B M < ((n-k : ℕ) : WithBot ℕ∞)) :
    obstruction R B L < ((n-k : ℕ) : WithBot ℕ∞) := by
  rw [obstruction,projective_eq u a v]
  apply small_of_primes _ r
  intro J _ d e h z
  have q : ¬(projectiveIdeal R M).map (algebraMap R B) ≤ J := by
    intro l
    have y : ((n-k : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ J) := by
      rw [e,Nat.cast_le]
      exact h
    exact m.not_ge (y.trans (quotient_le l))
  apply lift_avoid b q
  intro c y w hw
  exact prime_multiple (n := n-d) i (right_exact B a v) (LinearMap.baseChange_surjective B v) t e
    (by rw [Nat.add_sub_of_le z]; exact r) (by rw [Nat.add_sub_of_le z]; exact s)
    (by omega) y hw
end Oka.Grauert.Depth
