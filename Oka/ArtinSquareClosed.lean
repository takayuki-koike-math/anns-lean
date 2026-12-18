module

public import Oka.ArtinSquareCriterion

/-! A quotient square is tested by the equations in the total local ring. It satisfies the full ring pushout property. -/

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

/-- Pointwise quotient data, allowing arbitrary (including nonradical) ideals. -/
structure Closed (φ : R →+* S) (ψ : A →+* B) : Prop where
  base : Function.Surjective φ
  total : Function.Surjective ψ
  equations : RingHom.ker ψ ≤ Ideal.map (algebraMap R A) (RingHom.ker φ)

theorem descend (f : Function.Surjective ψ) (i : A →+* C)
    (a : RingHom.ker ψ ≤ RingHom.ker i) :
    ∃ k : B →+* C, ∀ x, k (ψ x) = i x := by
  let q := Ideal.Quotient.lift (RingHom.ker ψ) i a
  let u := RingHom.quotientKerEquivOfSurjective f
  refine ⟨q.comp u.symm.toRingHom,fun x => ?_⟩
  change q ((RingHom.quotientKerEquivOfSurjective f).symm (ψ x)) = i x
  rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
  rfl

theorem ker_le (i : A →+* C) (j : S →+* C)
    (t : ∀ r, i (algebraMap R A r) = j (φ r)) :
    Ideal.map (algebraMap R A) (RingHom.ker φ) ≤ RingHom.ker i := by
  refine Ideal.map_le_iff_le_comap.mpr ?_
  intro x hx
  change i (algebraMap R A x) = 0
  rw [t,show φ x = 0 from hx,map_zero]

include e in
theorem closed_lifts (c : Closed φ ψ) (i : A →+* C) (j : S →+* C)
    (t : ∀ r, i (algebraMap R A r) = j (φ r)) :
    ∃! k : B →+* C, (∀ a, k (ψ a) = i a) ∧ ∀ s, k (algebraMap S B s) = j s := by
  obtain ⟨k,hk⟩ := descend ψ c.total i (c.equations.trans (ker_le i j t))
  refine ⟨k,⟨hk,fun s => ?_⟩,?_⟩
  · obtain ⟨x,rfl⟩ := c.base s
    rw [← compatible ψ w e,hk,t]
  · intro l h
    ext b
    obtain ⟨x,rfl⟩ := c.total b
    rw [h.1,hk]

include e in
theorem closed_equations (c : Closed φ ψ) :
    RingHom.ker ψ = Ideal.map (algebraMap R A) (RingHom.ker φ) :=
  le_antisymm c.equations (ker_le ψ (algebraMap S B) (compatible ψ w e))
end Oka.Grauert.ArtinSquare
