module

public import Oka.ArtinSquareLift

/-! Injectivity for any residue-nilpotent finite algebra killed by a power of the maximal ideal, from existence of local Artin lifts. -/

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

variable [IsLocalRing A] [IsLocalRing S] [IsNoetherianRing A]
variable (L : Lifts φ ψ)

include e L in
theorem injective (h : Module.Finite R (BaseTensor.res φ E))
    (t : ∀ y : E, ∃ r, IsNilpotent (y - algebraMap S E (φ r)))
    (m : ℕ) (hm : ∀ s ∈ maximalIdeal S ^ m, algebraMap S E s = 0) :
    Function.Injective (BaseTensor.compare w E) := by
  let _ := Algebra.compHom E φ
  have : Module.Finite R E := h
  have : Module.Finite A (A ⊗[R] E) := Module.Finite.base_change R A E
  rw [injective_iff_map_eq_zero]
  intro z hz
  apply (TensorProduct.comm R (BaseTensor.res φ E) A).injective
  rw [map_zero]
  change (TensorProduct.comm R (BaseTensor.res φ E) A z : A ⊗[R] E) = 0
  refine level_separated (A := A) (C := A ⊗[R] E)
    (TensorProduct.comm R (BaseTensor.res φ E) A z) ?_
  intro j
  let J := level A (A ⊗[R] E) j
  let Q := (A ⊗[R] E) ⧸ J
  let q : A ⊗[R] E →+* Q := Ideal.Quotient.mk J
  rcases subsingleton_or_nontrivial Q with a | a
  · exact a.elim _ _
  let _ : IsLocalRing Q := local_tensor (R := R) t q Ideal.Quotient.mk_surjective
  let _ : IsArtinianRing Q := level_artinian (A := A) (C := A ⊗[R] E) j
  let g := q.comp (algebraMap A (A ⊗[R] E))
  let u := (q.comp (right R A E)).comp (algebraMap S E)
  have hg : IsLocalHom g := local_of_power g j (fun x hx => level_zero j x hx)
  have hu : IsLocalHom u := local_of_power u m (by
    intro s hs
    rw [RingHom.comp_apply,hm s hs,map_zero])
  have he (r : R) : g (algebraMap R A r) = u (φ r) :=
    congrArg q (right_scalar (A := A) (E := E) r).symm
  obtain ⟨k,hk,gk⟩ := L Q g u hg hu he
  exact detect ψ w e z hz q k hk gk
end Oka.Grauert.ArtinSquare
