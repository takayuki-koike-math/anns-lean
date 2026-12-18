module

public import Oka.DepthPartial

/-! A prime-avoiding scalar splitting for differentials of free resolutions. -/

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

variable {f : M →ₗ[R] N} {g : N →ₗ[R] L} [Module.Finite R M] [Module.Free R M]
  [Module.Finite R N] [Module.Free R N] [p.IsPrime]

theorem scalar_inverse [Nontrivial R] (a : Function.Injective (f.lTensor (R ⧸ p))) :
    ∃ s ∉ p, ∃ h : N →ₗ[R] M, h.comp f = s • LinearMap.id := by
  let B := Module.finBasis R M
  obtain ⟨s,t,h,u,_⟩ := partial_inverse B f a Finset.univ
  exact ⟨s,t,h,B.ext (fun i => u i (Finset.mem_univ _))⟩

theorem syzygy_inverse [IsNoetherianRing R] [IsLocalRing R]
    (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g)
    (t : RegularThrough R L k)
    (e : ringKrullDim (R ⧸ p) = d) (r : ringKrullDim R ≤ ((d+n : ℕ) : WithBot ℕ∞))
    (s : ((d+n : ℕ) : ℕ∞) ≤ value R R) (c : n ≤ k) :
    ∃ b ∉ p, ∃ h : N →ₗ[R] M, h.comp f = b • LinearMap.id :=
  scalar_inverse (prime_tensor u a v t e r s c)
end Oka.Grauert.Depth
