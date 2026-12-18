module

public import Oka.AnalyticSpaceTestRealize

/-! Quotient presentations with equal kernels and their compatible ring equivalences. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SameKernel
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
variable (f : R →+* B) (g : R →+* C) (s : Function.Surjective f) (t : Function.Surjective g)
    (h : RingHom.ker f = RingHom.ker g)

include s t h in
theorem exists_equiv : ∃ e : B ≃+* C, ∀ x, e (f x) = g x := by
  obtain ⟨v,k,l⟩ := Infinitesimal.embed f g s h
  have b : Function.Surjective v := by
    intro y
    obtain ⟨x,rfl⟩ := t y
    exact ⟨f x,l x⟩
  exact ⟨RingEquiv.ofBijective v ⟨k,b⟩,l⟩

def equiv : B ≃+* C := (exists_equiv f g s t h).choose

theorem apply (x : R) : equiv f g s t h (f x) = g x :=
  (exists_equiv f g s t h).choose_spec x
end SameKernel
end Oka.Grauert.AnalyticSpace
