module

public import Oka.FiniteLayerEquiv

/-! Comparison of the ends of short exact rows from isomorphisms of the other two terms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FiniteLayer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {X Y T U : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T] [AddCommGroup U]

variable {X' Y' T' : Type} [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup T']

theorem right (f : X → Y) (g : Y →+ T) (f' : X' → Y') (g' : Y' →+ T')
    (p : Function.Exact f g) (q : Function.Exact f' g')
    (a : Function.Surjective g) (b : Function.Surjective g')
    (u : X ≃+ X') (v : Y ≃+ Y') (e : ∀ x, v (f x) = f' (u x)) :
    ∃ w : T ≃+ T', ∀ y, w (g y) = g' (v y) := by
  refine quotient g (g'.comp v.toAddMonoidHom) a (b.comp v.surjective) (fun y => ?_)
  change g y = 0 ↔ g' (v y) = 0
  rw [p y,q (v y)]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨u x,(e x).symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨x,rfl⟩ := u.surjective x
    exact ⟨x,v.injective ((e x).trans hx)⟩

theorem left (f : X →+ Y) (g : Y → T) (f' : X' →+ Y') (g' : Y' → T')
    (p : Function.Exact f g) (q : Function.Exact f' g')
    (a : Function.Injective f) (b : Function.Injective f')
    (v : Y ≃+ Y') (w : T ≃+ T') (e : ∀ y, w (g y) = g' (v y)) :
    ∃ u : X ≃+ X', ∀ x, f' (u x) = v (f x) := by
  refine subgroup (v.toAddMonoidHom.comp f) f' (v.injective.comp a) b (fun y => ?_)
  obtain ⟨y,rfl⟩ := v.surjective y
  rw [← q,← e,map_eq_zero_iff w w.injective,p]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,v.injective hx⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,rfl⟩
end Oka.Grauert.FiniteLayer
