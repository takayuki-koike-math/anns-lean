module

public import Oka.FiniteLayerRows

/-! The middle isomorphism test on exact additive rows, with explicit lifting hypotheses. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FiniteLayer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {X Y T U : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T] [AddCommGroup U]

variable {X' Y' T' : Type} [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup T']

theorem middle (f : X →+ Y) (g : Y →+ T) (f' : X' →+ Y') (g' : Y' →+ T')
    (p : Function.Exact f g) (q : Function.Exact f' g')
    (a : Function.Surjective g) (b : Function.Injective f')
    (u : X →+ X') (v : Y →+ Y') (w : T →+ T')
    (e : ∀ x, v (f x) = f' (u x)) (j : ∀ y, w (g y) = g' (v y))
    (i : Function.Bijective u) (k : Function.Bijective w) :
    Function.Bijective v := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    have m : g y = 0 := k.1 (by rw [j,hy,map_zero,map_zero])
    obtain ⟨x,rfl⟩ := (p y).mp m
    have n : u x = 0 := b (by rw [← e,hy,map_zero])
    rw [(map_eq_zero_iff u i.1).mp n,map_zero]
  · intro y
    obtain ⟨t,ht⟩ := k.2 (g' y)
    obtain ⟨z,rfl⟩ := a t
    obtain ⟨x,hx⟩ := (q (y-v z)).mp (by rw [map_sub,← j,ht,sub_self])
    obtain ⟨x,rfl⟩ := i.2 x
    exact ⟨f x + z,by rw [map_add,e,hx,sub_add_cancel]⟩
end Oka.Grauert.FiniteLayer
