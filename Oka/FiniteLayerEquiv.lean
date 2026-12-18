module

public import Oka.FiniteLayerSimple

/-! Additive descent for quotients and subgroups specified solely by their kernels or images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FiniteLayer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {X Y T U : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T] [AddCommGroup U]

theorem quotient (f : X →+ Y) (g : X →+ T) (a : Function.Surjective f)
    (b : Function.Surjective g) (k : ∀ x, f x = 0 ↔ g x = 0) :
    ∃ e : Y ≃+ T, ∀ x, e (f x) = g x := by
  have t (x y : X) : f x = f y ↔ g x = g y := by
    rw [← sub_eq_zero,← map_sub,k,map_sub,sub_eq_zero]
  have aux := a
  choose s hs using aux
  let u : Y →+ T := {
    toFun := fun y => g (s y)
    map_add' := fun x y => by rw [← map_add,← t,map_add,hs,hs,hs]
    map_zero' := by rw [← k,hs] }
  have l (x : X) : u (f x) = g x := (t _ _).mp (hs _)
  have j : Function.Bijective u := by
    constructor
    · intro y z h
      obtain ⟨y,rfl⟩ := a y
      obtain ⟨z,rfl⟩ := a z
      rw [l,l] at h
      exact (t _ _).mpr h
    · intro z
      obtain ⟨x,rfl⟩ := b z
      exact ⟨_,l x⟩
  exact ⟨AddEquiv.ofBijective u j,l⟩

theorem subgroup (f : X →+ T) (g : Y →+ T) (a : Function.Injective f)
    (b : Function.Injective g) (k : ∀ t, t ∈ Set.range f ↔ t ∈ Set.range g) :
    ∃ e : X ≃+ Y, ∀ x, g (e x) = f x := by
  have h : ∀ x, ∃ y, g y = f x := fun x => (k _).mp ⟨x,rfl⟩
  choose s hs using h
  let u : X →+ Y := {
    toFun := s
    map_add' := fun x y => b (by rw [hs,map_add,map_add,hs,hs])
    map_zero' := b (by rw [hs,map_zero,map_zero]) }
  have j : Function.Bijective u := by
    constructor
    · intro x y he
      exact a ((hs x).symm.trans ((congrArg g he).trans (hs y)))
    · intro y
      obtain ⟨x,hx⟩ := (k (g y)).mpr ⟨y,rfl⟩
      exact ⟨x,b ((hs x).trans hx)⟩
  exact ⟨AddEquiv.ofBijective u j,hs⟩
end Oka.Grauert.FiniteLayer
