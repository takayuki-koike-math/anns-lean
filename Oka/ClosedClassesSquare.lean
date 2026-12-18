module

public import Oka.ClosedClassesMap

/-! Exactness criterion for the comparison in a square with a surjection and an isomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R A B C D : Type} [Ring R]
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
variable [Module R A] [Module R B] [Module R C] [Module R D]

theorem square_iff (f : A →ₗ[R] B) (e : B →ₗ[R] D) (t : A →ₗ[R] C) (g : C →ₗ[R] D)
    (he : Function.Bijective e) (ht : Function.Surjective t) (h : ∀ x, e (f x) = g (t x)) :
    Function.Bijective g ↔ Function.Surjective f ∧ f.ker = t.ker := by
  constructor
  · rintro ⟨i,s⟩
    constructor
    · intro y
      obtain ⟨c,hc⟩ := s (e y)
      obtain ⟨x,rfl⟩ := ht c
      exact ⟨x,he.1 ((h x).trans hc)⟩
    · ext x
      rw [LinearMap.mem_ker,LinearMap.mem_ker,← map_eq_zero_iff e he.1,h,
        map_eq_zero_iff g i]
  · rintro ⟨s,k⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro y
      obtain ⟨x,rfl⟩ := ht y
      rw [← h,map_eq_zero_iff e he.1,← LinearMap.mem_ker,k]
      exact fun m => m
    · intro y
      obtain ⟨z,rfl⟩ := he.2 y
      obtain ⟨x,rfl⟩ := s z
      exact ⟨t x,(h x).symm⟩
end Oka.Grauert.ClosedChange
