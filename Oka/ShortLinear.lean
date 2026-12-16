module

public import Oka.LinearBoundary

/-! Short exact sequences of complex vector spaces, including transport, a dimension formula and an isomorphism test. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {E F G L : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup L]
variable [Module ℂ E] [Module ℂ F] [Module ℂ G] [Module ℂ L]



structure ShortLinear (a : E →ₗ[ℂ] F) (b : F →ₗ[ℂ] G) : Prop where
  inj : Function.Injective a
  exact : Function.Exact a b
  onto : Function.Surjective b

namespace ShortLinear
variable {a : E →ₗ[ℂ] F} {b : F →ₗ[ℂ] G} (h : ShortLinear a b)
include h

theorem transport (e : F ≃ₗ[ℂ] L) :
    ShortLinear (e.toLinearMap.comp a) (b.comp e.symm.toLinearMap) := by
  refine ⟨e.injective.comp h.inj,?_,h.onto.comp e.symm.surjective⟩
  intro x
  change b (e.symm x) = 0 ↔ ∃ y, e (a y) = x
  rw [h.exact]
  exact exists_congr fun _ => e.eq_symm_apply

theorem bijective_iff : Function.Bijective a ↔ Subsingleton G := by
  constructor
  · rintro ⟨_,hs⟩
    have hz (x : G) : x = 0 := by
      obtain ⟨y,rfl⟩ := h.onto x
      exact (h.exact y).mpr (hs y)
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro e
    exact ⟨h.inj,fun y => (h.exact y).mp (e.allEq _ _)⟩

theorem finite [FiniteDimensional ℂ F] :
    FiniteDimensional ℂ E ∧ FiniteDimensional ℂ G :=
  ⟨Module.Finite.of_injective a h.inj,Module.Finite.of_surjective b h.onto⟩

theorem dimension [FiniteDimensional ℂ F] :
    Module.finrank ℂ F = Module.finrank ℂ E + Module.finrank ℂ G := by
  have he := b.finrank_range_add_finrank_ker
  rw [h.exact.linearMap_ker_eq,LinearMap.finrank_range_of_inj h.inj,
    LinearMap.range_eq_top.mpr h.onto,finrank_top,add_comm] at he
  exact he.symm

end ShortLinear

end Oka.Grauert
