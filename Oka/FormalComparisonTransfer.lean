module

public import Oka.FormalComparisonNatural

/-! Transport a linear exact sequence to the cohomology systems by the comparison isomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {U V W U' V' W' : Type}
variable [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
variable [Module ℂ U] [Module ℂ V] [Module ℂ W]
variable [Module ℂ U'] [Module ℂ V'] [Module ℂ W']
variable (e : U ≃ₗ[ℂ] U') (h : V ≃ₗ[ℂ] V') (k : W ≃ₗ[ℂ] W')
variable (v : U →ₗ[ℂ] V) (w : V →ₗ[ℂ] W)

def via : U' →ₗ[ℂ] V' :=
  h.toLinearMap.comp (v.comp e.symm.toLinearMap)

theorem via_apply (x : U) : via e h v (e x) = h (v x) := by
  change h (v (e.symm (e x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem via_exact (i : Function.Exact v w) :
    Function.Exact (via e h v) (via h k w) := by
  intro z
  obtain ⟨x,rfl⟩ := h.surjective z
  rw [via_apply,map_eq_zero_iff _ k.injective,i x]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨e y,via_apply _ _ _ _⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [via_apply] at hy
    exact ⟨z,h.injective hy⟩

theorem via_surj (a : Function.Surjective v) : Function.Surjective (via e h v) := by
  intro y
  obtain ⟨x,rfl⟩ := h.surjective y
  obtain ⟨z,rfl⟩ := a x
  exact ⟨_,via_apply _ _ _ _⟩

theorem via_inj (a : Function.Injective v) : Function.Injective (via e h v) :=
  h.injective.comp (a.comp e.symm.injective)
end Oka.Grauert.FormalComparison
