module

public import Oka.TransitionDimension

/-! Transport of ranks through surjective and injective comparison maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Truncation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {E F G L : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup L]
variable [Module ℂ E] [Module ℂ F] [Module ℂ G] [Module ℂ L]



theorem post_rank (a : E →ₗ[ℂ] F) (b : F →ₗ[ℂ] G) (h : Function.Injective b) :
    Module.finrank ℂ ↥(b.comp a).range = Module.finrank ℂ ↥a.range := by
  let u := b.comp a.range.subtype
  have e : (b.comp a).range = u.range := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨_,x,rfl⟩,rfl⟩
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
  rw [e]
  exact LinearMap.finrank_range_of_inj (h.comp a.range.subtype_injective)

theorem square_rank (a : E →ₗ[ℂ] F) (b : G →ₗ[ℂ] L) (r : E →ₗ[ℂ] G) (s : F →ₗ[ℂ] L)
    (hr : Function.Surjective r) (hs : Function.Injective s)
    (h : ∀ x, b (r x) = s (a x)) :
    Module.finrank ℂ ↥b.range = Module.finrank ℂ ↥a.range := by
  have e : b.range = (s.comp a).range := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := hr x
      exact ⟨x,(h x).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,h x⟩
  rw [e,post_rank _ _ hs]

end Oka.Grauert.Truncation
