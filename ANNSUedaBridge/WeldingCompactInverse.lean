module

public import ANNSUedaBridge.WeldingOrientation

/-! # ANNS III.3.11. Inversion of an immersed compact trace. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

/-- The inverse of a continuous injection on a compact subset, viewed
as a function on the ambient plane. -/
def inverseTrace (g : ℂ → ℂ) (U : Set ℂ) : ℂ → ℂ := invFunOn g U

theorem inverse_at (p : InjOn g U) (h : x ∈ U) : inverseTrace g U (g x) = x :=
  p.leftInvOn_invFunOn h

theorem inverse_maps (p : InjOn g U) : MapsTo (inverseTrace g U) (g '' U) U := by
  rintro _ ⟨x,h,rfl⟩
  rwa [inverse_at p h]

theorem inverse_right (p : InjOn g U) (h : x ∈ g '' U) :
    g (inverseTrace g U x) = x := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [inverse_at p hx]

theorem inverse_cont (t : IsCompact U) (c : ContinuousOn g U) (p : InjOn g U) :
    ContinuousOn (inverseTrace g U) (g '' U) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [ContinuousWithinAt,inverse_at p hx]
  intro s hs
  obtain ⟨V,v,w,m⟩ := _root_.mem_nhds_iff.mp hs
  have k := (t.diff w).image_of_continuousOn (c.mono sdiff_subset)
  have u : g x ∉ g '' (U \ V) := by
    rintro ⟨y,⟨hy,i⟩,h⟩
    exact i ((p hy hx h).symm ▸ m)
  change ∀ᶠ z in 𝓝[g '' U] (g x), inverseTrace g U z ∈ s
  filter_upwards [mem_nhdsWithin_of_mem_nhds (k.isClosed.isOpen_compl.mem_nhds u),
    self_mem_nhdsWithin] with z h hz
  apply v
  exact of_not_not fun q => h ⟨_,⟨inverse_maps p hz,q⟩,inverse_right p hz⟩

theorem inverse_deriv (t : IsCompact U) (c : ContinuousOn g U) (p : InjOn g U)
    (h : x ∈ U) (b : HasDerivWithinAt g d U x) (a : d ≠ 0) :
    HasDerivWithinAt (inverseTrace g U) d⁻¹ (g '' U) (g x) :=
  inverse_within (mem_image_of_mem _ h) (by rwa [inverse_at p h]) a
    ((inverse_cont t c p _ (mem_image_of_mem _ h)).tendsto_nhdsWithin (inverse_maps p))
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hz => inverse_right p hz))

end Welding
end
end ANNS.ChapterIII.Dynamics
