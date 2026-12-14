module

public import ANNS.ChapterI.TorusAngles

/-! # I.8.11. Intrinsic critical points from tangent velocities -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.TorusHeight

open Real

/-- The derivative of the ambient height vanishes on every tangent velocity. -/
def Stationary (x : Space) : Prop :=
  ∀ γ : ℝ → Space, γ 0 = x → DifferentiableAt ℝ γ 0 → (∀ᶠ t in 𝓝 0, γ t ∈ torus) →
    HasDerivAt (fun t ↦ (γ t).1) 0 0

theorem stationary_surface (p : ℝ × ℝ) :
    Stationary (surface p) ↔ sin p.1 = 0 ∧ sin p.2 = 0 := by
  constructor
  · intro h
    apply (critical_iff p.1 p.2).mp
    constructor
    · have k := h (fun t ↦ surface (p.1 + t,p.2)) (by simp)
        ((smooth_surface.differentiable (by simp)).differentiableAt.comp _
          (by fun_prop : DifferentiableAt ℝ (fun t : ℝ ↦ (p.1 + t,p.2)) 0))
        (Eventually.of_forall fun _ ↦ ⟨_,rfl⟩)
      have d := (hasDerivAt_u (p.1 + 0) p.2).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add p.1)
      rw [deriv_u]
      simpa using d.unique k
    · have k := h (fun t ↦ surface (p.1,p.2 + t)) (by simp)
        ((smooth_surface.differentiable (by simp)).differentiableAt.comp _
          (by fun_prop : DifferentiableAt ℝ (fun t : ℝ ↦ (p.1,p.2 + t)) 0))
        (Eventually.of_forall fun _ ↦ ⟨_,rfl⟩)
      have d := (hasDerivAt_v p.1 (p.2 + 0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add p.2)
      rw [deriv_v]
      simpa using d.unique k
  · rintro ⟨hu,hv⟩ γ hγ hd hmem
    let w := angles p ∘ γ
    have hw : DifferentiableAt ℝ w 0 := by
      apply DifferentiableAt.comp _ _ hd
      rw [hγ]
      exact (smooth_angles p).differentiableAt (by simp)
    have hw0 : w 0 = p := by
      rw [show w 0 = angles p (γ 0) from rfl,hγ]
      exact (angles_left p).self_of_nhds
    have ht : Tendsto γ (𝓝 0) (𝓝[torus] (surface p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hγ ▸ hd.continuousAt.tendsto,hmem⟩
    have hd' := ((hw.snd.hasDerivAt.cos).const_add 2).mul hw.fst.hasDerivAt.cos
    have k : HasDerivAt (fun t ↦ (surface (w t)).1) 0 0 := by
      simp only [hw0, hu, hv, neg_zero, zero_mul, mul_zero, add_zero] at hd'
      exact hd'
    exact k.congr_of_eventuallyEq ((ht.eventually (angles_right p)).mono
      fun _ e ↦ congrArg Prod.fst e.symm)

theorem critical_points {x : Space} (hx : x ∈ torus) :
    Stationary x ↔ x = (3,0,0) ∨ x = (1,0,0) ∨ x = (-3,0,0) ∨ x = (-1,0,0) := by
  obtain ⟨p,rfl⟩ := hx
  exact (stationary_surface p).trans (critical_param_iff p.1 p.2)

end ANNS.TorusHeight
