module

public import ANNS.ChapterI.CircleHeightInterval

/-! # I.8.9. The poles are precisely the stationary points -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.CircleHeight

def south : ℝ × ℝ := (0,-1)
def north : ℝ × ℝ := (0,1)

theorem pole {x : ℝ × ℝ} (hx : x ∈ circle) (h : x.2 = 1 ∨ x.2 = -1) :
    x = south ∨ x = north := by
  change x.1^2+x.2^2=1 at hx
  rcases h with h|h
  · exact Or.inr (Prod.ext (by change x.1 = 0; nlinarith) h)
  · exact Or.inl (Prod.ext (by change x.1 = 0; nlinarith) h)

def Stationary (x : ℝ × ℝ) : Prop :=
  ∀ γ : ℝ → ℝ × ℝ, γ 0 = x → DifferentiableAt ℝ γ 0 → (∀ᶠ t in 𝓝 0, γ t ∈ circle) →
    deriv (fun t ↦ (γ t).2) 0 = 0

theorem critical {x : ℝ × ℝ} (hx : x ∈ circle) :
    Stationary x ↔ x = south ∨ x = north := by
  constructor
  · intro h
    apply pole hx
    rcases (bounds hx).2.eq_or_lt with he|hl
    · exact Or.inl he
    have hq : coord x ^ 2 < 1 := by rw [coord_sq hx hl]; linarith
    have ht : DifferentiableAt ℝ (fun t : ℝ ↦ coord x + t) 0 := by fun_prop
    have ha : ∀ᶠ t : ℝ in 𝓝 0, (coord x + t)^2 < 1 :=
      (ht.continuousAt.pow 2).eventually (gt_mem_nhds (by simpa using hq))
    have hh := h (fun t ↦ arc (coord x + t)) (by simp [arc_coord hx hl])
      ((smooth_arc (by simpa using hq : (coord x + (0:ℝ))^2 < 1)).differentiableAt
        (by simp) |>.comp _ ht) (ha.mono fun _ e ↦ arc_mem e.le)
    have k := ((((hasDerivAt_id' (0:ℝ)).const_add (coord x)).pow 2).const_mul 2).sub_const 1
    change deriv (fun t : ℝ ↦ 2*(coord x+t)^2-1) 0 = 0 at hh
    have e := k.deriv.symm.trans hh
    norm_num at e
    right
    have hz : coord x = 0 := by linarith
    have hs := coord_sq hx hl
    rw [hz] at hs
    linarith
  · rintro (rfl|rfl) γ hγ _ hm
    · apply IsLocalMin.deriv_eq_zero
      exact hm.mono fun t ht ↦ by simpa [hγ,south] using (bounds ht).1
    · apply IsLocalMax.deriv_eq_zero
      exact hm.mono fun t ht ↦ by simpa [hγ,north] using (bounds ht).2

end ANNS.CircleHeight
