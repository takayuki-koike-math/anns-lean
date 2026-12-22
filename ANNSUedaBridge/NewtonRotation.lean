module

public import ANNSUedaBridge.NewtonInverse

/-! # ANNS III.3.13(i). One step preserves the fixed point and multiplier. -/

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
namespace Newton
open Schroeder SmallCycles
variable {μ z w : ℂ} {f u T : ℂ → ℂ} {r s d ε M C : ℝ} {n N : ℕ}

/-- Analytic data at a specified scale. -/
structure Rotation (μ : ℂ) (f : ℂ → ℂ) (r ε : ℝ) : Prop where
  hol : AnalyticOnNhd ℂ f (closedBall 0 r)
  zero : f 0 = 0
  linear : deriv f 0 = μ
  size : ∀ z ∈ closedBall (0:ℂ) r, ‖f z-μ*z‖ ≤ ε

def residual (μ : ℂ) (f : ℂ → ℂ) (z : ℂ) := f z - μ*z

def moved (f u : ℂ → ℂ) (s : ℝ) (z : ℂ) :=
  change u (f (inverse u s z))

theorem Near.conjugate (a : Near u s d M) (f : ℂ → ℂ) (hz : z ∈ closedBall 0 s) :
    moved f u s (change u z) = change u (f z) := by rw [moved,a.unwind hz]

theorem Near.preserves (a : Near u s d M) (hs : 2*d < s)
    (hz : u 0 = 0) (ht : deriv u 0 = 0)
    (h : AnalyticAt ℂ f 0) (e : f 0 = 0) (l : deriv f 0 = μ) :
    moved f u s 0 = 0 ∧ deriv (moved f u s) 0 = μ := by
  have p : 0 < s := by linarith [a.pos]
  have m : (0:ℂ) ∈ closedBall 0 s := mem_closedBall_self p.le
  have hc : change u 0 = 0 := by simp [change,hz]
  have hb := a.unwind m
  rw [hc] at hb
  have b : HasDerivAt (change u) 1 0 := by
    simpa only [ht,add_zero] using!
      ((hasDerivAt_id' (0:ℂ)).add (a.hol _ (a.inside m)).differentiableAt.hasDerivAt)
  have hi := (a.analytic (mem_closedBall_self (sub_nonneg.mpr hs.le))).differentiableAt.hasDerivAt
  have i : HasDerivAt (inverse u s) 1 0 := by
    have c := (show HasDerivAt (inverse u s) _ (change u 0) by rw [hc];exact hi).comp 0 b
    have j : inverse u s ∘ change u =ᶠ[𝓝 0] id := by
      filter_upwards [closedBall_mem_nhds (0:ℂ) p] with z h
      exact a.unwind h
    have t := (c.congr_of_eventuallyEq j.symm).unique (hasDerivAt_id (0:ℂ))
    rw [mul_one] at t
    exact t ▸ hi
  refine ⟨by rw [moved,hb,e,hc],?_⟩
  have k : HasDerivAt f μ (inverse u s 0) := by rw [hb,← l]; exact h.differentiableAt.hasDerivAt
  have q : HasDerivAt (change u) 1 ((f ∘ inverse u s) 0) := by rw [comp_apply,hb,e]; exact b
  simpa only [one_mul,mul_one] using! (q.comp 0 (k.comp 0 i)).deriv

end Newton
end
end ANNS.ChapterIII.Dynamics
