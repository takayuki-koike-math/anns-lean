module

public import ANNSUedaBridge.DynamicsLogFactor

/-! # ANNS III.3.8. An invariant disc and uniform control of the logarithmic series -/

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

variable {f g h : ℂ → ℂ} {a c z μ : ℂ} {m n d : ℕ}


namespace Boettcher
variable {s t u : ℂ → ℂ} {b : ℂ} {r : ℝ}

/-- The common invariant disc used in the logarithmic construction. -/
structure Window (f u : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  inside : MapsTo f (ball 0 r) (ball 0 r)
  hol : AnalyticOnNhd ℂ f (ball 0 r)
  logHol : AnalyticOnNhd ℂ u (ball 0 r)
  bound : ∀ z ∈ ball 0 r, ‖u z‖ ≤ 1

theorem window (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (h : Attracting f)
    (hu : AnalyticAt ℂ u 0) (hz : u 0 = 0) : ∃ r, Window f u r := by
  obtain ⟨q,hq,h1⟩ := exists_between h
  have he := hu.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖u 0‖ < 1 by rw [hz,norm_zero];exact zero_lt_one))
  obtain ⟨r,hr,e,o,v⟩ := contraction_disc hf h0 hq (hu.eventually_analyticAt.and he)
  refine ⟨r,hr,?_,o,fun _ a => (e a).1,fun _ a => (e a).2.le⟩
  intro z a
  exact mem_ball_zero_iff.mpr (((v z a).trans
    (mul_le_of_le_one_left (norm_nonneg _) h1.le)).trans_lt (mem_ball_zero_iff.mp a))

def term (f u : ℂ → ℂ) (b : ℂ) (n : ℕ) (w : ℂ) := b^(n+1) * u (f^[n] w)
def series (f u : ℂ → ℂ) (b : ℂ) (w : ℂ) := ∑' n, term f u b n w

namespace Window
variable (W : Window f u r)
include W

theorem term_bound (hb : ‖b‖ < 1) (n : ℕ) (hz : z ∈ ball (0:ℂ) r) :
    ‖term f u b n z‖ ≤ ‖b‖ ^ n := by
  rw [term,norm_mul,norm_pow,pow_succ]
  exact (mul_le_of_le_one_right (by positivity) (W.bound _ (W.inside.iterate n hz))).trans
    (mul_le_of_le_one_right (by positivity) hb.le)

theorem iterates (n : ℕ) (hz : z ∈ ball (0:ℂ) r) : AnalyticAt ℂ (f^[n]) z := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [iterate_succ']
    exact (W.hol _ (W.inside.iterate n hz)).comp ih

theorem regular (n : ℕ) (b : ℂ) : DifferentiableOn ℂ (term f u b n) (ball 0 r) := by
  intro w hw
  exact (analyticAt_const.mul ((W.logHol _ (W.inside.iterate n hw)).comp
    (W.iterates n hw))).differentiableAt.differentiableWithinAt

theorem summable (hb : ‖b‖ < 1) (hz : z ∈ ball (0:ℂ) r) :
    Summable (fun n => term f u b n z) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hb)
    (fun n => W.term_bound hb n hz)

end Window
end Boettcher

end
end ANNS.ChapterIII.Dynamics
