module

public import ANNS.ChapterI.SubharmonicClipping
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! # I.9.5 — log |f|² as a subharmonic function taking the value −∞ at zeros
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z : ℂ} {r b : ℝ}

/-- At a point with finite value a local harmonic representative suffices.
At a pole only upper semicontinuity is needed. -/
theorem of_harmonic_locus (hU : IsOpen U) (hu : UpperSemicontinuousOn u U)
    (h : ∀ c ∈ U, u c ≠ ⊥ → ∃ v : ℂ → ℝ,HarmonicAt v c ∧
      ∀ᶠ y in 𝓝 c,u y = ↑(v y)) : SubharmonicOn u U := by
  refine ⟨hu,?_⟩
  intro c hc
  by_cases hp : u c = ⊥
  · rw [hp]
    exact Eventually.of_forall fun _ _ ↦ bot_le
  obtain ⟨v,hv,he⟩ := h c hc hp
  have hs : {y | y ∈ U ∧ HarmonicAt v y ∧ u y = ↑(v y)} ∈ 𝓝 c :=
    inter_mem (hU.mem_nhds hc) (hv.eventually.and he)
  filter_upwards [small_discs hs] with r hr
  intro b
  have hh : HarmonicOnNhd v (closedBall c |r|) := by
    rw [abs_of_pos hr.1]
    exact fun _ hx ↦ (hr.2 hx).2.1
  have ha : ContinuousOn v (sphere c |r|) := fun y hy ↦
    (hh y (sphere_subset_closedBall hy)).1.continuousAt.continuousWithinAt
  rw [he.self_of_nhds,WithBot.coe_le_coe,← hh.circleAverage_eq]
  refine circleAverage_mono ha.circleIntegrable'
    (clip_integrable hu hr.1.le (fun _ hx ↦ (hr.2 (sphere_subset_closedBall hx)).1) b) ?_
  intro y hy
  rw [abs_of_pos hr.1] at hy
  rw [clip_coe (hr.2 (sphere_subset_closedBall hy)).2.2]
  exact le_max_right _ _

variable {f : ℂ → ℂ}

/-- The real logarithm in Lean takes value zero at zero. This extended
logarithm uses the pole prescribed on p.203 instead. -/
def logSq (f : ℂ → ℂ) (z : ℂ) : WithBot ℝ :=
  if f z = 0 then ⊥ else ↑(Real.log (‖f z‖ ^ 2))

theorem logSq_zero (h : f z = 0) : logSq f z = ⊥ := by simp [logSq,h]

theorem logSq_lt (a : ℝ) : logSq f z < (a : WithBot ℝ) ↔ ‖f z‖ ^ 2 < Real.exp a := by
  by_cases h : f z = 0
  · simp [logSq,h,Real.exp_pos]
  · rw [logSq,ite_eq_right h,WithBot.coe_lt_coe,Real.log_lt_iff_lt_exp
      (pow_pos (norm_pos_iff.mpr h) 2)]

theorem logSq_upper (hf : ContinuousOn f U) : UpperSemicontinuousOn (logSq f) U := by
  intro x hx a ha
  cases a with
  | bot => exact (not_lt_bot ha).elim
  | coe b =>
    have hh := (hf x hx).norm.pow 2
    filter_upwards [hh.eventually (gt_mem_nhds ((logSq_lt b).mp ha))] with y hy
    exact (logSq_lt b).mpr hy

theorem logSq_harmonic (hf : AnalyticAt ℂ f z) (h : f z ≠ 0) :
    HarmonicAt (fun y ↦ Real.log (‖f y‖ ^ 2)) z := by
  have hh := hf.harmonicAt_log_norm h
  convert hh.add hh using 1
  funext y
  simp [Real.log_pow,two_mul]

theorem mini_exercise_9_5_subharmonic (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    SubharmonicOn (logSq f) U := by
  apply of_harmonic_locus hU (logSq_upper hf.continuousOn)
  intro x hx h
  have hn : f x ≠ 0 := fun h₀ ↦ h (logSq_zero h₀)
  have ha := hf.analyticAt (hU.mem_nhds hx)
  refine ⟨_,logSq_harmonic ha hn,?_⟩
  filter_upwards [ha.continuousAt.eventually_ne hn] with y hy
  exact ite_eq_right hy

end ANNS.OneVariable
