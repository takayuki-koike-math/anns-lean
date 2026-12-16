module

public import Oka.SegmentIntegral

/-! Cauchy jump across a real segment. The subtracted kernel is holomorphic even on the diagonal. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]


open Preparation
variable {a b : ℝ} {p : V} {f z : V → ℂ} {e : V}

def shifted (e : V) (z : V → ℂ) (x : V) (w : ℂ) := x + (w - z x) • e

def slopeAt (e : V) (f : V → ℂ) (x : V) (s : ℂ) :=
  dslope (fun t : ℂ => f (x + t • e)) 0 s

omit [FiniteDimensional ℂ V] in
theorem slope_value (s : ℂ) (h : s ≠ 0) :
    slopeAt e f p s = (f (p + s • e) - f p) / s := by
  simp [slopeAt,dslope_of_ne _ h,slope_def_field]

theorem slope_hol (hf : AnalyticAt ℂ f p) (s : ℂ) (hs : AnalyticAt ℂ f (p + s • e)) :
    AnalyticAt ℂ (fun q : V × ℂ => slopeAt e f q.1 q.2) (p,s) := by
  by_cases h : s = 0
  · subst s
    let F := fun q : V × ℂ => f ((p + q.1) + q.2 • e)
    have ha : AnalyticAt ℂ F 0 := hf.comp_of_eq
      (f := fun q : V × ℂ => (p + q.1) + q.2 • e)
      ((analyticAt_const.add analyticAt_fst).add (analyticAt_snd.smul analyticAt_const)) (by simp)
    obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
    have hm : cylinder V r r ⊆ ball 0 r := fun q hq => by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]; exact hq
    have ha' := analyticOnNhd_ySlope hr F (R := r) (fun q hq => hU (hm hq))
      (0,0) ⟨mem_ball_self hr,mem_ball_self hr⟩
    apply (ha'.comp_of_eq (f := fun q : V × ℂ => (q.1 - p,q.2))
      ((analyticAt_fst.sub analyticAt_const).prod analyticAt_snd) (by simp)).congr
    exact Eventually.of_forall fun w => by simp [slopeAt,ySlope,F]
  · have hu := hs.comp_of_eq (f := fun q : V × ℂ => q.1 + q.2 • e)
      (analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)) (x := (p,s)) rfl
    apply ((hu.sub (hf.comp_of_eq analyticAt_fst rfl)).div analyticAt_snd h).congr
    filter_upwards [continuous_snd.continuousAt.eventually_ne h] with x hx
    exact (slope_value x.2 hx).symm

def raw (e : V) (z f : V → ℂ) (a b : ℝ) (x : V) :=
  ∫ t : ℝ in a..b, f (shifted e z x t) / ((t : ℂ) - z x)

def subtracted (e : V) (z f : V → ℂ) (a b : ℝ) (x : V) :=
  ∫ t : ℝ in a..b, slopeAt e f x ((t : ℂ) - z x)

def traceValue (e : V) (z f : V → ℂ) (a b : ℝ) (x : V) :=
  subtracted e z f a b x + f x * (log (b-z x) - log (z x-a))

def Across (e : V) (z f : V → ℂ) (a b : ℝ) (x : V) :=
  ∀ t ∈ Icc a b, AnalyticAt ℂ f (shifted e z x t)

omit [FiniteDimensional ℂ V] in
theorem Across.near (hz : AnalyticAt ℂ z p) (h : Across e z f a b p) :
    ∀ᶠ x in 𝓝 p, Across e z f a b x := by
  apply tube isCompact_Icc
  intro t ht
  have hh : ContinuousAt (fun q : V × ℝ => shifted e z q.1 q.2) (p,t) :=
    continuousAt_fst.add (((continuous_ofReal.continuousAt.comp continuousAt_snd).sub
      (hz.continuousAt.comp continuousAt_fst)).smul continuousAt_const)
  exact hh.tendsto.eventually (h t ht).eventually_analyticAt

theorem raw_hol (hab : a ≤ b) (hz : AnalyticAt ℂ z p) (h : Across e z f a b p)
    (hn : (z p).im ≠ 0) : AnalyticAt ℂ (raw e z f a b) p := by
  apply analytic_integral hab (fun q => f (shifted e z q.1 q.2) / (q.2 - z q.1))
  intro t ht
  have h' : AnalyticAt ℂ (fun q : V × ℂ => q.2 - z q.1) (p,(t : ℂ)) :=
    analyticAt_snd.sub (hz.comp_of_eq analyticAt_fst rfl)
  exact ((h t ht).comp_of_eq (f := fun q => shifted e z q.1 q.2)
    (analyticAt_fst.add (h'.smul analyticAt_const)) rfl).div h' (sub_real_ne hn t)

theorem trace_hol (hab : a ≤ b) (hz : AnalyticAt ℂ z p) (h : Across e z f a b p)
    (hf : AnalyticAt ℂ f p) (ha : a < (z p).re) (hb : (z p).re < b) :
    AnalyticAt ℂ (traceValue e z f a b) p := by
  have hs : AnalyticAt ℂ (subtracted e z f a b) p := by
    apply analytic_integral hab (fun q => slopeAt e f q.1 (q.2 - z q.1))
    intro t ht
    exact (slope_hol hf ((t : ℂ)-z p) (h t ht)).comp_of_eq
      (f := fun q : V × ℂ => (q.1,q.2-z q.1))
      (analyticAt_fst.prod (analyticAt_snd.sub (hz.comp_of_eq analyticAt_fst rfl))) rfl
  have h₁ : (b : ℂ) - z p ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simpa using hb))
  have h₂ : z p - a ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simpa using ha))
  exact hs.add (hf.mul (((analyticAt_const.sub hz).clog h₁).sub
    ((hz.sub analyticAt_const).clog h₂)))


omit [FiniteDimensional ℂ V] in
theorem raw_eq (hab : a ≤ b) (h : Across e z f a b p) (hn : (z p).im ≠ 0) :
    raw e z f a b p = subtracted e z f a b p +
      f p * (log (b - z p) - log (a - z p)) := by
  have hc : ContinuousOn (fun t : ℝ => f (shifted e z p t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro t ht
    exact ((h t ht).continuousAt.comp
      (f := fun t : ℝ => shifted e z p t)
      (continuous_const.add ((continuous_ofReal.sub continuous_const).smul
        continuous_const)).continuousAt).continuousWithinAt
  have hd : Continuous (fun t : ℝ => (t : ℂ) - z p) := continuous_ofReal.sub continuous_const
  have hr := hc.div hd.continuousOn (fun t _ => sub_real_ne hn t)
  have hs := (continuousOn_const (c := f p)).mul
    (hd.continuousOn.inv₀ (s := uIcc a b) (fun t _ => sub_real_ne hn t))
  rw [← kernel_integral hn,← intervalIntegral.integral_const_mul,← sub_eq_iff_eq_add,
    raw,← intervalIntegral.integral_sub (f := fun t : ℝ => f (shifted e z p t) / ((t : ℂ)-z p))
      (g := fun t : ℝ => f p * ((t : ℂ)-z p)⁻¹) hr.intervalIntegrable hs.intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [slope_value _ (sub_real_ne hn t),sub_div,div_eq_mul_inv (f p)]
  rfl

theorem log_minus_above {w : ℂ} (h : 0 < w.im) : log (-w) = log w - Real.pi * I := by
  apply Complex.ext <;> simp [log_re,log_im,arg_neg_eq_arg_sub_pi_of_im_pos h]

theorem log_minus_below {w : ℂ} (h : w.im < 0) : log (-w) = log w + Real.pi * I := by
  apply Complex.ext <;> simp [log_re,log_im,arg_neg_eq_arg_add_pi_of_im_neg h]

def upper (e : V) (z f : V → ℂ) (a b : ℝ) (x : V) :=
  if 0 < (z x).im then raw e z f a b x else traceValue e z f a b x + f x * (Real.pi * I)

def lower (e : V) (z f : V → ℂ) (a b : ℝ) (x : V) :=
  if (z x).im < 0 then raw e z f a b x else traceValue e z f a b x - f x * (Real.pi * I)

omit [FiniteDimensional ℂ V] in
theorem upper_eq (hab : a ≤ b) (h : Across e z f a b p) :
    upper e z f a b p = traceValue e z f a b p + f p * (Real.pi * I) := by
  unfold upper
  split_ifs with hu
  · rw [raw_eq hab h hu.ne',← neg_sub (z p) (a : ℂ),log_minus_above (by simpa using hu),traceValue]
    ring
  · rfl

omit [FiniteDimensional ℂ V] in
theorem lower_eq (hab : a ≤ b) (h : Across e z f a b p) :
    lower e z f a b p = traceValue e z f a b p - f p * (Real.pi * I) := by
  unfold lower
  split_ifs with hu
  · rw [raw_eq hab h hu.ne,← neg_sub (z p) (a : ℂ),log_minus_below (by simpa using hu),traceValue]
    ring
  · rfl

end Oka.Cartan
