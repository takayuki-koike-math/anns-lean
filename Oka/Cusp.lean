module

public import Oka.ParamRing

/-! Normalization of y² = x³ in the plane. The parameter t = y/x is weakly holomorphic. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Cusp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Third Second FiniteMap HolGerm

def curve : Set (ℂ × ℂ) := {z | z.2 ^ 2 = z.1 ^ 3}
def part : Set (ℂ × ℂ) := {z | z ∈ curve ∧ z.1 ≠ 0}
def param (t : ℂ) : ℂ × ℂ := (t ^ 2, t ^ 3)
def ratio (z : ℂ × ℂ) := z.2 / z.1

theorem analytic (p : ℂ × ℂ) : AnalyticSetAt curve p := by
  refine ⟨1,fun _ z => z.2 ^ 2 - z.1 ^ 3,
    fun _ => (analyticAt_snd.pow 2).sub (analyticAt_fst.pow 3),?_⟩
  exact Eventually.of_forall fun z =>
    ⟨fun h _ => sub_eq_zero.mpr h, fun h => sub_eq_zero.mp (h 0)⟩

@[simp] theorem param_mem (t : ℂ) : param t ∈ curve := by
  change (t ^ 3) ^ 2 = (t ^ 2) ^ 3
  ring

@[simp] theorem param_zero : param 0 = 0 := by simp [param]

theorem param_analytic (t : ℂ) : AnalyticAt ℂ param t :=
  (analyticAt_id.pow 2).prod (analyticAt_id.pow 3)

@[simp] theorem left (t : ℂ) : ratio (param t) = t := by
  by_cases h : t = 0
  · simp [h,ratio]
  change t ^ 3 / t ^ 2 = t
  field_simp

theorem right {z : ℂ × ℂ} (h : z ∈ curve) : param (ratio z) = z := by
  change z.2 ^ 2 = z.1 ^ 3 at h
  by_cases hz : z.1 = 0
  · have hy : z.2 = 0 := by simpa [hz] using h
    rw [show z = 0 from Prod.ext hz hy]
    simp [ratio]
  have hx : ratio z ^ 2 = z.1 := by
    rw [ratio,div_pow,h]
    field_simp
  exact Prod.ext hx (show ratio z ^ 3 = z.2 by rw [pow_succ,hx,ratio]; field_simp)

theorem tends : Tendsto ratio (𝓝[curve] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ‖z.1‖ < ε ^ 2 :=
    continuousAt_fst.norm.eventually_lt_const (by simpa using pow_pos hε 2)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hm
  have hx : ratio z ^ 2 = z.1 := congrArg Prod.fst (right hm)
  rw [dist_zero_right]
  rw [← hx,norm_pow] at hz
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hz

theorem ratio_analytic {z : ℂ × ℂ} (h : z ∈ part) : AnalyticAt ℂ ratio z :=
  analyticAt_snd.div analyticAt_fst h.2

theorem dense : DensePart part curve 0 := by
  refine ⟨Eventually.of_forall ?_,Eventually.of_forall ?_,?_⟩
  · intro z hz
    exact ⟨hz.1,param ∘ ratio,(param_analytic _).comp (ratio_analytic hz),
      Eventually.of_forall fun _ => ⟨param_mem _,fun h => right h⟩⟩
  · intro z hz hn
    have ht := (param_analytic (ratio z)).continuousAt.tendsto
    rw [right hz] at ht
    have hn' := (ht.eventually hn).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    by_cases h : ratio z = 0
    · rw [h] at hn'
      obtain ⟨t,h1,h2⟩ := (hn'.and self_mem_nhdsWithin).exists
      exact h1 ⟨param_mem t,pow_ne_zero 2 h2⟩
    · exact (ht.eventually hn).self_of_nhds ⟨param_mem _,pow_ne_zero 2 h⟩
  · apply analytic_congr ((analytic 0).cut (f := Prod.fst) analyticAt_fst)
    exact Eventually.of_forall fun z => by simp [part]

theorem parametrization : SmoothParam curve part 0 param ratio id where
  part := dense
  center := param_zero
  hol := param_analytic _
  divisor := analyticAt_id
  nz := by
    intro h
    obtain ⟨t,he,hn⟩ := ((h.filter_mono
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).and self_mem_nhdsWithin).exists
    exact hn he
  forward := Eventually.of_forall fun t ht => ⟨⟨param_mem _,pow_ne_zero 2 ht⟩,left t⟩
  backward := Eventually.of_forall fun z hz =>
    ⟨ratio_analytic hz,fun he => hz.2 (by
      have e := right hz.1
      rw [show ratio z = 0 from he,param_zero] at e
      rw [← e]
      rfl),right hz.1⟩
  small := tends.mono_left (nhdsWithin_mono _ (fun _ h => h.1))

/-- The integral closure is the ring of convergent germs in t. -/
def normalization : Normalization curve 0 ≃+* HolGerm ℂ :=
  parametrization.normalization (analytic 0)

theorem no_regular_parameter (a : LocalRing curve 0) :
    parametrization.pullEquiv (algebraMap (LocalRing curve 0) (WeakLocal curve 0) a) ≠
      ofFun id analyticAt_id := by
  obtain ⟨f,hf,rfl⟩ := residue_surj a
  rw [parametrization.regular_value hf]
  intro he
  have he' : f ∘ param =ᶠ[𝓝 0] id := Germ.coe_eq.mp (congrArg Subtype.val he)
  have hp : HasDerivAt param 0 0 := by
    have h₂ : HasDerivAt (fun t : ℂ => t ^ 2) 0 0 := by
      simpa using! (hasDerivAt_id' (0 : ℂ)).pow 2
    have h₃ : HasDerivAt (fun t : ℂ => t ^ 3) 0 0 := by
      simpa using! (hasDerivAt_id' (0 : ℂ)).pow 3
    exact h₂.prodMk h₃
  have hd := (show AnalyticAt ℂ f (param 0) by rwa [param_zero]).differentiableAt.hasFDerivAt
  have h0 := (hd.comp_hasDerivAt (0 : ℂ) hp).congr_of_eventuallyEq he'.symm
  have h1 := h0.unique (hasDerivAt_id (0 : ℂ))
  simp at h1

theorem not_surjective :
    ¬ Function.Surjective (algebraMap (LocalRing curve 0) (WeakLocal curve 0)) := by
  intro hs
  obtain ⟨a,ha⟩ := hs (parametrization.pullEquiv.symm (ofFun id analyticAt_id))
  exact no_regular_parameter a (by rw [ha,RingEquiv.apply_symm_apply])

theorem singular : (0 : ℂ × ℂ) ∉ smooth curve := by
  intro hp
  apply not_surjective
  intro u
  obtain ⟨f,hf,rfl⟩ := weak_surj u
  obtain ⟨g,hg,he⟩ := hf.reg hp
  exact ⟨residue curve 0 (germAt g 0 hg), (scalar_germ curve hg).trans ((weak_eq _ _).mpr he)⟩

theorem smooth_eq : smooth curve = part := by
  ext z
  constructor
  · intro hz
    refine ⟨hz.1,fun he => ?_⟩
    have e := right hz.1
    rw [show ratio z = 0 by simp [ratio,he],param_zero] at e
    exact singular (e.symm ▸ hz)
  · intro hz
    exact ⟨hz.1,param ∘ ratio,(param_analytic _).comp (ratio_analytic hz),
      Eventually.of_forall fun _ => ⟨param_mem _,fun h => right h⟩⟩

theorem weak_ratio : WeakGerm (smooth curve) 0 ratio := by
  have h := tends.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
  rw [smooth_eq]
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz hs
  exact ⟨⟨ratio,ratio_analytic hs,Eventually.of_forall fun _ _ => rfl⟩,
    le_of_lt (by simpa [Metric.mem_ball] using hz hs.1)⟩

theorem weak_ratio_value :
    parametrization.pullEquiv (weakClass weak_ratio) = ofFun id analyticAt_id :=
  parametrization.pull_compute weak_ratio analyticAt_id
    (Eventually.of_forall fun t _ => (left t).symm)

theorem ratio_not_regular : weakClass weak_ratio ∉
    Set.range (algebraMap (LocalRing curve 0) (WeakLocal curve 0)) := by
  rintro ⟨a,ha⟩
  exact no_regular_parameter a (by rw [ha,weak_ratio_value])

end Oka.Cusp
