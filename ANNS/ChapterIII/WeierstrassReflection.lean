module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic

/-! # ANNS III.2.55. Reflection in the last coordinate

One disk works for all parameters near the origin. The identity theorem
is applied separately in each fiber, with no analytic structure on the
real parameter space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Filter Metric Function
open scoped Topology ComplexConjugate

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

private theorem reflect_disk {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ f z)
    (hreal : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), star (f (t : ℂ)) = f (t : ℂ)) :
    ∀ z ∈ ball (0 : ℂ) r, f (star z) = star (f z) := by
  have hc {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : conj z ∈ ball (0 : ℂ) r := by
    simpa only [mem_ball,dist_zero_right,Complex.norm_conj] using hz
  let g : ℂ → ℂ := conj ∘ f ∘ conj
  have df : DifferentiableOn ℂ f (ball 0 r) := fun z hz => (hf z hz).differentiableWithinAt
  have dg : DifferentiableOn ℂ g (ball 0 r) := fun z hz =>
    (differentiableAt_conj_conj_iff.mpr (hf _ (hc hz))).differentiableWithinAt
  have freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = f z := by
    by_contra h
    have hb := eventually_nhdsWithin_iff.mp (not_frequently.mp h)
    have ht : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto (0 : ℝ)
    have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,htp,he,hn'⟩ := (hn.and ((hreal.and (ht.eventually hb)).filter_mono
      nhdsWithin_le_nhds)).exists
    apply hn' (show (t : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr htp.ne')
    simp only [g, comp_apply, Complex.conj_ofReal]
    exact he
  have heq := (dg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (df.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hr) freq
  intro z hz
  have e := heq (hc hz)
  simp only [g, comp_apply, starRingEnd_self_apply] at e
  exact e.symm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Y : Type} [TopologicalSpace Y] [Zero Y] {e : Y → V} {F : V × ℂ → ℂ}

/-- Reality on the real axis gives conjugation symmetry on a product neighborhood. -/
theorem reflect_eq (he : ContinuousAt e 0) (he0 : e 0 = 0) (hf : AnalyticAt ℂ F 0)
    (hr : ∀ᶠ p in 𝓝 (0 : Y × ℝ), star (F (e p.1,(p.2 : ℂ))) = F (e p.1,(p.2 : ℂ))) :
    ∀ᶠ q in 𝓝 (0 : Y × ℂ), F (e q.1,star q.2) = star (F (e q.1,q.2)) := by
  obtain ⟨U,hU,D,hD,hUD⟩ := mem_nhds_prod_iff.mp hf.eventually_analyticAt
  obtain ⟨W,hW,I,hI,hWI⟩ := mem_nhds_prod_iff.mp hr
  obtain ⟨r,hpos,hball⟩ := Metric.mem_nhds_iff.mp hD
  have hu : e ⁻¹' U ∈ 𝓝 (0 : Y) := he.preimage_mem_nhds (by rw [he0]; exact hU)
  apply mem_nhds_prod_iff.mpr
  refine ⟨_, inter_mem hu hW, _, ball_mem_nhds _ hpos, ?_⟩
  rintro ⟨y,z⟩ ⟨⟨hy,hw⟩,hz⟩
  refine reflect_disk (f := fun w => F (e y,w)) hpos ?_ ?_ z hz
  · intro w hw'
    have h : AnalyticAt ℂ F (e y,w) := hUD ⟨hy,hball hw'⟩
    have m : DifferentiableAt ℂ (fun t : ℂ => (e y,t)) w :=
      (differentiableAt_const _).prodMk differentiableAt_id
    exact h.differentiableAt.comp w m
  · filter_upwards [hI] with t ht
    exact hWI (show (y,t) ∈ W ×ˢ I from ⟨hw,ht⟩)

/-- In particular the zero set is invariant under conjugating the last coordinate. -/
theorem reflect_zero (he : ContinuousAt e 0) (he0 : e 0 = 0) (hf : AnalyticAt ℂ F 0)
    (hr : ∀ᶠ p in 𝓝 (0 : Y × ℝ), star (F (e p.1,(p.2 : ℂ))) = F (e p.1,(p.2 : ℂ))) :
    ∀ᶠ q in 𝓝 (0 : Y × ℂ), F (e q.1,q.2) = 0 → F (e q.1,star q.2) = 0 := by
  filter_upwards [reflect_eq he he0 hf hr] with q hq h
  rw [hq,h,star_zero]

end ANNS.ChapterIII.Triangulations.WeierstrassLift
