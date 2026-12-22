module

public import ANNSUedaBridge.PerezSubdiscsChart
public import ANNSUedaBridge.WeldingOutsideChart
public import ANNS.ChapterIII.PerezExteriorComposition

/-! # ANNS III.3.24, (265). Exterior charts of embedded subdiscs -/

@[expose] public section
noncomputable section

open Function Set Metric Filter Bornology
open scoped Topology ContDiff

namespace ANNS.ChapterIII.Dynamics.Perez

variable {η : OpenPartialHomeomorph ℂ ℂ}

open Welding in
/-- An analytic embedding on a neighborhood of a closed disc has a regular
Jordan boundary. Regularity follows by differentiation of the inverse identity. -/
theorem subdisc_jordan (hs : closedBall (0 : ℂ) 1 ⊆ η.source)
    (ha : AnalyticOnNhd ℂ η η.source) (hi : AnalyticOnNhd ℂ η.symm η.target) :
    JordanDisk η := by
  have hs' : inside ⊆ η.source := inside_ball.symm ▸ hs
  have hd : DiffContOnCl ℂ η (ball 0 1) := by
    refine ⟨ha.differentiableOn.mono (ball_subset_closedBall.trans hs),?_⟩
    rw [closure_ball _ one_ne_zero]
    exact ha.continuousOn.mono hs
  have hc (x : ℂ) (hx : x ∈ rim) : ContDiffAt ℝ ∞ (η ∘ plot x) 0 := by
    apply ContDiffAt.comp _ _ (plot_smooth x).contDiffAt
    rw [plot_zero]
    exact (ha x (hs' (rim_in hx))).contDiffAt.restrict_scalars ℝ
  refine ⟨hd,η.injOn.mono hs',η.injOn.mono (fun _ hx => hs' (rim_in hx)),hc,?_⟩
  intro x hx
  have hu : DifferentiableAt ℝ η.symm ((η ∘ plot x) 0) := by
    rw [comp_apply,plot_zero]
    exact (hi _ (η.map_source (hs' (rim_in hx)))).differentiableAt.restrictScalars ℝ
  have he := hu.hasFDerivAt.comp_hasDerivAt 0 ((hc x hx).differentiableAt (by simp)).hasDerivAt
  have h : η.symm ∘ (η ∘ plot x) =ᶠ[𝓝 0] plot x :=
    Eventually.of_forall fun t => η.left_inv (hs' (rim_in (plot_mem hx t)))
  intro hzero
  have hh := (plot_deriv x).unique (he.congr_of_eventuallyEq h.symm)
  exact mul_ne_zero Complex.I_ne_zero (unit_ne hx) (by simpa only [hzero,map_zero] using hh)

/-- Both exterior coordinates preserve infinity. No phase normalization
is imposed on the resulting exterior map. -/
theorem subdisc_exterior (hs : closedBall (0 : ℂ) 1 ⊆ η.source)
    (ha : AnalyticOnNhd ℂ η η.source) (hi : AnalyticOnNhd ℂ η.symm η.target)
    (hz : η 0 = 0) :
    ∃ h, ExteriorHolomorphic (η '' closedBall (0 : ℂ) 1) h := by
  have p := subdisc_jordan hs ha hi
  obtain ⟨F,G,c,b⟩ := p.uniformize hz
  have h₀ := Welding.basin_zero (η : ℂ → ℂ)
  have e : G 0 = 0 := by simpa only [b] using c.left h₀
  have h := Welding.exterior_biholo p hz c.symm e b
  have hu : Tendsto (Welding.reciprocal G) (cocompact ℂ) (cocompact ℂ) :=
    Welding.reciprocal_infinity (c.backward _ (mem_ball_self zero_lt_one)) e c.symm.bijOn.injOn
  have hw : Tendsto F (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [b] using
        (c.forward _ h₀).continuousAt.continuousWithinAt (s := {(0 : ℂ)}ᶜ) |>.tendsto
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (c.source.mem_nhds h₀)] with z hn hmem
    exact fun t => hn (c.bijOn.injOn hmem h₀ ((show F z = 0 from t).trans b.symm))
  have hv : Tendsto (Welding.reciprocal F) (cocompact ℂ) (cocompact ℂ) :=
    Welding.inv_limit.comp (hw.comp Welding.to_zero)
  refine ⟨h.homeo,⟨⟨?_,?_,?_,?_⟩,h.forward,h.backward⟩⟩
  · change Welding.ocean = _
    ext z
    simp only [Welding.ocean,mem_ofPred_eq,mem_compl_iff,mem_closedBall_zero_iff,not_le]
  · change (Welding.filled η)ᶜ = _
    rw [Welding.filled,Welding.inside_ball]
  · rw [Metric.cobounded_eq_cocompact]
    exact hu
  · rw [Metric.cobounded_eq_cocompact]
    exact hv

/-- Exterior uniformization for any strictly smaller closed parameter disc.
No analyticity at the boundary of the full disc is required. -/
theorem subdisc_exterior_of_univalent {φ : ℂ → ℂ} {R r : ℝ}
    (hφ : AnalyticOnNhd ℂ φ (ball 0 R)) (hi : InjOn φ (ball 0 R)) (hz : φ 0 = 0)
    (hp : 0 < r) (hr : r < R) :
    ∃ h, ExteriorHolomorphic (φ '' closedBall (0 : ℂ) r) h := by
  obtain ⟨η,he,hs,hk,ha,hb⟩ := subdisc_chart hφ hi hp hr
  rw [← hk]
  apply subdisc_exterior hs ha hb
  simp only [he,mul_zero,hz]

end ANNS.ChapterIII.Dynamics.Perez
