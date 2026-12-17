module

public import ANNS.ChapterIII.CorrectedChart
public import ANNS.ChapterIII.ModelJet

/-! # ANNS III.1.14. The corrected defining equation has diagonal tangential Hessian -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {m : ℕ} {ρ : H (m+1) → ℝ} {x : H (m+1)} {M : Set (H (m+1))} {r : Fin m → ℝ}

open Jet NormalCoordinates

namespace Adapted

variable (A : Adapted ρ x r)

def equation : Base m × ℝ → ℝ := (ρ ∘ A.chart) ∘ assemble m

theorem equation_zero (h : ρ x = 0) : A.equation 0 = 0 := by
  simp [equation,chart_zero,h]

theorem pull_smooth {k : ℕ∞ω} (hr : ContDiffAt ℝ k ρ x) :
    ContDiffAt ℝ k (ρ ∘ A.chart) 0 :=
  (show ContDiffAt ℝ k ρ (A.chart 0) by rwa [chart_zero]).comp 0 (A.chart_smooth _)

theorem equation_smooth {k : ℕ∞ω} (hr : ContDiffAt ℝ k ρ x) :
    ContDiffAt ℝ k A.equation 0 := by
  apply ContDiffAt.comp _ _ (assemble m).contDiff.contDiffAt
  rw [map_zero]
  exact A.pull_smooth hr

theorem equation_deriv (hr : ContDiffAt ℝ 2 ρ x) (v : Base m × ℝ) :
    fderiv ℝ A.equation 0 v = -v.2 := by
  have hd := hr.differentiableAt (by norm_num)
  have hc := (A.chart_smooth (k := 2) 0).differentiableAt (by norm_num)
  have he := (A.pull_smooth hr).differentiableAt (by norm_num)
  rw [equation,fderiv_comp _ (by rw [map_zero]; exact he) (assemble m).differentiableAt,
    map_zero,fderiv_comp _ (by rw [chart_zero]; exact hd) hc,chart_zero,chart_deriv,
    ContinuousLinearMap.fderiv]
  change fderiv ℝ ρ x (A.L (assemble m v)) = _
  rw [A.derivative_L hd,← height_apply,height_assemble]

theorem equation_second (hr : ContDiffAt ℝ 2 ρ x) (u : Base m) :
    sndD A.equation 0 (u,0) (u,0) = 2 * model r u := by
  have hh : ContDiffAt ℝ 2 (ρ ∘ A.chart) (assemble m 0) := by
    rw [map_zero]; exact A.pull_smooth hr
  have h₁ : ContDiffAt ℝ 2 ρ (A.chart 0) := by rwa [chart_zero]
  have h₂ : assemble m (u,0) = horizontal m u := by simp [assemble_apply]
  rw [equation,sndD_comp hh (assemble m).contDiff.contDiffAt,sndD_linear,map_zero,zero_add,
    map_zero,ContinuousLinearMap.fderiv,h₂,sndD_comp h₁ (A.chart_smooth _),
    A.chart_second hr,A.chart_zero,A.chart_deriv,A.derivative_B (hr.differentiableAt (by norm_num)),
    A.Q_real hr]
  change -(sndD ρ x (A.L (horizontal m u)) (A.L (horizontal m u)) - 2 * model r u) +
    sndD ρ x (A.L (horizontal m u)) (A.L (horizontal m u)) = _
  ring

theorem graph_jet {K : Base m → ℝ} (h : Graph A.equation K)
    (hr : ContDiffAt ℝ 2 ρ x) (hk : ContDiffAt ℝ 2 K 0) :
    (K - model r) 0 = 0 ∧ fderiv ℝ (K - model r) 0 = 0 ∧
      ∀ u, sndD (K - model r) 0 u u = 0 := by
  obtain ⟨h₁,h₂⟩ := h.jet (A.equation_smooth hr) hk (A.equation_deriv hr)
  exact remainder_jet hk h.zero h₁ (fun u ↦ (h₂ u u).trans (A.equation_second hr u))

theorem graph_iff {K : Base m → ℝ} (h : Graph A.equation K) (hr : Defines M 2 ρ x) :
    ∀ᶠ w in 𝓝 0, A.chart w ∈ M ↔ height m w = model r (base m w) + (K-model r) (base m w) := by
  have hc : Tendsto A.chart (𝓝 0) (𝓝 x) := by
    simpa only [A.chart_zero] using (A.chart_smooth (k := 2) 0).continuousAt.tendsto
  let F := (base m).prod (height m)
  have ht : Tendsto F (𝓝 0) (𝓝 0) := (map_zero F) ▸ F.continuous.continuousAt
  filter_upwards [ht.eventually h.iff_near,hc.eventually hr.zeroSet] with w hw hw'
  change A.equation (base m w,height m w) = 0 ↔ height m w = K (base m w) at hw
  simp only [equation,Function.comp_apply,assemble_split] at hw
  rw [hw',hw,Pi.sub_apply,add_sub_cancel]

end Adapted

end ANNS.ChapterIII.Hypersurface
