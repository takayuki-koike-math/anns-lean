module

public import ANNSUedaBridge.SchwarzianArithmetic

/-! # ANNS III.3.13. Solving the linear equation in analytic germs. -/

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

namespace Schwarzian
variable {f g h u v : ℂ → ℂ} {x z μ : ℂ} {n : ℕ}

open Schroeder
variable {p q : Schroeder.Series} {a b : ℕ → ℂ} {c : ℝ}

theorem poly_geometric {r : ℝ} (hr : 0 ≤ r) (ht : r < 1) :
    Summable (fun n : ℕ => ((n:ℝ)+2)^2 * r^n) := by
  have a : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr]
  have b := (summable_pow_mul_geometric_of_norm_lt_one 2 a).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 a).mul_left 4)
  exact (b.add ((summable_geometric_of_norm_lt_one a).mul_left 4)).congr (fun n => by ring)

theorem Gap.convergence (w : Gap μ c) (hp : 0 < p.radius) :
    Schroeder.Converges (divide μ p.coeff) := by
  obtain ⟨C,M,hc,hm,g⟩ := p.le_mul_pow_of_radius_pos hp
  have he : expansion p.coeff = p := coefficient_ext fun n => congrFun (expansion_coeff _) n
  let r := 1/(2*M)
  have hr : 0 < r := by unfold r; positivity
  have h : M*r < 1 := by unfold r; rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; linarith
  refine ⟨r,hr,Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((poly_geometric (by positivity) h).mul_left (C/c))⟩
  have hk := w.pos
  have t := g n
  rw [← he,expansion,FormalMultilinearSeries.ofScalars_norm] at t
  calc
    _ ≤ (‖p.coeff n‖ * ((n:ℝ)+2)^2 / c) * r^n :=
      mul_le_mul_of_nonneg_right (w.divisor _ _) (by positivity)
    _ ≤ (C*M^n * ((n:ℝ)+2)^2 / c) * r^n := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem Gap.surjective (w : Gap μ c) (hv : AnalyticAt ℂ v 0) :
    ∃ u, AnalyticAt ℂ u 0 ∧ D μ u =ᶠ[𝓝 0] v ∧
      ∀ h, AnalyticAt ℂ h 0 → D μ h =ᶠ[𝓝 0] v → h =ᶠ[𝓝 0] u := by
  obtain ⟨q,hq⟩ := hv
  have t := ((expansion _).hasFPowerSeriesOnBall
    (w.convergence hq.radius_pos).radius).hasFPowerSeriesAt
  have e := (D_iff w.no_root t hq).mpr (expansion_coeff _)
  exact ⟨_,t.analyticAt,e,fun h hh r => D_injective w.no_root hh t.analyticAt (r.trans e.symm)⟩

end Schwarzian
end
end ANNS.ChapterIII.Dynamics
