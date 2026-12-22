module

public import ANNSUedaBridge.HardyPowers

/-! # ANNS III.3.13. Analytic substitution of scalar functions near the zero series. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℂ → ℂ} {p : Schroeder.Series}

def replacement (hs : 0 < s) (p : Schroeder.Series) : FormalMultilinearSeries ℂ H H :=
  fun n => p.coeff n • powers hs n

theorem radius (hs : 0 < s) (hp : 0 < p.radius) :
    0 < (replacement hs p).radius := by
  obtain ⟨C,M,hC,hM,v⟩ := p.le_mul_pow_of_radius_pos hp
  let L := ‖mul hs‖+1
  have hL : 0 < L := by unfold L; positivity
  let r : NNReal := ⟨(M*L)⁻¹,by positivity⟩
  have hr : 0 < r := show 0 < (M*L)⁻¹ by positivity
  refine lt_of_lt_of_le (ENNReal.coe_pos.mpr hr)
    ((replacement hs p).le_radius_of_bound (C*‖powers hs 0‖) ?_)
  intro n
  have he : expansion p.coeff = p := coefficient_ext fun k => congrFun (expansion_coeff _) k
  have t := v n
  rw [← he,expansion,FormalMultilinearSeries.ofScalars_norm] at t
  have m : ‖mul hs‖ ≤ L := le_add_of_nonneg_right zero_le_one
  rw [replacement,norm_smul]
  calc
    _ ≤ (C*M^n) * (‖powers hs 0‖*L^n) * ((M*L)⁻¹)^n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul t
        ((powers_bound hs n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (norm_nonneg (mul hs)) m n) (norm_nonneg _))) (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by rw [inv_pow,mul_pow]; field_simp

def substitute (hs : 0 < s) (p : Schroeder.Series) : H → H := (replacement hs p).sum

theorem substitute_analytic (hs : 0 < s) (hp : 0 < p.radius) :
    AnalyticAt ℂ (substitute hs p) 0 :=
  ⟨_,((replacement hs p).hasFPowerSeriesOnBall (radius hs hp)).hasFPowerSeriesAt⟩

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
