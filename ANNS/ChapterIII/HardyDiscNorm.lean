module

public import ANNS.ChapterIII.HardyDividePower

/-! # ANNS III.1.24. The supremum of the square sum on a disc -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open Oka.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K U : Set E} {r ρ : ℝ} {f g : E × W Unit → ℂ}

theorem remark_1_24 [CompactSpace ↥(closure U)] (hU : U.Nonempty) (hr : 0 < r)
    (hf : RegularOn (closure U) r f) :
    ‖ofAnalytic hr hf‖^2 = 2 * Real.pi * r *
      ⨆ z : U, ∑' k : ℕ, ‖taylor (fun w ↦ f (z.val,w)) k‖^2 * r^(2*k) := by
  let _ := hU.to_subtype
  rw [formula_113 hr hU hf,Real.iSup_pow (fun _ ↦ Real.sqrt_nonneg _) 2,
    Real.mul_iSup_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * r)]
  apply iSup_congr
  intro z
  rw [Real.sq_sqrt (energy_nonneg hr.le _)]
  exact taylor_energy hr (slice_regular hf (subset_closure z.property))

theorem hasSum_tail (hr : 0 ≤ r) {g : W Unit → ℂ} (n : ℕ)
    (hg : AnalyticOnNhd ℂ (divided g n) (closedBall 0 r)) {v : W Unit} (hv : ‖v‖ ≤ r) :
    HasSum (fun k ↦ taylor g (k+n) * (line.symm v)^k) (divided g n v) := by
  simpa only [taylor_divided] using taylor_hasSum hr hg hv

theorem norm_power_sphere (hr : 0 ≤ r) (n : ℕ) (w : S Unit) :
    ‖(line.symm (r • w.val)) ^ n‖ = r^n := by
  rw [norm_pow,LinearIsometryEquiv.norm_map,norm_smul,sphere_norm,mul_one,Real.norm_eq_abs,
    abs_of_nonneg hr]

end ANNS.ChapterIII.Hardy
