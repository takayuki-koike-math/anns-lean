module

public import ANNSUeda.Suspension.AnnularProjection

/-! # ANNS IV.7. Connectedness of the two annular pieces in the quotient. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

def band (r R : ℝ) := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}

theorem band_open (r R : ℝ) : IsOpen (band r R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem band_zero {r R : ℝ} (hr : 0 < r) (z : ℂ) (hz : z ∈ band r R) : z ≠ 0 :=
  norm_pos_iff.mp (hr.trans hz.1)

theorem band_connected {r R : ℝ} (hr : 0 < r) (he : r < R) : IsConnected (band r R) := by
  have hR := hr.trans he
  let c := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  let B := {z : ℂ | Real.log r / c < z.im} ∩ {z : ℂ | z.im < Real.log R / c}
  have hb : Convex ℝ B :=
    (convex_halfSpace_gt Complex.imLm.isLinear _).inter (convex_halfSpace_lt Complex.imLm.isLinear _)
  have hl (u : ℂ) : u ∈ B ↔ cyl u ∈ band r R := by
    change Real.log r / c < u.im ∧ u.im < Real.log R / c ↔ r < ‖cyl u‖ ∧ ‖cyl u‖ < R
    rw [div_lt_iff₀ hc,lt_div_iff₀ hc,mul_comm u.im c,cyl_norm]
    exact and_congr (Real.log_lt_iff_lt_exp hr) (Real.lt_log_iff_exp_lt hR)
  have h : cyl '' B = band r R := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (hl u).mp hu
    · intro hz
      have h0 := cyl_log (band_zero hr z hz)
      exact ⟨_,(hl _).mpr (by rwa [h0]),h0⟩
  obtain ⟨t,ht,ht'⟩ := exists_between he
  have ht0 : 0 < t := hr.trans ht
  refine ⟨⟨(t:ℂ),?_⟩,?_⟩
  · simp only [band,mem_ofPred_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    exact ⟨ht,ht'⟩
  · rw [← h]
    exact hb.isPreconnected.image cyl (by unfold cyl; fun_prop)

theorem projected_connected {r R : ℝ} (hr : 0 < r) (he : r < R) :
    IsConnected (S.projection '' band r R) :=
  (band_connected hr he).image S.projection
    (fun z hz => (S.projection_cont (band_zero hr z hz)).continuousWithinAt)

theorem projected_open {r R : ℝ} (hr : 0 < r) : IsOpen (S.projection '' band r R) :=
  S.projection_open (band_open _ _) (band_zero hr)

end Data

end
end ANNS.ChapterIV.Suspension
