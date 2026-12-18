module

public import ANNS.ChapterI.BasicCalculus
public import ANNS.ChapterIII.HardyAnalyticBound

/-! # ANNS III.2.63. Radial integrability in finite dimensions, including the logarithmic boundary -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.WeightedIntegral

open Filter Set Metric MeasureTheory Hardy
open scoped Topology Classical ENat NNReal ENNReal

variable {ι : Type} [Fintype ι] {f g : W ι → ℂ} {r s C a b : ℝ} {k n : ℕ}

theorem rpow_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hr : 0 < r) (a : ℝ) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ a) (ball 0 r) μ ↔ -(Module.finrank ℝ E : ℝ) < a := by
  rw [integrableOn_fun_norm_addHaar μ (f := fun y ↦ y ^ a)]
  let d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have he : EqOn (fun y : ℝ ↦ y ^ (d-1) • y ^ a)
      (fun y ↦ y ^ ((↑(d-1) : ℝ) + a)) (Ioo 0 r) := by
    intro y hy
    dsimp only
    rw [smul_eq_mul,Real.rpow_add hy.1,Real.rpow_natCast]
  rw [integrableOn_congr_fun he measurableSet_Ioo,ANNS.ChapterI.lemma_4_2 hr,Nat.cast_sub hd,Nat.cast_one]
  unfold d
  constructor <;> intro h <;> linarith

theorem complex_power (hr : 0 < r) (a : ℝ) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ a) (ball 0 r) ↔ -2 < a := by
  rw [rpow_ball volume hr,Complex.finrank_real_complex,Nat.cast_ofNat]

end ANNS.ChapterIII.WeightedIntegral
