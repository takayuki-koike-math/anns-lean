module

public import ANNS.ChapterIII.FriedrichsCoefficient

/-! # ANNS III.2.107. Uniform commutator estimate before averaging -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory LineDeriv
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace ANNS.ChapterIII.Friedrichs
open L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K : E → ℝ} {ε : ℝ}


namespace Factor

omit [FiniteDimensional ℝ E] in
theorem commute_shift (a : Factor E) (t : E) (g : Lp ℂ 2 μ) :
    ‖shift μ t (a.act g) - a.act (shift μ t g)‖ ≤ (a.lip : ℝ) * ‖t‖ * ‖g‖ := by
  have ht := (measurePreserving_add_left μ (-t)).quasiMeasurePreserving.ae (a.act_ae g)
  rw [← shift_norm μ t g]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (shift μ t (a.act g)) (a.act (shift μ t g)),
    shift_ae μ t (a.act g),a.act_ae (shift μ t g),shift_ae μ t g,ht] with y hs hx hy hz he
  rw [hs,Pi.sub_apply,hx,hy,hz,he,← sub_mul,norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa only [dist_eq_norm,add_sub_cancel_right,norm_neg] using a.lipschitz.dist_le_mul (-t+y) y

omit [FiniteDimensional ℝ E] in
theorem commute_inner (a : Factor E) (t : E) (f g : Lp ℂ 2 μ) :
    ‖⟪f,shift μ t (a.act g)⟫_ℂ - ⟪a.bar.act f,shift μ t g⟫_ℂ‖ ≤
      ‖f‖ * ((a.lip : ℝ) * ‖t‖ * ‖g‖) := by
  rw [adjoint,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (a.commute_shift t g) (norm_nonneg _))

end Factor

end ANNS.ChapterIII.Friedrichs
