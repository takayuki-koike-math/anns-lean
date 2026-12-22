module

public import ANNS.ChapterI.RegularizedMax
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Convex.Deriv

/-! # ANNS III.2.113, 135. A flat convex ramp from the kernel of I.4.9. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open ANNS.RegularizedMax Set Function Filter Topology
open scoped ContDiff Topology Classical

/-- Smooth unit-cost cutoff. Its flat part allows exact deletion of small entries. -/
def rampKernel : Kernel (1/4) := standardProfile.toKernel (by norm_num)

def ramp (t : ℝ) : ℝ := rampKernel.regularized (t-1, 0)

theorem ramp_contDiff : ContDiff ℝ ∞ ramp :=
  rampKernel.contDiff_regularized.comp (f := fun t : ℝ => (t-1, (0 : ℝ))) (by fun_prop)

theorem ramp_mono : Monotone ramp :=
  fun _ _ h => rampKernel.monotone_regularized ⟨sub_le_sub_right h _, le_rfl⟩

theorem ramp_nn (t : ℝ) : 0 ≤ ramp t :=
  le_trans (le_max_right _ _) (rampKernel.max_le_regularized (t-1, 0))

theorem ramp_zero {t : ℝ} (ht : t ≤ 0) : ramp t = 0 :=
  rampKernel.regularized_eq_snd (s := (t-1, 0)) (by dsimp; linarith)

theorem ramp_two : ramp 2 = 1 := by
  unfold ramp
  rw [rampKernel.regularized_eq_fst (by dsimp; norm_num)]
  norm_num

theorem ramp_convex : ConvexOn ℝ univ ramp := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have he : ((a • x + b • y) - 1, (0 : ℝ)) =
      a • (x-1, (0 : ℝ)) + b • (y-1, (0 : ℝ)) := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] <;> linarith
  unfold ramp
  rw [he]
  exact rampKernel.convexOn_regularized.2 (mem_univ _) (mem_univ _) ha hb hab

theorem ramp_pos_arg {t : ℝ} (ht : 0 < ramp t) : 0 < t :=
  lt_of_not_ge fun h => ht.ne' (ramp_zero h)

theorem ramp_deriv_pos {t : ℝ} (ht : 0 < ramp t) : 0 < deriv ramp t := by
  have hp := ramp_pos_arg ht
  refine lt_of_lt_of_le ?_ (ramp_convex.slope_le_deriv (mem_univ _) (mem_univ _) hp
    (ramp_contDiff.differentiable (by simp) _))
  simpa only [slope_def_field, sub_zero, ramp_zero (le_refl (0 : ℝ))] using div_pos ht hp

theorem ramp_lt {x y : ℝ} (h : x < y) (hy : 0 < ramp y) : ramp x < ramp y := by
  have h0 := ramp_pos_arg hy
  by_cases hx : x ≤ 0
  · rwa [ramp_zero hx]
  have hl := lt_of_not_ge hx
  have hxy : x / y + ((y-x)/y) = 1 := by
    rw [← add_div, show x + (y-x) = y by ring, div_self h0.ne']
  have hc := ramp_convex.2 (mem_univ y) (mem_univ 0)
    (div_nonneg hl.le h0.le) (div_nonneg (sub_nonneg.mpr h.le) h0.le) hxy
  simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ h0.ne',
    ramp_zero (le_refl (0 : ℝ))] at hc
  exact lt_of_le_of_lt hc (mul_lt_of_lt_one_left hy ((div_lt_one h0).mpr h))

end ANNS.ChapterIII.MetricRegularization

