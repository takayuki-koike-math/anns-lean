module

public import ANNSUedaBridge.WideBand

/-! # ANNS III.3.11. A bound on a fundamental domain and the zeroth Fourier coefficient. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}

theorem Wide.signal (a : Wide V F θ r) : ∃ M, Signal (motion F θ) r M := by
  let S := closedBall (0:ℂ) (1+r) ∩ band r
  have c : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le Complex.continuous_im.abs continuous_const)
  obtain ⟨M,b⟩ := c.exists_bound_of_continuousOn
    (a.hol_motion.continuousOn.mono inter_subset_right)
  refine ⟨M,a.pos,a.hol_motion,fun _ => a.period,?_⟩
  intro z hz
  rw [← a.translate hz (-⌊z.re⌋)]
  apply b
  constructor
  · rw [mem_closedBall_zero_iff]
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [Int.cast_neg,← sub_eq_add_neg,sub_re,intCast_re,sub_im,intCast_im,sub_zero]
    change |Int.fract z.re| + |z.im| ≤ 1+r
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact add_le_add (Int.fract_lt_one _).le hz
  simpa using shifted hz ((-⌊z.re⌋:ℤ):ℝ)

theorem Signal.horizontal (h : Signal F r M) (hy : |y| ≤ r) :
    Continuous (fun x : ℝ => F (x+y*I)) := by
  apply continuous_iff_continuousAt.mpr
  exact fun x => (h.analytic _ (line_mem hy x)).continuousAt.comp
    (f := fun v : ℝ => (v:ℂ)+y*I) (by fun_prop)

theorem Signal.average (h : Signal F r M) (hy : |y| ≤ r) :
    (∫ x in (0:ℝ)..1, F (x+y*I)) = coeff F 0 := by
  simpa only [modeAt,neg_zero,wv_zero,one_mul] using (h.line 0 hy).symm

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
