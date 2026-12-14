module

public import ANNS.ChapterI.EllipticMeshSymbol

/-! # A low frequency cutoff for the coordinate covector norm
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

def lowWindow (n : ℕ) : ContDiffBump (0 : Chart n) :=
  ⟨1,2,zero_lt_one,one_lt_two⟩

def lowFrequency (y : Euclidean n) : ℂ := lowWindow n (flatten n y)

theorem lowFrequency_smooth : ContDiff ℝ ∞ (lowFrequency (n := n)) :=
  Complex.ofRealCLM.contDiff.comp ((lowWindow n).contDiff.comp (flatten n).contDiff)

theorem lowFrequency_one {y : Euclidean n} (hy : ‖flatten n y‖ ≤ 1) : lowFrequency y = 1 := by
  rw [lowFrequency,(lowWindow n).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right]; exact hy),Complex.ofReal_one]

theorem lowFrequency_zero {y : Euclidean n} (hy : 2 ≤ ‖flatten n y‖) : lowFrequency y = 0 := by
  rw [lowFrequency,(lowWindow n).zero_of_le_dist (by rw [dist_zero_right]; exact hy),
    Complex.ofReal_zero]

theorem lowFrequency_bound (y : Euclidean n) : ‖lowFrequency y‖ ≤ 1 := by
  rw [lowFrequency,Complex.norm_of_nonneg (lowWindow n).nonneg]
  exact (lowWindow n).le_one

theorem highFrequency_bound (y : Euclidean n) : ‖1 - lowFrequency y‖ ≤ 1 := by
  rw [lowFrequency,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr (lowWindow n).le_one)]
  exact sub_le_self _ (lowWindow n).nonneg

theorem angularUnit_ne : angularUnit ≠ 0 := by
  unfold angularUnit
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

theorem frequency_flatten (y : Euclidean n) : frequency (directions n) y = flatten n y := by
  funext i
  rw [frequency,real_inner_comm,direction_inner]
  rfl

theorem derivativeWord_le (w : List (Fin n)) (y : Euclidean n) :
    ‖derivativeWord w y‖ ≤ ‖angularUnit‖ ^ w.length * ‖flatten n y‖ ^ w.length := by
  induction w with
  | nil => simp [derivativeWord]
  | cons i w ih =>
    change ‖angularUnit * (y i : ℂ) * derivativeWord w y‖ ≤ _
    rw [norm_mul,norm_mul,Complex.norm_real,List.length_cons,pow_succ,pow_succ]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (show ‖y i‖ ≤ ‖flatten n y‖ from
      norm_le_pi_norm (flatten n y) i) (norm_nonneg _)) ih (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)

end ANNS.EllipticLocal
