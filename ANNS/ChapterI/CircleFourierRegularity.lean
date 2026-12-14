module

public import ANNS.ChapterI.CircleContinuousFourier
public import ANNS.ChapterI.CircleFourierDerivatives
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Sobolev regularity of the actual Fourier representative on the circle

The sup-norm-convergent Fourier derivatives are the actual iterated
derivatives of the periodic representative. This proves C^l regularity
and the finite C^l norm bound for the Fourier model whenever l < k.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Function Filter Topology MeasureTheory
open scoped lp ContDiff Classical

namespace ANNS.CircleSobolev

local instance regularity_period_pos : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def thetaDerivative {k m : ℕ} (hmk : m < k) (u : Space k) (x : ℝ) : ℂ :=
  continuousDerivative hmk u (x : AddCircle (2*Real.pi))

theorem thetaDerivative_continuous {k m : ℕ} (hmk : m < k) (u : Space k) :
    Continuous (thetaDerivative hmk u) := by unfold thetaDerivative; fun_prop

theorem thetaDerivative_periodic {k m : ℕ} (hmk : m < k) (u : Space k) :
    Periodic (thetaDerivative hmk u) (2*Real.pi) := by
  intro x
  simp [thetaDerivative]

theorem thetaDerivative_hasDeriv {k m : ℕ} (hmk : m+1 < k) (u : Space k) (x : ℝ) :
    HasDerivAt (thetaDerivative (Nat.lt_of_succ_lt hmk) u) (thetaDerivative hmk u x) x := by
  let a : ℕ → ℤ → ℂ := fun q n ↦ ((n : ℂ)*Complex.I)^q*coefficient k u n
  have ht (n : ℤ) (y : ℝ) :
      HasDerivAt (fun z : ℝ ↦ a m n*fourier n (z : AddCircle (2*Real.pi)))
        (a (m+1) n*fourier n (y : AddCircle (2*Real.pi))) y := by
    convert (hasDerivAt_fourier (2*Real.pi) n y).const_mul (a m n) using 1
    simp only [a,pow_succ,Complex.ofReal_mul,Complex.ofReal_ofNat]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hb (n : ℤ) (y : ℝ) : ‖a (m+1) n*fourier n (y : AddCircle (2*Real.pi))‖ ≤ ‖a (m+1) n‖ := by
    simp only [norm_mul,fourier_apply,Circle.norm_coe,mul_one,le_refl]
  have h0 : Summable (fun n : ℤ ↦ a m n*fourier n ((0 : ℝ) : AddCircle (2*Real.pi))) :=
    (continuousDerivative_hasSum_apply (Nat.lt_of_succ_lt hmk) u 0).summable
  have h := hasDerivAt_tsum (derivativeCoefficients_summable_norm hmk u) ht hb h0 x
  convert h using 1
  · funext y
    exact (continuousDerivative_hasSum_apply (Nat.lt_of_succ_lt hmk) u (y : AddCircle (2*Real.pi))).tsum_eq.symm
  · exact (continuousDerivative_hasSum_apply hmk u (x : AddCircle (2*Real.pi))).tsum_eq.symm

theorem thetaRepresentative_iteratedDeriv {k : ℕ} (hk : 0 < k) (u : Space k)
    (m : ℕ) (hmk : m < k) :
    iteratedDeriv m (thetaDerivative hk u)=thetaDerivative hmk u := by
  induction m with
  | zero => simp only [iteratedDeriv_zero]
  | succ m ih =>
      rw [iteratedDeriv_succ,ih (Nat.lt_of_succ_lt hmk)]
      funext x
      exact (thetaDerivative_hasDeriv hmk u x).deriv

theorem thetaRepresentative_contDiff {k l : ℕ} (hlk : l < k) (u : Space k) :
    ContDiff ℝ l (thetaDerivative (Nat.zero_le l |>.trans_lt hlk) u) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  constructor
  · intro m hm
    rw [thetaRepresentative_iteratedDeriv _ u m (hm.trans_lt hlk)]
    exact thetaDerivative_continuous _ u
  · intro m hm
    rw [thetaRepresentative_iteratedDeriv _ u m (hm.trans hlk)]
    exact fun x ↦ (thetaDerivative_hasDeriv (Nat.succ_le_of_lt hm |>.trans_lt hlk) u x).differentiableAt

theorem circle_embedding_bound {k l : ℕ} (hlk : l < k) :
    ∃ c : ℝ,0 < c ∧ ∀ u : Space k,
      (∑ m : Fin (l+1),‖continuousDerivative (Nat.le_of_lt_succ m.isLt |>.trans_lt hlk) u‖) ≤ c*‖u‖ := by
  let c : ℝ := ∑ m : Fin (l+1),‖continuousDerivative (Nat.le_of_lt_succ m.isLt |>.trans_lt hlk)‖
  have hc : 0 ≤ c := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  refine ⟨c+1,by positivity,fun u ↦ ?_⟩
  calc
    _ ≤ ∑ m : Fin (l+1),‖continuousDerivative (Nat.le_of_lt_succ m.isLt |>.trans_lt hlk)‖*‖u‖ :=
      Finset.sum_le_sum (fun m _ ↦ continuousDerivative_norm_le _ u)
    _ = c*‖u‖ := by rw [Finset.sum_mul]
    _ ≤ (c+1)*‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end ANNS.CircleSobolev
