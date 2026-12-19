module

public import ANNS.ChapterIII.LeviScalar
public import ANNS.ChapterIII.MetricJet

/-! # ANNS III.2.113. The shifted square of a plurisubharmonic weight -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Chain

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

open Strict ANNS

open NormalCoordinates Complex
set_option backward.defeqAttrib.useBackward true

def shifted (c t : ℝ) : ℝ := (t + c) ^ 2

theorem shifted_smooth (c : ℝ) : ContDiff ℝ ∞ (shifted c) :=
  (contDiff_id.add contDiff_const).pow 2

theorem shifted_deriv (c : ℝ) : deriv (shifted c) = fun t ↦ 2 * (t+c) := by
  funext t
  simpa only [show shifted c = (fun t : ℝ ↦ t+c)^2 by funext y; rfl, Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
    (((hasDerivAt_id' t).add_const c).pow 2).deriv

theorem shifted_second (c t : ℝ) : deriv (deriv (shifted c)) t = 2 := by
  rw [shifted_deriv]
  simpa only [mul_one] using (((hasDerivAt_id' t).add_const c).const_mul 2).deriv

theorem shifted_pos {c : ℝ} (hc : 0 ≤ f x + c)
    (hf : ContDiffAt ℝ 2 f x) (hp : (matrix f x).PosSemidef) :
    (matrix (shifted c ∘ f) x).PosSemidef := by
  rw [scalar_matrix hf ((shifted_smooth c).contDiffAt.of_le (by simp)),
    shifted_second,shifted_deriv]
  exact (hp.smul (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc)).add
    ((rankOne_nonneg f x).smul (by norm_num : (0:ℝ) ≤ 2))

theorem del_bound (hf : DifferentiableAt ℝ f x) (v : H n) :
    (fderiv ℝ f x v) ^ 2 ≤ 4 * (del f x v * conj (del f x v)).re := by
  have he : (del f x v).re = fderiv ℝ f x v / 2 := by
    rw [partial_eq hf]
    simp [Complex.div_ofNat_re]
  rw [mul_conj,normSq_apply,ofReal_re,he]
  nlinarith [sq_nonneg (del f x v).im]

theorem shifted_bound {c : ℝ} (hc : 0 ≤ f x + c)
    (hf : ContDiffAt ℝ 2 f x) (hp : (matrix f x).PosSemidef)
    {A : Mat n} (hA : A.PosSemidef) (v : H n) :
    (fderiv ℝ f x v) ^ 2 ≤ OneOne.g (A + matrix (shifted c ∘ f) x) v v := by
  have hu : 0 ≤ (h A v v).re := (Complex.nonneg_iff.mp (h_semidef hA v)).1
  have hv : 0 ≤ (form f x v v).re := by
    rw [Hypersurface.form,levi_matrix (smooth_lift hf)]
    exact (Complex.nonneg_iff.mp (h_semidef hp v)).1
  have ht := (shifted_smooth c).contDiffAt (x := f x) |>.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
  rw [g_eq,h_matrix,Matrix.add_mulVec,dotProduct_add,← h_matrix,← h_matrix,
    Complex.add_re,← levi_matrix (smooth_lift (ht.comp x hf))]
  change _ ≤ 2 * ((h A v v).re + (Hypersurface.form (shifted c ∘ f) x v v).re)
  rw [chain_scalar hf ht,shifted_second,shifted_deriv,Complex.add_re,Complex.smul_re,
    Complex.smul_re,smul_eq_mul,smul_eq_mul]
  linarith only [hu,mul_nonneg hc hv,del_bound (hf.differentiableAt (by norm_num)) v]

end ANNS.ChapterIII.Plurisubharmonic.Chain
