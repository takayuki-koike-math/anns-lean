module

public import ANNS.ChapterIII.LeviScalar
public import ANNS.ChapterIII.ClosedMetric

/-! # ANNS III.2.113. Symmetry of the first jet of the Levi matrix -/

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

theorem db_smooth {F : H n → ℂ} (hf : ContDiffAt ℝ ∞ F x) (v : H n) :
    ContDiffAt ℝ ∞ (fun y ↦ Db F y v) x := by
  have hd (w : H n) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := w))
  exact ((hd v).add (contDiffAt_const.mul (hd (I • v)))).div_const _

theorem hessian_smooth (hf : ContDiffAt ℝ ∞ f x) : Smooth (matrix f) x := by
  intro i j
  have hg := db_smooth (smooth_lift hf) (e j)
  have hd (w : H n) := (hg.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := w))
  exact ((hd (e i)).sub (contDiffAt_const.mul (hd (I • e i)))).div_const _

theorem dd_symm {F : H n → ℂ} (hf : ContDiffAt ℝ 2 F x) (u v : H n) :
    D (fun y ↦ D F y v) x u = D (fun y ↦ D F y u) x v := by
  conv_lhs => rw [D]
  conv_rhs => rw [D]
  simp only [fderiv_D hf]
  rw [second_symm hf u v,second_symm hf u (I • v),second_symm hf (I • u) v,
    second_symm hf (I • u) (I • v)]
  ring

theorem hessian_symmetric (hf : ContDiffAt ℝ ∞ f x) : SymmetricJet (matrix f) x := by
  have hl (u v : H n) :
      (fun z ↦ h (matrix f z) u v) =ᶠ[𝓝 x] fun z ↦ levi (lift f) z u v := by
    filter_upwards [((smooth_lift hf).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually
      (by simp)] with z hz using (levi_matrix hz _ _).symm
  intro u v w
  rw [← D_h (hessian_smooth hf),← D_h (hessian_smooth hf),D_congr (hl v w),D_congr (hl u w)]
  exact dd_symm ((db_smooth (smooth_lift hf) w).of_le (by simp)) u v

end ANNS.ChapterIII.Plurisubharmonic.Chain
