module

public import ANNS.ChapterIII.SmoothComplexHessian
public import ANNS.ChapterIII.PshHessian

/-! # ANNS III.2.113. The Levi contribution to a real closed fundamental form -/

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

theorem hessian_closed (hf : ContDiffAt ℝ ∞ f x) :
    extDeriv (NormalCoordinates.form (matrix f)) x = 0 := by
  have hr : RealNear (matrix f) x := by
    filter_upwards [(hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)]
      with y hy using hermitian hy
  exact (closed_iff_symmetric (hessian_smooth hf) hr).mpr (hessian_symmetric hf)

theorem form_add_matrix (a b : H n → Mat n) :
    NormalCoordinates.form (a + b) = NormalCoordinates.form a + NormalCoordinates.form b := by
  funext z
  simp only [NormalCoordinates.form,Pi.add_apply,Matrix.add_apply,add_smul,
    mul_add,Finset.sum_add_distrib]

theorem add_hessian_closed (hf : ContDiffAt ℝ ∞ f x) {a : H n → Mat n} (ha : Smooth a x)
    (hx : extDeriv (NormalCoordinates.form a) x = 0) :
    extDeriv (NormalCoordinates.form (a + matrix f)) x = 0 := by
  rw [form_add_matrix,extDeriv_add (form_deriv ha) (form_deriv (hessian_smooth hf)),
    hx,hessian_closed hf,zero_add]

end ANNS.ChapterIII.Plurisubharmonic.Chain
