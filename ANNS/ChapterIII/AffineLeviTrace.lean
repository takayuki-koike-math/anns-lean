module

public import ANNS.ChapterIII.SubharmonicLaplacian
public import ANNS.ChapterIII.QuadraticModel
public import ANNS.ChapterIII.OnePositive

/-! # ANNS III.2.81. Second derivatives along a complex affine line and the Levi pairing, with mathlib's sign. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open InnerProductSpace ComplexTangent Levi Hypersurface Jet
open scoped Laplacian ComplexOrder ComplexConjugate

variable {n m : ℕ} {U : Set (H n)} {V : Set (H m)} {f : H n → ℝ} {a v x : H n} {z : ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def direction (v : E) : ℂ →L[ℝ] E :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ

theorem line_deriv (x v : E) (z : ℂ) :
    HasFDerivAt (line x v) (direction v) z := (direction v).hasFDerivAt.const_add x

theorem line_real (x v : E) (z : ℂ) : ContDiffAt ℝ 2 (line x v) z :=
  contDiffAt_const.add (direction v).contDiff.contDiffAt

theorem second_line (x v : E) (z w : ℂ) : sndD (line x v) z w w = 0 := by
  have he : fderiv ℝ (line x v) = fun _ ↦ direction v := funext fun y ↦ (line_deriv x v y).fderiv
  simp [sndD,he]

theorem second_restriction {x v : E} {g : E → ℝ} (hg : ContDiffAt ℝ 2 g (line x v z)) (w : ℂ) :
    sndD (g ∘ line x v) z w w = sndD g (line x v z) (w • v) (w • v) := by
  rw [sndD_comp hg (line_real _ _ _) w w,second_line,map_zero,zero_add,(line_deriv x v z).fderiv]
  rfl

theorem lap_line {x v : E} {g : E → ℝ} (hg : ContDiffAt ℝ 2 g (line x v z)) :
    Δ (g ∘ line x v) z = sndD g (line x v z) v v +
      sndD g (line x v z) (Complex.I • v) (Complex.I • v) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  change sndD _ _ 1 1 + sndD _ _ Complex.I Complex.I = _
  rw [second_restriction hg,second_restriction hg,one_smul]

theorem line_hessian (hf : ContDiffAt ℝ 2 f (line a v z)) :
    (↑(Δ (f ∘ line a v) z / 4) : ℂ) = OneOne.h (hessian (lift f) (line a v z)) v v := by
  rw [← levi_matrix (smooth_lift hf),lap_line hf]
  exact (form_real_diag hf v).symm

theorem positive_line (hf : ContDiffAt ℝ 2 f (line a v z)) :
    0 ≤ Δ (f ∘ line a v) z ↔ 0 ≤ OneOne.h (hessian (lift f) (line a v z)) v v := by
  rw [← line_hessian hf,Complex.zero_le_real,le_div_iff₀ (by norm_num),zero_mul]

end ANNS.ChapterIII.Plurisubharmonic
