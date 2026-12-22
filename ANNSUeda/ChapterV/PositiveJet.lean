module

public import ANNSUeda.ChapterV.QuadraticArc

/-! # ANNS V.4.6(ii). Cancellation of the pure holomorphic quadratic term. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Hypersurface ANNS.ChapterIII.Jet
open scoped Laplacian
namespace Arc
variable {F : H 2 → ℝ} {p v w : H 2}

open ANNS.ChapterIII.Plurisubharmonic.Plane
open Complex

theorem real_del (h : ContDiffAt ℝ 2 F p) (v : H 2) :
    (del F p v).re = fderiv ℝ F p v / 2 := by
  rw [partial_eq (h.differentiableAt (by norm_num))]
  simp [div_eq_mul_inv]

theorem first_zero (h : ContDiffAt ℝ 2 F p) (hv : del F p v = 0)
    (w : H 2) (z : ℂ) : fderiv ℝ (F ∘ path p v w) 0 z = 0 := by
  have hd : DifferentiableAt ℝ F (path p v w 0) := by
    rw [path_zero]
    exact h.differentiableAt (by norm_num)
  rw [fderiv_comp _ hd ((path_real p v w).differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply,deriv,path_zero,mul_zero,zero_smul,add_zero]
  have hh := real_del h (z • v)
  rw [map_smul,hv,smul_zero,zero_re] at hh
  linarith

theorem cancel (h : ContDiffAt ℝ 2 F p)
    (hw : 4 * del F p w = -(purePart (B F p) v v)) (z : ℂ) :
    fderiv ℝ F p ((2*z^2) • w) = -((purePart (B F p) (z • v) (z • v)).re) := by
  have he : 2 * del F p ((2*z^2) • w) = -(purePart (B F p) (z • v) (z • v)) := by
    simp only [map_smul,smul_apply,smul_eq_mul]
    linear_combination z^2 * hw
  have hh := congrArg Complex.re he
  rw [neg_re,mul_re,real_del h] at hh
  rw [show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,zero_mul,sub_zero] at hh
  linarith

def trace (F : H 2 → ℝ) (p v : H 2) :=
  B F p v v + B F p (I • v) (I • v)

theorem full_trace (F : H 2 → ℝ) (p v : H 2) (z : ℂ) :
    B F p (z • v) (z • v) + B F p (I • (z • v)) (I • (z • v)) = ‖z‖^2 * trace F p v := by
  let L := Plurisubharmonic.direction v
  have he := quadratic_identity ((B F p).bilinearComp L L) z
  change B F p (z • v) (z • v) + B F p ((I*z) • v) ((I*z) • v) =
    ‖z‖^2 * (B F p ((1:ℂ) • v) ((1:ℂ) • v) + B F p (I • v) (I • v)) at he
  rwa [mul_smul,one_smul] at he

theorem polynomial_formula (h : ContDiffAt ℝ 2 F p) (hv : del F p v = 0)
    (hw : 4 * del F p w = -(purePart (B F p) v v)) (z : ℂ) :
    polynomial (F ∘ path p v w) 0 z = F p + ‖z‖^2 * trace F p v / 4 := by
  unfold polynomial
  rw [Function.comp_apply,path_zero,first_zero h hv]
  change F p + 0 + (2:ℝ)⁻¹ * sndD (F ∘ path p v w) 0 z z = _
  rw [jet h,cancel h hw,purePart_real,← full_trace]
  unfold sndD
  ring

end Arc

end
end ANNS.ChapterV
