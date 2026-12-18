module

public import ANNS.ChapterIII.LeviFourSums

/-! # ANNS III.2.85. The many-variable chain rule of p.449, including the transpose and conjugate in the last term. -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : H n → E} {χ : E → ℝ}

open ANNS.ChapterIII.Gradient.Complexification

variable {G : H n → R m} {q : R m → ℝ} {p : R m} {D₀ : Set (R m)}

def weighted (q : R m → ℝ) (G : H n → R m) (x : H n) :=
  ∑ i, coeff q (G x) i • matrix (component G i) x

theorem first_four (hg : ContDiffAt ℝ 2 G x) (q : R m → ℝ) (j k : Fin n) :
    four (fderiv ℝ q (G x) (sndD G x (e j) (e k)))
      (fderiv ℝ q (G x) (sndD G x (Complex.I • e j) (Complex.I • e k)))
      (fderiv ℝ q (G x) (sndD G x (e j) (Complex.I • e k)))
      (fderiv ℝ q (G x) (sndD G x (Complex.I • e j) (e k))) =
    weighted q G x j k := by
  simp only [first_sum,four_sum,weighted,Matrix.sum_apply,Matrix.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matrix_entry,mixed (component_c2 hg i),four_mul]
  simp only [component_second hg]

theorem multi_pull (hg : ContDiffAt ℝ 2 G x) (hq : ContDiffAt ℝ 2 q (G x)) :
    matrix (q ∘ G) x = weighted q G x + pull (realMatrix q (G x)) (jac G x) := by
  ext j k : 1
  rw [matrix_entry,mixed (hq.comp x hg),Matrix.add_apply,
    ← h_e (pull (realMatrix q (G x)) (jac G x)),h_pull,jac_col hg,jac_col hg]
  simp only [sndD_comp hq hg]
  rw [four_add,first_four hg,four_hessian]

theorem multi_matrix (hg : ContDiffAt ℝ 2 G x) (hq : ContDiffAt ℝ 2 q (G x)) :
    matrix (q ∘ G) x = (∑ i, coeff q (G x) i • matrix (component G i) x) +
      (jac G x)ᵀ * realMatrix q (G x) * (jac G x).map star := by
  rw [multi_pull hg hq,pull_eq,weighted]

end ANNS.ChapterIII.Plurisubharmonic.Chain
