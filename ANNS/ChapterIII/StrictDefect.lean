module

public import ANNS.ChapterIII.StrictPull

/-! # ANNS III.2.87. The defect of composing two ambient lifts gives the missing transverse directions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Strict

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

variable {F : H n → H m} {G : H m → H n}

def defect (F : H n → H m) (G : H m → H n) : H n → H n := id - (G ∘ F)

theorem defect_analytic (hF : AnalyticAt ℂ F x) (hG : AnalyticAt ℂ G (F x)) :
    AnalyticAt ℂ (defect F G) x :=
  analyticAt_id.sub (hG.comp hF)

theorem defect_directions (hF : AnalyticAt ℂ F x) (hG : AnalyticAt ℂ G (F x)) (hv : v ≠ 0) :
    fderiv ℂ F x v ≠ 0 ∨ fderiv ℂ (defect F G) x v ≠ 0 := by
  by_cases h : fderiv ℂ F x v = 0
  · right
    rw [defect,fderiv_sub differentiableAt_id (hG.comp hF).differentiableAt,
      fderiv_id,fderiv_comp x hG.differentiableAt hF.differentiableAt]
    simp [h,hv]
  exact .inl h

theorem h_sum_matrix (A B : Mat n) (v : H n) :
    h (A+B) v v = h A v v + h B v v := by
  simp only [h_matrix,Matrix.add_mulVec,dotProduct_add]

theorem transverse_positive (hF : AnalyticAt ℂ F x) (hG : AnalyticAt ℂ G (F x))
    (he : 0 < ε) :
    (matrix (((ε • square) ∘ F) + square ∘ defect F G) x).PosDef := by
  have hD := defect_analytic hF hG
  have hc : ContDiffAt ℝ 2 (ε • square) (F x) := contDiffAt_const.smul square_c2.contDiffAt
  have h₁ := hc.comp x (hF.contDiffAt.restrict_scalars ℝ)
  have h₂ := square_c2.contDiffAt.comp x (hD.contDiffAt.restrict_scalars ℝ)
  have hε : (matrix (ε • square) (F x)).PosDef := by
    rw [matrix_smul square_c2.contDiffAt]
    exact (square_positive _).smul he
  have hd := square_positive (defect F G x)
  refine (positive_directions (h₁.add h₂)).mpr ?_
  change ∀ w : H n, w ≠ 0 → 0 < h (matrix (((ε • square) ∘ F) + square ∘ defect F G) x) w w
  rw [matrix_add h₁ h₂]
  intro w hw
  rw [h_sum_matrix,matrix,matrix,pull_levi hc hF,pull_levi square_c2.contDiffAt hD]
  rcases defect_directions hF hG hw with h|h
  · exact add_pos_of_pos_of_nonneg (h_positive hε _ h) (h_semidef hd.posSemidef _)
  exact add_pos_of_nonneg_of_pos (h_semidef hε.posSemidef _) (h_positive hd _ h)

end ANNS.ChapterIII.Plurisubharmonic.Strict
