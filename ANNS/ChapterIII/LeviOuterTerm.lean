module

public import ANNS.ChapterIII.LeviMultiChain

/-! # ANNS III.2.85. Positivity of the complexified real Hessian and its pullback by the Wirtinger matrix. -/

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

theorem combine_surjective (w : H m) : ∃ a b : R m,combine a b = w := by
  refine ⟨fun i ↦ 2*(w i).re,fun i ↦ -(2*(w i).im),?_⟩
  funext i
  unfold combine
  apply Complex.ext <;> simp

theorem real_hermitian (hq : ContDiffAt ℝ 2 q p) :
    (realMatrix q p).IsHermitian := by
  ext i j : 1
  simp only [Matrix.conjTranspose_apply,real_entry,Complex.star_def,Complex.conj_ofReal]
  exact congrArg Complex.ofReal (hq.isSymmSndFDerivAt (by simp) _ _)

theorem real_quad (hq : ContDiffAt ℝ 2 q p) (a b : R m) :
    h (realMatrix q p) (combine a b) (combine a b) =
      (↑((Convexity.hessian q p a a + Convexity.hessian q p b b) / 4) : ℂ) := by
  have he : sndD q p a b = sndD q p b a := hq.isSymmSndFDerivAt (by simp) a b
  rw [← four_hessian,he,four,sub_self,mul_zero,add_zero]
  push_cast
  rfl

theorem real_nonneg (ho : IsOpen D₀) (hq : ContDiffOn ℝ 2 q D₀) (hc : ConvexOn ℝ D₀ q)
    (hp : p ∈ D₀) : (realMatrix q p).PosSemidef := by
  have hd := hq.contDiffAt (ho.mem_nhds hp)
  have hh := (ChapterI.proposition_4_7_i ho hc.1 hq).mp hc p hp
  apply (lines_iff_posSemidef (real_hermitian hd)).mp
  intro v
  obtain ⟨a,b,rfl⟩ := combine_surjective v
  rw [real_quad hd,Complex.zero_le_real]
  exact div_nonneg (add_nonneg (hh a) (hh b)) (by norm_num)

theorem outer_matrix_nonneg (ho : IsOpen D₀) (hq : ContDiffOn ℝ 2 q D₀)
    (hc : ConvexOn ℝ D₀ q) (hp : G x ∈ D₀) :
    (pull (realMatrix q (G x)) (jac G x)).PosSemidef :=
  (((real_nonneg ho hq hc hp).transpose).conjTranspose_mul_mul_same (jac G x)).transpose

end ANNS.ChapterIII.Plurisubharmonic.Chain
