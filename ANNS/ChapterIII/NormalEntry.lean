module

public import ANNS.ChapterIII.TangentialEntries

/-! # ANNS III.2.101. The remaining normal second derivative is π times ordinary coordinate area on the axis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace Axes

open PotentialCurrent Poles Hypersurface
open scoped Laplacian
variable {i j : Fin 2}

open OneOne Plurisubharmonic.Representation

open Jet Levi OneVariable.Radial InnerProductSpace

theorem mixed_diagonal (i : Fin 2) (φ : Test plane) :
    contractTest (e i) φ = mixedTest i i φ := by
  simp [contractTest,e,Pi.single_apply]

theorem fiber_laplacian (i j : Fin 2) (s : ℂ) (φ : Test plane) (t : ℂ) :
    Δ (φ ∘ fiber i j s) t = 4 * mixedTest i i φ (fiber i j s t) := by
  have hf : ContDiffAt ℝ 2 (⇑φ) (fiber i j s t) := φ.contDiff.contDiffAt.of_le (by simp)
  rw [← mixed_diagonal,contractTest_apply,← levi_matrix hf,levi_diag hf,fiber,
    laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  change sndD _ _ 1 1 + sndD _ _ Complex.I Complex.I = _
  rw [Lelong.complex_second_line,Lelong.complex_second_line,one_smul]
  ring

theorem normal_slice (he : i ≠ j) (s : ℂ) (φ : Test plane) :
    (∫ t : ℂ, lift (realValue (logCoord i)) (fiber i j s t) *
      mixedTest i i φ (fiber i j s t)) = (Real.pi : ℂ) * φ (ray j s) := by
  have h := fundamental_solution (φ.contDiff.comp (fiber_smooth i j s)) (fiber_compact he s φ) 0
  rw [Function.comp_apply,fiber_zero,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_assoc] at h
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  rw [← h,← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall ?_)
  intro t
  rw [Complex.real_smul,fiber_laplacian,mul_left_comm]
  change (realValue (logCoord i) (fiber i j s t) : ℂ) * _ = _
  rw [log_real,fiber_fst he]
  simp [logDist,sqr]

theorem normal_entry (he : i ≠ j) (φ : Test plane) :
    entries (distribution i) i i φ = (Real.pi : ℂ) * ∫ s : ℂ, φ (ray j s) := by
  rw [transpose_pair,distribution,regular_apply _ (distribution_weight i),
    fubini he (regular_integrable _ (distribution_weight i) (mixedTest i i φ)),
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (fun s ↦ normal_slice he s φ))

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
