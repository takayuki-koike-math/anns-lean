module

public import ANNS.ChapterIII.ChartCurrentMatching
public import ANNS.ChapterIII.WeakComparison
public import ANNS.ChapterIII.MeanRigidity

/-! # ANNS III.2.100. Recovering all coefficient currents from nonnegative real scalar test functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}

theorem equal_functionals {L L' : Test Ω →ₗ[ℂ] ℂ}
    (he : ∀ ψ : RTest Ω,(∀ z,0 ≤ ψ z) → L (complexify Ω ψ) = L' (complexify Ω ψ)) :
    L = L' := by
  have h (ψ : RTest Ω) : L (complexify Ω ψ) = L' (complexify Ω ψ) := by
    obtain ⟨χ,hχ,hh⟩ := majorant (inclusion Ω ψ)
    have h₀ := he (χ+ψ) ((nonneg_inclusion _).mp (by rwa [map_add]))
    rw [map_add,map_add,map_add,he χ hχ] at h₀
    exact add_left_cancel h₀
  refine LinearMap.ext fun φ ↦ ?_
  rw [← expand φ,map_add,map_add,map_smul,map_smul,h,h]

theorem equal_matrix {A B : Matrix11 Ω}
    (he : ∀ (v : H n) (ψ : RTest Ω),(∀ z,0 ≤ ψ z) →
      value (matrixOf A (complexify Ω ψ)) v = value (matrixOf B (complexify Ω ψ)) v) :
    A = B := by
  apply projection_separates
  intro β φ
  have h : directionalTest A (dir β) = directionalTest B (dir β) :=
    equal_functionals (he (dir β))
  exact LinearMap.congr_fun h φ

theorem matrix_inj {A B : Matrix11 Ω} :
    matrixCurrent singleRow A = matrixCurrent singleRow B ↔ A = B := by
  refine ⟨fun he ↦ ?_,fun h ↦ h ▸ rfl⟩
  apply projection_separates
  intro β φ
  obtain ⟨b⟩ := projection_exists β
  have hh := congrArg (fun S ↦ rowAction β S φ) he
  rw [rowAction_matrix β b,rowAction_matrix β b] at hh
  have hp := ComplexGeometry.AnalyticGeometry.Integration.Lelong.factor_pos β
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hp.ne')) hh

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
