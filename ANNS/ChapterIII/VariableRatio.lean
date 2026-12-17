module

public import ANNS.ChapterIII.VariableRatioMetric

/-! # ANNS III.2.24. Point-dependent proportionality on a Riemann surface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open FubiniStudy
open scoped TensorProduct ComplexConjugate ComplexOrder

variable {A : Atlas X} (h : A.Pure 1)

namespace VariableRatio

theorem factor (z : H 1) (t : ℂ) :
    curvature z = t • form z ↔ t = (Real.exp (radial 1 z) : ℂ) := by
  rw [form_eq,curvature_eq,smul_smul,Real.exp_neg,Complex.ofReal_inv]
  have ht : (Real.exp (radial 1 z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  constructor
  · intro e
    have he : t * (Real.exp (radial 1 z) : ℂ)⁻¹ = 1 :=
      volume_injective 1 (e.symm.trans (one_smul ℂ _).symm)
    rwa [← div_eq_mul_inv,div_eq_one_iff_eq ht] at he
  · rintro rfl
    rw [mul_inv_cancel₀ ht,one_smul]

theorem remark_2_24_nonconstant : ¬ ∃ t : ℂ, ∀ z : H 1, curvature z = t • form z := by
  rintro ⟨t,ht⟩
  have e := ((factor 0 t).mp (ht 0)).symm.trans ((factor 1 t).mp (ht 1))
  have hh := Real.exp_injective (Complex.ofReal_injective e)
  norm_num [radial,sq_one] at hh

end VariableRatio

end Tangent

end ANNS.ChapterIII.ComplexGeometry
