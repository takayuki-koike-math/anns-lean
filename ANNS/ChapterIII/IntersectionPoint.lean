module

public import ANNS.ChapterIII.AxisProduct

/-! # ANNS III.2.101. The top coefficient is the compactly supported probability measure at the origin -/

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

open MeasureCoefficients

def pointMass : Measure (H 2) := Measure.dirac 0

instance : IsProbabilityMeasure pointMass := by unfold pointMass; infer_instance

def atOrigin : Current plane := regular pointMass plane (fun _ ↦ 1)

def point : Field (Current plane) 2 := atOrigin ⊗ₜ[ℂ] Bidegree.volume 2

theorem atOrigin_apply (φ : Test plane) : atOrigin φ = φ 0 := by
  have hl : LocallyIntegrableOn (fun _ : H 2 ↦ (1 : ℂ)) plane pointMass :=
    continuous_const.continuousOn.locallyIntegrableOn plane.isOpen.measurableSet
  rw [atOrigin,regular_apply pointMass hl,pointMass,integral_dirac,one_mul]

theorem coefficient_product (j : Fin 2) :
    component (M := Current plane) (density 2) (product j) = atOrigin := by
  apply ContinuousLinearMap.ext
  intro φ
  have h := action_product j φ
  conv_lhs at h => rw [← top_recover (product_type j)]
  rw [action_pure,topTest_pure,mul_one,density_volume,one_smul] at h
  exact h.trans (atOrigin_apply _).symm

theorem intersection (j : Fin 2) : product j = point := by
  conv_lhs => rw [← top_recover (product_type j),coefficient_product]
  rfl

theorem opposite (i j : Fin 2) : product i = product j :=
  (intersection i).trans (intersection j).symm

theorem support : pointMass.support = {0} := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_singleton
    simp [pointMass]
  refine singleton_subset_iff.mpr ((Measure.mem_support_iff_forall _).mpr ?_)
  intro U hu
  rw [pointMass,Measure.dirac_apply_of_mem (mem_of_mem_nhds hu)]
  exact zero_lt_one

theorem compact : IsCompact pointMass.support := support.symm ▸ isCompact_singleton
theorem mass : pointMass univ = 1 := Measure.dirac_apply_of_mem (mem_univ _)

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
