module

public import ANNS.ChapterIII.PositiveLine
public import ANNS.ChapterIII.QuotientCurvature
public import ANNS.ChapterIII.QuotientLengthMinimum
public import ANNS.ChapterIII.ProjectivePeriodIntegral

/-! # ANNS III.2.26. The Fubini–Study metric and its Chern curvature in all dimensions -/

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

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

namespace QuotientLine

open scoped Matrix
set_option maxRecDepth 4096

open Bidegree OneOne

theorem isPositive (n : ℕ) : (metric n).IsPositive := by
  apply Presentation.Metric.positive_of_cover
  intro p
  obtain ⟨i,hi⟩ := covers p
  exact ⟨display i,hi,positive i ((display i).e p)⟩

theorem line_normalization (i : Fin 2) (z : H 1) :
    evaluate (display i).domain z (((metric 1).chernReal ⊤).val ⟨display i,le_top⟩) =
      omega i z := by
  exact (normalized_ddc i z).trans ((ddc_curve (display_full i z)).trans (omega_eq i z).symm)

theorem integral_one : LineDegree.integralCurvature (L := LineDegree.hyperplane) (metric 1) = 1 :=
  LineDegree.integralCurvature_hyperplane _

/-- Mini-Exercise III.2.26, including the statement of the Appendix estimate.
No positivity hypothesis on n is needed. -/
theorem mini_2_26 (n : ℕ) :
    (∀ (p : Space n) (u : H (n+1) ⧸ kernelSpace p),
      IsLeast (FubiniStudy.sq '' {v | (kernelSpace p).mkQ v = u})
        ((metric n).form p (fiberEquiv p u) (fiberEquiv p u)).re) ∧
    (∀ (i : Fin (n+1)) (z : H n),
      (metric n).lengthSq (display i) (point (pivot i) z) = 1 / (1 + FubiniStudy.sq z) ∧
      iTheta i z = ppForm singleRow (curvature 1 z) ∧
      (∀ v : H n, FubiniStudy.sq v / radial 1 z ^ 2 ≤ (OneOne.h (curvature 1 z) v v).re) ∧
      (curvature 1 z).PosDef) ∧ (metric n).IsPositive :=
  ⟨quotient_metric,fun i z ↦ ⟨length i z,formula_395 i z,lower_estimate z,fs_posDef z⟩,
    isPositive n⟩

end QuotientLine

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
