module

public import ANNS.ChapterIII.QuotientLengths
public import ANNS.ChapterIII.CurvaturePositive
public import ANNS.ChapterIII.CurvePotential
public import ANNS.ChapterIII.LineHessian

/-! # ANNS III.2.26. The actual Chern curvature of the quotient metric in each chart -/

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

open OneOne Bidegree
open scoped TensorProduct

theorem weight (i : Fin (n+1)) (z : H n) :
    (metric n).weight (display i) (point (pivot i) z) = potential 1 z := by
  rw [Presentation.Metric.weight,length,one_div,Real.log_inv,neg_neg]
  simp [potential,radial]

def iTheta (i : Fin (n+1)) (z : H n) : Alg n :=
  evaluate (display i).domain z (Complex.I • (metric n).lineTheta (display i))

theorem formula_395 (i : Fin (n+1)) (z : H n) :
    iTheta i z = ppForm singleRow (curvature 1 z) :=
  (metric n).curvature_of_weight (display i) (display_full i z) (potential 1)
    (Eventually.of_forall (weight i))

theorem positive (i : Fin (n+1)) (z : H n) :
    Fundamental.Positive (iTheta i z) := by
  rw [formula_395]
  exact fs_positive z

theorem normalized (i : Fin (n+1)) (z : H n) :
    evaluate (display i).domain z
      (((metric n).chernReal ⊤).val ⟨display i,le_top⟩) = (scale : ℂ) • iTheta i z := by
  change evaluate (display i).domain z
    ((Complex.I / (2*(Real.pi : ℂ))) • (metric n).lineTheta (display i)) =
    (scale : ℂ) • evaluate (display i).domain z (Complex.I • (metric n).lineTheta (display i))
  rw [map_smul,map_smul,smul_smul,scale,Complex.ofReal_inv,Complex.ofReal_mul,
    Complex.ofReal_ofNat,div_eq_inv_mul]

theorem normalized_ddc (i : Fin (n+1)) (z : H n) :
    evaluate (display i).domain z (((metric n).chernReal ⊤).val ⟨display i,le_top⟩) =
    evaluate (display i).domain z
      (d (direction (display i).domain) (dc (direction (display i).domain)
        (logSection (display i).domain ⊗ₜ[ℂ] 1))) := by
  rw [normalized,formula_395,ddc_logSection (display_full i z)]

end QuotientLine

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
