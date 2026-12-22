module

public import ANNS.ChapterIII.CurvePrimePoints
public import ANNS.ChapterIII.IdealDivisorCorrespondence
public import ANNS.ChapterIII.CompactDivisorClass
public import ANNS.ChapterIII.DivisorGlobalIdeal

/-! # ANNS III.2, (197). Identifying the ideal of a point with the inverse twist, including the sign -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Weil Principal
variable (h : IsComplexManifold R) (b : PureDim R 1) (x : R.space)

open Cartier Cartier.Twist
def pointDivisor : Cartier.Divisor R := ofFamily (regular_of_ne h (equation_ne h (point h b x)))

theorem effective_point : Cartier.Effective (pointDivisor h b x) := effective_family _

theorem point_order : toWeil h (pointDivisor h b x) = single (point h b x) := by
  rw [pointDivisor,toWeil_family]
  exact zeroDivisor_single h _ _ (equation_zeros h _).symm (prime_at_point h b x)

theorem ideal_point : ideal (effective_point h b x) = vanishing R {x} := by
  apply DefiningIdeal.ext_stalk
  intro p
  exact (Resolution.span_family (regular_of_ne h (equation_ne h (point h b x))) p).trans
    (equation_span h _ p).symm

include h b in
theorem point_invertible : Modules.Invertible (vanishing R {x}).asModule := by
  rw [← ideal_point h b]
  exact ideal_rank _

theorem point_class :
    lineClass (vanishing R {x}).asModule (point_invertible h b x) =
      -lineOf h (single (point h b x)) := by
  have he : (vanishing R {x}).asModule ≅ sheaf (pointDivisor h b x)⁻¹ :=
    eqToIso (congrArg DefiningIdeal.asModule (ideal_point h b x).symm) ≪≫
      idealIso (effective_point h b x)
  refine ((class_eq_iff _ (rank _)).mpr ⟨he⟩).trans ?_
  change pic (pointDivisor h b x)⁻¹ = -pic (ofWeil h _)
  rw [pic_inv,← point_order,ofWeil_toWeil]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex