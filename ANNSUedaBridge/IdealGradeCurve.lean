module

public import ANNSUedaBridge.IdealGradeSection
public import ANNS.ChapterIII.LineBundleOperations

/-!
# ANNS IV.2.6, the conormal line of a smooth curve in a surface

On the curve use the normal line of Chapter III. Its fibers are quotients
of the tangent space of the surface by the image of the tangent space of
the curve. The grade is compared with the sheaf of holomorphic sections
of the corresponding power of the dual line.
-/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIV.SteinLimit.IdealGrade

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change
open JetStage FormalSpace.Completed
open FormalModules Cartier Cartier.Twist Descent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200
set_option Elab.async false

open HolBundle Adjunction
variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {C : ComplexGeometry.Atlas X} {Y : Set X}
    (a : C.Pure 2) (j : IsSubmanifold C Y) (b : j.atlas.Pure 1)

/-- The conormal line dual to the quotient normal line of Chapter III. -/
abbrev curveConormal := Line.dual (normalBundle a j b)

/-- Formula (281) over the atlas of a smooth curve in a surface. -/
theorem example_2_6_curve (n : ℕ) :
    Nonempty (onSubmanifold j n ≅ (Line.power (curveConormal a j b) n).sheaf) := by
  apply (class_eq_iff (submanifold_invertible j a b n)
    (Line.power (curveConormal a j b) n).rank).mp
  change _ = Line.cl (Line.power (curveConormal a j b) n)
  rw [submanifold_class j a b,submanifold_ideal_class j a b,map_neg,Line.power_class,
    curveConormal,Line.dual_class,normalBundle_class]

/-- The degree-one identification with the sheaf of sections of the
dual of the normal bundle, with no tensor units in the statement. -/
theorem curve_conormal_iso :
    Nonempty (onSubmanifold j 1 ≅ (curveConormal a j b).sheaf) := by
  apply (class_eq_iff (submanifold_invertible j a b 1) (curveConormal a j b).rank).mp
  change _ = Line.cl (curveConormal a j b)
  rw [submanifold_class j a b,one_smul,submanifold_ideal_class j a b,map_neg,
    curveConormal,Line.dual_class,normalBundle_class]

end ANNS.ChapterIV.SteinLimit.IdealGrade
