module

public import ANNS.ChapterIII.IntersectionPair
public import ANNS.ChapterIII.IntersectionCurvature

/-! # ANNS III.2.144. The curvature period along a divisor with compact support -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Weil Principal Modification

open HolBundle Picard.Curve
variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (a : A.Pure 2)
    (r : Resolver A.object) (D : Cycle A.object) (L : HolBundle.Object A 1)

abbrev onPrime (P : Component A.object) (hp : P ∈ active D.val D.compact) :=
  primeBranch A.manifold (A.pure_iff.mpr a) r P (active_compact D P hp)

abbrev PrimeTriangles := ∀ P (hp : P ∈ active D.val D.compact),(onPrime a r D P hp).Triangles

def cycleIntegral (t : PrimeTriangles a r D) (g : L.data.Metric) : ℝ :=
  ∑ P ∈ active D.val D.compact, if hp : P ∈ active D.val D.compact then
    (D.val.val P : ℝ) * (onPrime a r D P hp).integral L (t P hp) g else 0

theorem cycleIntegral_eq (t : PrimeTriangles a r D) (g : L.data.Metric) :
    cycleIntegral a r D L t g =
      (linePair A.manifold (A.pure_iff.mpr a) r D (Line.cl L) : ℝ) := by
  rw [cycleIntegral,linePair_sum,Int.cast_sum]
  refine Finset.sum_congr rfl fun P hp => ?_
  rw [dite_eq_left hp,Branch.integral_eq,componentDegree,dite_eq_left (active_compact D P hp),
    Int.cast_mul]

theorem cycleIntegral_divisor (E : Weil.Divisor A.object)
    (t : PrimeTriangles a r D) (g : (Cartier.Twist.bundle A (Cartier.ofWeil A.manifold E)).data.Metric) :
    cycleIntegral a r D (Cartier.Twist.bundle A (Cartier.ofWeil A.manifold E)) t g =
      (pair A.manifold (A.pure_iff.mpr a) r D E : ℝ) := by
  rw [cycleIntegral_eq,← lineOf_bundle]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection