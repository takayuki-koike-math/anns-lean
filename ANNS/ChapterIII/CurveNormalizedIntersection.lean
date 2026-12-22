module

public import ANNS.ChapterIII.CurveResolutionIndependence
public import ANNS.ChapterIII.NormalCurveSource
public import ANNS.ChapterIII.SurfaceIntersections

/-! # ANNS III.2.142. Intersection numbers by normalization without an input on desingularization -/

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

open Weil
variable (h : IsComplexManifold R) (b : PureDim R 2)

/-- A canonical choice in dimension one, using III.2.167. -/
def resolver (h : IsComplexManifold R) (b : PureDim R 2) : Resolver R :=
  fun P _ => CurveNormalization.source (example_2_31_i h) P.property.1
    (fun p => (dim_prime h b P p).le)

def sources (c : Curve R Z) (h : IsComplexManifold R) (b : PureDim R 2) : Sources R Z :=
  chooseSources c h b (resolver h b)

def curveDegree (c : Curve R Z) (h : IsComplexManifold R) (b : PureDim R 2) :
    Picard.Classes R →+ ℤ := number c h b (sources c h b)

def divisorPair (h : IsComplexManifold R) (b : PureDim R 2) : Cycle R →+ Weil.Divisor R →+ ℤ :=
  pair h b (resolver h b)

theorem curveDegree_eq (c : Curve R Z) (r : Sources R Z) :
    curveDegree c h b = number c h b r :=
  number_independent _ _ _ _ _

theorem divisorPair_eq (r : Resolver R) : divisorPair h b = pair h b r :=
  pair_independent _ _ _ _

theorem curveDegree_formula (c : Curve R Z) (L : Picard.Classes R) :
    curveDegree c h b L =
      ∑ P ∈ indices c h, (term c h b (sources c h b) P).degree L := number_eq _ _ _ _ _

theorem divisorPair_curve (c : Curve R Z) (D : Weil.Divisor R) :
    divisorPair h b (curveCycle c h b) D = curveDegree c h b (lineOf h D) :=
  pair_curve _ _ _ _ _

theorem transverse_count (c : Curve R Z) {D : Weil.Divisor R}
    (t : Transverse R Z (Weil.support D)) (d : Reduced D) :
    (Z ∩ Weil.support D).Finite ∧
      curveDegree c h b (lineOf h D) = ((Z ∩ Weil.support D).ncard : ℤ) :=
  proposition_2_143 c h b (sources c h b) t d

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection