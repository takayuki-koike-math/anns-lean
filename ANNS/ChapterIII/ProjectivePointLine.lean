module

public import ANNS.ChapterIII.ProjectiveTransitionUnit
public import ANNS.ChapterIII.TwoFrameComparison
public import ANNS.ChapterIII.ProjectiveTwist

/-! # ANNS III.2.66. [p] is the dual tautological line and its sheaf is O(1) -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace PointOnLine

open ANNS.Projective ProjectiveAtlas ProjectiveMetric ProjectiveMetric.Annuli
open LocalEquation Fractions Principal Along
open scoped LinearAlgebra.Projectivization nonZeroDivisors

set_option maxRecDepth 4096

open Descent LineDegree HolBundle

def pointFrame (i : Fin 2) : Descent.Frame (Cartier.Twist.sheaf divisorP) (chart i) :=
  Fin.cases (Cartier.Twist.chart at_infinity).lineFrame
    (fun i ↦ Fin.cases (Cartier.Twist.chart at_finite).lineFrame (fun j ↦ Fin.elim0 j) i) i

theorem dual_iso : Nonempty (Cartier.Twist.sheaf divisorP ≅ hyperplane.sheaf) :=
  two_frame_iso (U := chart) pointFrame dualFrame cover (fun _ i j ↦ transition_eq i j)

abbrev bundleP := Cartier.Twist.bundle modelAtlas divisorP

theorem to_dual : Isomorphic bundleP (HolBundle.Line.dual taut) := by
  apply (isomorphic_iff _ _).mpr
  exact ⟨(Cartier.Twist.sectionIso divisorP).symm ≪≫ dual_iso.some⟩

theorem to_twist : Nonempty (bundleP.sheaf ≅ Tautological.O (basis 1) 1) := by
  have he := (isomorphic_iff _ _).mp (Tautological.twist_one (basis 1))
  exact ⟨((isomorphic_iff _ _).mp to_dual).some ≪≫ he.some.symm⟩

theorem example_2_66 :
    Cartier.toWeil manifold divisorP = single pointPrime ∧
    Isomorphic bundleP (HolBundle.Line.dual taut) ∧
    Nonempty (bundleP.sheaf ≅ Tautological.O (basis 1) 1) ∧
    exponent pointPrime.val (Cartier.Twist.zeroFamily effective) = 1 :=
  ⟨weil_point,to_dual,to_twist,simple_order⟩

end PointOnLine

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
