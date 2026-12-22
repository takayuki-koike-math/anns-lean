module

public import ANNS.ChapterIII.PlaneCurveDegree
public import ANNS.ChapterIII.AdjunctionSelf
public import ANNS.ChapterIII.CurvePositiveDegree

/-! # ANNS Exercise III.3. Positive degree of the hyperplane class on each smooth prime curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

open Integration CurveIndex Intersection Weil

attribute [local instance] PlaneCurve.compact
theorem compactPrime (P : Component R) : IsCompact P.val := P.closed.isCompact

abbrev branch (P : Component R) := primeBranch manifold pure res P (compactPrime P)
abbrev primeCycle (P : Component R) := unitCycle P (compactPrime P)
abbrev Smooth (P : Component R) := P.val ⊆ Reduction.regularPart R P.val

theorem degree_prime (P : Component R) : degree (primeCycle P) = (branch P).degree :=
  linePair_prime _ _ _ _ _

theorem positive (P : Component R) (hr : Smooth P) :
    0 < (branch P).degree hpClass := by
  let B := branch P
  let hi := Adjunction.param_immersion (X:=ambient) (A:=standard 2) (pureStd 2)
    res P (compactPrime P) hr
  have he : B.map = Atlas.morphism hi.regular := Atlas.unique _ (fun _ => rfl)
  change 0 < algebraicDegree B.pure (restrictLine B.map (Line.cl hyperplane))
  rw [he,Adjunction.pull_class (X:=ambient) (Y:=B.Y) hyperplane hi.regular]
  let L := hyperplane.data.pullObject hi.regular
  obtain ⟨u⟩ := (HolBundle.isomorphic_iff L L).mpr ⟨CategoryTheory.Iso.refl _⟩
  exact degree_of_positive B.pure L
    ⟨_,KodairaEmbedding.MetricTransfer.positive (M:=hyperplane) (L:=L) hi u
      (QuotientLine.metric 2) (QuotientLine.isPositive 2)⟩

theorem degree_symm (P Q : Component R) :
    (branch P).degree (lineOf manifold (single Q)) =
      (branch Q).degree (lineOf manifold (single P)) := by
  rw [← degree_prime,← degree_prime]
  exact symmetry (primeCycle P) (primeCycle Q)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
