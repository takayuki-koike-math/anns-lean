module

public import ANNS.ChapterIII.SphereVectorEquations

/-! # ANNS v1.2 p.517, III.2.178. The local coordinate at the unique zero generates the point ideal -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.SphereDifferential

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

open CanonicalCoordinates KodairaEmbedding
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}
    (b : A.Pure 1) {x : X} {c d : OpenPartialHomeomorph X (H 1)}


open ANNS.Projective ProjectiveAtlas ProjectiveMetric
open AnalyticGeometry
open EllipticDifferential (through through_admits through_source through_jac)

variable (e : A.Biholo (standard 1))

open CategoryTheory AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterII.SheafModules
open Descent
open Descent.Frame (sec resM)
open AnalyticGeometry.CurveIndex AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)

theorem parameter_regular : Atlas.line.Regular A (parameter e 1) :=
  e.inv.comp (PointOnLine.affine_regular 1)

abbrev chartMap := Atlas.morphism (parameter_regular e)

abbrev wGerm : LocalRing A.object (infinity e) :=
  germAt A.object (infinity_mem e) (w e)

abbrev wChart : Opens A.object.space := charts e 1

theorem into_wChart (z : Atlas.line.object.space) : (chartMap e).val.base z ∈ wChart e := by
  change parameter e 1 z ∈ (coordinate e 1).source
  exact parameter_mem e 1 z

theorem pull_w :
    ClosedChart.pull (chartMap e) (U:=wChart e) (into_wChart e) (w e) =
      Cartier.Twist.Multiplicity.z := by
  apply Subtype.ext
  exact funext fun z ↦ scalar_parameter e 1 z.val

theorem pull_germ :
    LocalCoordinates.localMap (chartMap e) (0 : ℂ) (wGerm e) = Atlas.DoublePoint.coordGerm := by
  have h := ClosedChart.germ_pull (chartMap e) (U:=wChart e) (into_wChart e) (w e) (0:ℂ)
  rw [pull_w] at h
  exact h.symm

/-- Detect an associate of the point equation using the pullback of w. -/
theorem coordinate_associated (a : LocalRing A.object (infinity e))
    (ha : ¬ IsUnit a) (hd : a ∣ wGerm e) : Associated (wGerm e) a := by
  let t := LocalCoordinates.localMap (chartMap e) (0:ℂ)
  have h : Prime (t (wGerm e)) := by
    rw [show t (wGerm e) = _ from pull_germ e]
    exact Cartier.Twist.Multiplicity.primeZ
  obtain ⟨u,hu⟩ := hd
  let _ := ((corollary_2_5 Atlas.line.manifold).2 (0:ℂ)).2.1
  let _ : IsLocalHom t :=
    inferInstanceAs (IsLocalHom (LocalCoordinates.localMap (chartMap e) (0:ℂ)))
  have hel := h.irreducible.isUnit_or_isUnit ((congrArg t hu).trans (map_mul t a u))
  have hun := (isUnit_map_iff t u).mp (hel.resolve_left fun hf ↦ ha ((isUnit_map_iff t a).mp hf))
  rw [hu]
  exact associated_mul_unit_left _ _ hun

end ANNS.ChapterIII.ComplexGeometry.SphereDifferential
