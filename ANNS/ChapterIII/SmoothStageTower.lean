module

public import ANNS.ChapterIII.SmoothStageSteps

/-! # ANNS III.2.71–72. Dimension over every regular point for locally finite towers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1930000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}

theorem tower_at (t : Tower π Z) (hy : ModeledAt R (π.val.base y) n) : ModeledAt T y n := by
  obtain ⟨k,B,hb,ht,_⟩ := (t.finite {π.val.base y} isCompact_singleton).exists
  obtain ⟨r,_,s⟩ := t.stages k
  have he : (t.initial k).val.base ((t.tail k).val.base y) = π.val.base y :=
    congrArg (fun f : T ⟶ R => f.val.base y) (t.factor k).symm
  have ha : (t.tail k).val.base y ∉ B := fun h => (hb h).2 he
  apply (away_iff ht.away ha).mpr
  apply steps_at s
  rwa [he]

theorem tower_manifold (h : IsComplexManifold R) (t : Tower π Z) :
    IsComplexManifold T := by
  obtain ⟨_,_,_,ht,_⟩ := (t.finite ∅ isCompact_empty).exists
  exact ⟨ht.source.hausdorff,ht.source.countable,
    fun _ => ⟨_,tower_at t (h.chart.at_dimension _)⟩⟩

theorem tower_pure (h : PureDim R n) (t : Tower π Z) : PureDim T n :=
  fun _ => tower_at t (h _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
