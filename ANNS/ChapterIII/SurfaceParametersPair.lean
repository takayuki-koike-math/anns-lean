module

public import ANNS.ChapterIII.SurfaceParametersSmooth

/-! # ANNS III.2.71–72. Equations defining a transverse crossing -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates
open Branches ANNS.ChapterIII.Biholomorphic
open QuotientCoherence (germAt)
variable {a b : LocalRing M.object p}

def meetIdeal (R : LocRingSpC) (W E : Set R.space) (x : R.space) : Ideal (LocalRing R x) :=
  (vanishing R W).atPoint x ⊔ (vanishing R E).atPoint x

theorem meet_pair {u v : LocalRing R x} (qa : Equation R W x u) (qb : Equation R E x v) :
    meetIdeal R W E x = Ideal.span {u,v} := by
  rw [meetIdeal,qa.ideal,qb.ideal,Ideal.span_insert]

theorem meet_le (hw : AnalyticSubset R W) (he : AnalyticSubset R E) (hx : x ∈ W ∩ E) :
    meetIdeal R W E x ≤ maximalIdeal (LocalRing R x) :=
  sup_le ((vanishing R W).proper_le ((support_vanishing hw).ge hx.1))
    ((vanishing R E).proper_le ((support_vanishing he).ge hx.2))

theorem chart_two (h : IsComplexSpace M.object) (c : Center M p 1)
    (hb : AnalyticSubset M.object B) (hc : AnalyticSubset M.object C)
    (qa : Equation M.object B p a) (qb : Equation M.object C p b)
    (hg : maximalIdeal (LocalRing M.object p) = Ideal.span {a,b}) :
    SimpleAt M.object (B ∪ C) p := by
  obtain ⟨d,e,f⟩ := prescribed_pair c hg
  have he := qa.axis h hb d 0 e
  have hf := qb.axis h hc d 1 f
  apply of_axes h (analytic_union hb hc) hc d hf (P := True)
  filter_upwards [he] with z hz
  rw [mem_union,hz,true_and,or_comm]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
