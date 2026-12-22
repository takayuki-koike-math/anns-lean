module

public import ANNS.ChapterIII.SurfaceParametersResolution

/-! # ANNS III.2.71–72. Compact singular locus with a possibly noncompact curve -/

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

theorem CurveSequence.linear (a : CurveSequence W π A n) (z : T.space)
    (h : LinearAt R W (π.val.base z)) : LinearAt T A z := by
  induction a with
  | stop _ => exact h
  | @next R T W Z x n hw hp _ hs π _ ih =>
    apply ih z
    have hy : (blowdown hw.1 hp).val.base (π.val.base z) ≠ x := by
      intro he
      apply hs
      rw [← he]
      exact h
    exact LinearAt.away (y := π.val.base z) (blowdown_over hw.1 hp) hw.2.1 hy h

theorem resolve_singular_compact (hw : Codimension.Hypersurface R W)
    (hk : IsCompact (Reduction.singularPart R W))
    (hd : ∀ z ∈ W, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (Z : Set T.space) (m : ℕ), CurveSequence W π Z m ∧
      Steps π (Reduction.singularPart R W) m ∧ Over π (Reduction.singularPart R W) ∧
      Simple T Z ∧ ∀ z ∈ Z, SmoothLocus.At T Z z 1 := by
  obtain ⟨T,π,Z,m,c,s,b,g,hz⟩ := resolve_curve hw hk (fun z h => hd z h.2)
  have hu (z) (h : z ∈ Z) : SmoothLocus.At T Z z 1 ∧ SimpleAt T Z z := by
    by_cases hy : π.val.base z ∈ Reduction.singularPart R W
    · exact hz z ⟨hy,h⟩
    have hl : LinearAt R W (π.val.base z) :=
      Classical.byContradiction fun e => hy (nonlinear_singular hw e)
    have hd' := modeled_over (y := z) b hw.1 g.1 (hd _ (c.subset h))
    exact ⟨(c.linear z hl).smooth g.1 hd' g.2.1 h,(c.linear z hl).simple g.1 hd' g.2.1 h⟩
  exact ⟨T,π,Z,m,c,s,b,simple_of_points g (fun z h => (hu z h).2),fun z h => (hu z h).1⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
