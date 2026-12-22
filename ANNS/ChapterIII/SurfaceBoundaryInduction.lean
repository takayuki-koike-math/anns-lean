module

public import ANNS.ChapterIII.SurfaceBoundaryDecrease

/-! # ANNS III.2.71–72. A finite sequence makes the total inverse image simple over a compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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
open Branches
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension
variable {K : Set R.space}

theorem SurfacePair.sequence (a : SurfacePair R W E K) (hb : ContactBound R W E K n) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ), Steps π (W ∪ E) m ∧ IsComplexManifold T ∧
      ∀ z ∈ π.val.base ⁻¹' K, z ∈ π.val.base ⁻¹' (W ∪ E) →
        SimpleAt T (π.val.base ⁻¹' (W ∪ E)) z := by
  induction n generalizing R with
  | zero =>
    have h := a.curve.1
    refine ⟨R,𝟙 R,0,Steps.identity (example_2_31_i h) (Components.manifold_reduced h) _,h,?_⟩
    exact fun z hz h' => a.simple (x := z) hz h' (contact_zero hb hz)
  | succ n ih =>
    generalize he : (aboveContact R W E K n).ncard = k
    induction k using Nat.strong_induction_on generalizing R with
    | ind k hk =>
      rcases (aboveContact R W E K n).eq_empty_or_nonempty with h|⟨x,hx⟩
      · exact ih a (contact_lower h)
      have hp : a.curve.1.chart.dimension x = 1+1 :=
        a.curve.1.chart.dimension_iff.mpr (a.surface x hx.1)
      have hl := a.decrease hb hx hp
      rw [he] at hl
      have hm := a.at_meet hx.2.1
      obtain ⟨T,π,m,s,g,hz⟩ := hk _ hl (a.transform hp hm) (a.update hb hx hp) rfl
      rw [← a.union hp hm] at s hz
      exact ⟨T,π ≫ blowdown a.curve.1 hp,1+m,
        (Steps.point a.curve.1 hp (show x ∈ W ∪ E from Or.inl hm.1)).comp s,g,hz⟩

theorem SurfacePair.resolve (a : SurfacePair R W E K) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ), Steps π (W ∪ E) m ∧ IsComplexManifold T ∧
      ∀ z ∈ π.val.base ⁻¹' K, z ∈ π.val.base ⁻¹' (W ∪ E) →
        SimpleAt T (π.val.base ⁻¹' (W ∪ E)) z :=
  a.bound.elim fun _ hb => a.sequence hb

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
