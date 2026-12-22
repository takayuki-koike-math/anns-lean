module

public import ANNS.ChapterIII.SurfaceContactBlowup

/-! # ANNS III.2.71–72. Isolated contact at the level of germs and closed sets -/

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
open Branches
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension
variable {K : Set R.space}

theorem isolated_iff (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    (he : AnalyticSubset R E) :
    IsolatedMeet R W E x ↔ PointAt (R := R) (W ∩ E) x := by
  have hs : Branches.Analytic R x (setGerm R x (W ∩ E)) :=
    Branches.Analytic.inf h (analytic_germ hw x) (analytic_germ he x)
  have hv : germIdeal R x (setGerm R x (W ∩ E)) = (meetIdeal R W E x).radical :=
    ideal_inf h (analytic_germ hw x) (analytic_germ he x)
  change _ ↔ ∀ᶠ y in 𝓝 x, y ∈ W ∩ E → y ∈ ({x} : Set R.space)
  rw [← set_le (R := R),IsolatedMeet,← hv,← point_stalk,← germIdeal_eq]
  constructor
  · intro hl
    have hh := zero_antitone h x hl
    rwa [zero_germ_inverse h hs,zero_germ_inverse h (analytic_germ (one_analytic h x) x)] at hh
  exact fun h => germ_antitone x h

theorem isolated_finite (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    (he : AnalyticSubset R E) (hc : IsCompact K)
    (hi : ∀ z ∈ K, IsolatedMeet R W E z) : (K ∩ (W ∩ E)).Finite := by
  obtain ⟨U,hu,hf,_⟩ := finite_marks (F := W ∩ E) hc
    (fun z hz => (isolated_iff h hw he).mp (hi z hz))
  exact hf.subset (fun _ hz => ⟨hu hz.1,hz.2⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
