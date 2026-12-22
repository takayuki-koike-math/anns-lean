module

public import ANNS.ChapterIII.SurfaceParametersInverse

/-! # ANNS III.2.71–72. Matching the two germs exactly in a centred chart -/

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

theorem prescribed (c d : Center M p 1) (i : Fin 2)
    (he : ∀ z, d.e z i = readFun c a (c.e z)) : coordinate d i = a := by
  apply chart_injective c
  rw [represent,TestMap.probe_germ (D := window d) _ d.mem (sectionCoord d i)]
  apply Subtype.ext
  change _ = (chartEquiv c a).val
  rw [← (chartEquiv c a).representative_germ]
  apply Germ.coe_eq.mpr
  filter_upwards [(chartProbe c).near (D := window d) d.mem,
    c.e.open_target.eventually_mem c.target] with z hz ht
  exact ((chartProbe c).at_value (sectionCoord d i) hz).trans
    ((he (c.e.symm z)).trans (congrArg (readFun c a) (c.e.right_inv ht)))

theorem prescribed_pair (c : Center M p 1)
    (hg : maximalIdeal (LocalRing M.object p) = Ideal.span {a,b}) :
    ∃ d : Center M p 1, coordinate d 0 = a ∧ coordinate d 1 = b := by
  obtain ⟨d,he⟩ := inverse_coordinates c hg
  exact ⟨d,prescribed c d 0 (fun z => congrFun (he z) 0),
    prescribed c d 1 (fun z => congrFun (he z) 1)⟩

theorem prescribed_one (c : Center M p 1)
    (ha : a ∈ maximalIdeal (LocalRing M.object p))
    (hn : a ∉ maximalIdeal (LocalRing M.object p) ^ 2) :
    ∃ d : Center M p 1, coordinate d 0 = a := by
  obtain ⟨b,hb⟩ := complete_one (coordinate_pair c 0) ha hn
  obtain ⟨d,he,_⟩ := prescribed_pair c hb
  exact ⟨d,he⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
