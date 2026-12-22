module

public import ANNS.ChapterIII.SurfaceIsolatedSubspace

/-! # ANNS III.2.71–72. Hypersurfaces stay hypersurfaces under strict transform -/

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
open Dimension Reduction
open ANNS.ChapterIII.RegularIntegration
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension
variable {K : Set R.space}

theorem Equation.germ {a : LocalRing R x} (q : Equation R W x a) (h : IsComplexSpace R)
    (hw : AnalyticSubset R W) : setGerm R x W = zeroGerm h (Ideal.span {a}) := by
  rw [← q.ideal,← germIdeal_eq,zero_germ_inverse h (analytic_germ hw _)]

theorem of_equations (h : IsComplexManifold R) (hw : AnalyticSubset R W)
    (ha : ∀ z ∈ W, ∃ a, Equation R W z a) : Hypersurface R W := by
  refine ⟨h,hw,fun z hz => ?_⟩
  obtain ⟨a,q⟩ := ha z hz
  have hs := example_2_31_i h
  have e := hypersurface_germ hs (h.chart.at_dimension z) a q.nz
    ((R.germValue_eq_zero _ _).mpr ((q.zero_iff hw).mp hz))
  rw [← q.germ hs hw,← local_modeled,← cast_ambient hs,← cast_inside hs hw hz] at e
  have en : Codimension.inside R W z + 1 = ambient R z := by exact_mod_cast e
  rw [Codimension.atPoint,← en,Nat.add_sub_cancel_left]

theorem strict_hypersurface (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (hw : Hypersurface R W) (hx : x ∈ W) :
    Hypersurface (blowup h hp) (strict (blowdown h hp) {x} W) := by
  let b := blowdown_over h hp
  apply of_equations (PointBlowup.manifold h hp).1
    (strict_analytic _ b.source b.analytic hw.2.1)
  intro z _
  obtain ⟨a,q⟩ := of_hypersurface hw ((blowdown h hp).val.base z)
  by_cases hz : (blowdown h hp).val.base z = x
  · obtain ⟨_,v,_,_,p,_⟩ := Equation.above h hp hw.2.1 hx z hz q
    exact ⟨v,p⟩
  exact ⟨_,q.away b hw.2.1 hz⟩

theorem curve_dim (hw : Hypersurface R W) (hd : ModeledAt R x 2) (hx : x ∈ W) :
    ofGerm R x (setGerm R x W) = 1 := by
  have h := example_2_31_i hw.1
  have e := (formula_162 h hw.2.1 hx).2
  rw [hw.2.2 x hx,cast_inside h hw.2.1 hx |>.symm,smooth hd] at e
  have he : 1 + Codimension.inside R W x = 2 := by exact_mod_cast e
  rw [← cast_inside h hw.2.1 hx,show Codimension.inside R W x = 1 by omega,Nat.cast_one]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
