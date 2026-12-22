module

public import ANNS.ChapterIII.SurfaceParametersComplete

/-! # ANNS III.2.71–72. A tangent vector annihilating two parameters must vanish -/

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

variable (c : Center M p 1)

def readFun (c : Center M p 1) (a : LocalRing M.object p) : H 2 → ℂ :=
  (chartEquiv c a).representative

theorem read_analytic (a : LocalRing M.object p) : AnalyticAt ℂ (readFun c a) 0 :=
  (chartEquiv c a).representative_analytic

theorem read_zero (ha : a ∈ maximalIdeal (LocalRing M.object p)) : readFun c a 0 = 0 := by
  have hv : readFun c a 0 = Oka.HolGerm.value (chartEquiv c a) :=
    congrArg Germ.value (chartEquiv c a).representative_germ
  rw [hv]
  by_contra he
  have hu := (Oka.HolGerm.isUnit_of_value_ne_zero _ he).map (chartEquiv c).symm
  rw [RingEquiv.symm_apply_apply] at hu
  exact (show ¬ IsUnit a from ha) hu

theorem line_mem {v : H 2} (ha : fderiv ℂ (readFun c a) 0 v = 0) :
    line c v a ∈ maximalIdeal (LocalRing M.object p) := by
  change ¬ IsUnit _
  intro he
  have hu := he.map (chartEquiv c)
  rw [line,FieldDer.pull_apply] at hu
  exact (Oka.HolGerm.isUnit_iff_value_ne_zero _).mp hu ha

theorem joint_kernel (hg : maximalIdeal (LocalRing M.object p) = Ideal.span {a,b})
    {v : H 2} (ha : fderiv ℂ (readFun c a) 0 v = 0) (hb : fderiv ℂ (readFun c b) 0 v = 0) :
    v = 0 := by
  funext i
  have hi : coordinate c i ∈ maximalIdeal (LocalRing M.object p) :=
    (coordinate_span c).ge (Ideal.subset_span (mem_range_self _))
  have he := derivative_mem (line c v) hg (line_mem c ha) (line_mem c hb) hi
  rw [line_coordinate] at he
  change v i = 0
  by_contra hn
  exact (show ¬ IsUnit _ from he) ((isUnit_iff_ne_zero.mpr hn).map _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
