module

public import ANNS.ChapterIII.SurfaceStrictBound

/-! # ANNS III.2.71–72. Tjurina bounds for the topological strict transform of an analytic curve -/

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
variable {s w : LocalRing R x} {Q P : SetGerm R x}

variable (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (hw : AnalyticSubset R W) (hx : x ∈ W)
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x)

include hw hx hz in
theorem Equation.above {a : LocalRing R ((blowdown h hp).val.base z)}
    (q : Equation R W ((blowdown h hp).val.base z) a) :
    ∃ u v m, Transform (blowdown h hp) z a u v m ∧
      Equation (blowup h hp) (strict (blowdown h hp) {x} W) z v ∧
      (vanishing (blowup h hp) ((blowdown h hp).val.base ⁻¹' {x})).atPoint z = Ideal.span {u} := by
  have ha := (q.zero_iff hw).mp (by rwa [hz])
  obtain ⟨u,v,m,t,e⟩ := blowdown_transform h hp z hz q.nz q.reduced ha
  exact ⟨u,v,m,t,⟨t.nonzero,t.strict_ideal (example_2_31_i h)
    (PointBlowup.manifold h hp).1 hw (one_analytic (example_2_31_i h) _) q.ideal e⟩,e⟩

include hw hx hz in
theorem TBound.above (hs : ¬ LinearAt R W x) (hb : TBound R W x (n+1)) :
    TBound (blowup h hp) (strict (blowdown h hp) {x} W) z n := by
  rw [← hz] at hs hb
  obtain ⟨a,q,ha⟩ := hb
  have he : a ∈ maximalIdeal (LocalRing R ((blowdown h hp).val.base z)) ^ 2 := by
    by_contra hn
    exact hs ⟨a,q,hn⟩
  obtain ⟨u,v,m,t,p,_⟩ := Equation.above h hp hw hx z hz q
  rw [Nat.cast_add,Nat.cast_one] at ha
  exact ⟨v,p,t.next he ha⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
