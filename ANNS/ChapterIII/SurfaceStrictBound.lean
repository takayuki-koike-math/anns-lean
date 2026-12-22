module

public import ANNS.ChapterIII.SurfaceStrictEquation

/-! # ANNS III.2.71–72. Vanishing of the Tjurina number and regular local equations -/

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

theorem tj_top (h : IsComplexManifold R) (hx : ModeledAt R x 2)
    {a : LocalRing R x} : tj R x a = ⊤ ↔ a ∉ maximalIdeal (LocalRing R x) ^ 2 := by
  by_cases hm : a ∈ maximalIdeal (LocalRing R x)
  · exact jac_unit_iff (frame h hx) hm
  exact iff_of_true (by
    by_contra he
    exact hm (le_maximalIdeal he (equation _ _)))
    (fun ha => hm (Ideal.pow_le_self (by decide : 2 ≠ 0) ha))

theorem TBound.zero (h : IsComplexManifold R) (hx : ModeledAt R x 2) :
    TBound R W x 0 ↔ LinearAt R W x := by
  constructor
  · rintro ⟨a,q,ha⟩
    rw [Nat.cast_zero] at ha
    have hm := Order.coheight_eq_zero.mp (le_antisymm ha (zero_le))
    exact ⟨a,q,(tj_top h hx).mp (top_unique (hm le_top))⟩
  rintro ⟨a,q,ha⟩
  exact ⟨a,q,by rw [(tj_top h hx).mpr ha,Order.coheight_top,Nat.cast_zero]⟩

theorem LinearAt.off (hw : AnalyticSubset R W) (hx : x ∉ W) : LinearAt R W x := by
  refine ⟨1,⟨one_ne_zero,?_⟩,?_⟩
  · rw [Ideal.span_singleton_one]
    exact (vanishing R W).off_support (by rwa [support_vanishing hw])
  intro he
  have hm : (1 : LocalRing R x) ∈ maximalIdeal (LocalRing R x) :=
    Ideal.pow_le_self (by decide : 2 ≠ 0) he
  exact (show ¬ IsUnit (1 : LocalRing R x) from hm) isUnit_one

theorem LinearAt.not_square (u : LinearAt R W x) {a : LocalRing R x}
    (q : Equation R W x a) : a ∉ maximalIdeal (LocalRing R x) ^ 2 := by
  obtain ⟨b,hb,h⟩ := u
  intro he
  apply h
  exact (Ideal.span_singleton_le_iff_mem _).mpr he
    ((q.ideal.symm.trans hb.ideal).ge (Ideal.mem_span_singleton_self _))

theorem TBound.measure (t : TBound R W x n) {a : LocalRing R x}
    (q : Equation R W x a) : Order.coheight (tj R x a) ≤ (n : ℕ∞) := by
  obtain ⟨b,hb,he⟩ := t
  rwa [q.jac_eq hb]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
