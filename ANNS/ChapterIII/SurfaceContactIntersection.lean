module

public import ANNS.ChapterIII.SurfaceContactStep

/-! # ANNS III.2.71–72. Intrinsic local intersection and contact data on a complex surface -/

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

def IsolatedMeet (R : LocRingSpC) (W E : Set R.space) (x : R.space) : Prop :=
  maximalIdeal (LocalRing R x) ≤ (meetIdeal R W E x).radical

def TransverseAt (R : LocRingSpC) (W E : Set R.space) (x : R.space) : Prop :=
  maximalIdeal (LocalRing R x) ≤ meetIdeal R W E x

def contactAt (R : LocRingSpC) (W E : Set R.space) (x : R.space) : ℕ∞ :=
  contact (meetIdeal R W E x) ((vanishing R E).atPoint x)

theorem contact_finite (h : IsComplexSpace R) (hi : IsolatedMeet R W E x) :
    contactAt R W E x < ⊤ := by
  have := h.noetherian x
  exact weight_finite (finite_colength hi) _

theorem off_meet (hw : AnalyticSubset R W) (he : AnalyticSubset R E)
    (hx : x ∉ W ∩ E) : meetIdeal R W E x = ⊤ := by
  by_cases hn : x ∈ W
  · have h : x ∉ E := fun he => hx ⟨hn,he⟩
    rw [meetIdeal,(vanishing R E).off_support (by rwa [support_vanishing he]),sup_top_eq]
  rw [meetIdeal,(vanishing R W).off_support (by rwa [support_vanishing hw]),top_sup_eq]

theorem transverse_off (hw : AnalyticSubset R W) (he : AnalyticSubset R E)
    (hx : x ∉ W ∩ E) : TransverseAt R W E x := by
  rw [TransverseAt,off_meet hw he hx]
  exact le_top

theorem TransverseAt.isolated (h : TransverseAt R W E x) : IsolatedMeet R W E x :=
  (show maximalIdeal _ ≤ _ from h).trans Ideal.le_radical

theorem contact_pos (ht : ¬ TransverseAt R W E x) : 0 < contactAt R W E x := by
  have hp : 0 < Order.coheight (meetIdeal R W E x) := by
    by_contra! hn
    have hm := Order.coheight_eq_zero.mp (le_antisymm hn (zero_le))
    exact ht ((le_top : maximalIdeal _ ≤ _).trans (hm le_top))
  exact hp.trans_le ((le_self_add).trans le_self_add)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
