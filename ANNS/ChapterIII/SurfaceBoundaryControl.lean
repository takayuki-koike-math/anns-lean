module

public import ANNS.ChapterIII.SurfaceBoundaryTransform

/-! # ANNS III.2.71–72. Uniform bounds on the remaining contact points -/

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

def ContactBound (R : LocRingSpC) (W E K : Set R.space) (n : ℕ) : Prop :=
  ∀ z ∈ K, ¬ TransverseAt R W E z → contactAt R W E z ≤ (n : ℕ∞)

def aboveContact (R : LocRingSpC) (W E K : Set R.space) (n : ℕ) : Set R.space :=
  {z ∈ K | ¬ TransverseAt R W E z ∧ ¬ contactAt R W E z ≤ (n : ℕ∞)}

theorem SurfacePair.finite_above (a : SurfacePair R W E K) (n : ℕ) :
    (aboveContact R W E K n).Finite :=
  a.finite.subset fun _ hz => ⟨hz.1,a.at_meet hz.2.1⟩

theorem SurfacePair.bound (a : SurfacePair R W E K) : ∃ n, ContactBound R W E K n := by
  let r := fun z => (contactAt R W E z).toNat
  obtain ⟨n,hn⟩ := (a.finite.image r).exists_le
  refine ⟨n,?_⟩
  intro z hz ht
  have hf := contact_finite (example_2_31_i a.curve.1) (a.isolated z hz)
  have he : r z ≤ n := hn _ (mem_image_of_mem r ⟨hz,a.at_meet ht⟩)
  exact (ENat.natCast_toNat hf.ne).ge.trans (Nat.cast_le.mpr he)

theorem contact_zero (hb : ContactBound R W E K 0) (hx : x ∈ K) :
    TransverseAt R W E x := by
  by_contra ht
  have he := hb _ hx ht
  rw [Nat.cast_zero] at he
  exact (contact_pos ht).not_ge he

theorem contact_lower (he : aboveContact R W E K n = ∅) :
    ContactBound R W E K n := by
  intro z hz ht
  by_contra hn
  exact (show z ∉ aboveContact R W E K n by simp [he]) ⟨hz,ht,hn⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
