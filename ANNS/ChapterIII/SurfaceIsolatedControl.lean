module

public import ANNS.ChapterIII.SurfaceIsolatedFinite

/-! # ANNS III.2.71–72. Bounding Tjurina numbers uniformly along a compact set -/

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

structure ControlledCurve (R : LocRingSpC) (W K : Set R.space) (n : ℕ) : Prop where
  curve : Hypersurface R W
  compact : IsCompact K
  surface : ∀ z ∈ K, ModeledAt R z 2
  bound : ∀ z ∈ K, TBound R W z n

theorem uniform_curve (hw : Hypersurface R W) (hk : IsCompact K)
    (hd : ∀ z ∈ K, ModeledAt R z 2) :
    ∃ n, ControlledCurve R W K n := by
  have hf := finite_nonlinear hw hk (fun z hz => hd z hz.1)
  have hf' (z : R.space) : ∃ n, z ∈ K → TBound R W z n := by
    by_cases hz : z ∈ K
    · obtain ⟨_,q⟩ := of_hypersurface hw z
      obtain ⟨n,hb⟩ := q.bound hw.1 (hd z hz)
      exact ⟨n,fun _ => hb⟩
    exact ⟨0,fun he => (hz he).elim⟩
  choose r hr using hf'
  obtain ⟨n,hn⟩ := (hf.image r).exists_le
  refine ⟨n,hw,hk,hd,?_⟩
  intro z hz
  by_cases hl : LinearAt R W z
  · exact ((TBound.zero hw.1 (hd z hz)).mpr hl).mono (Nat.zero_le _)
  exact (hr z hz).mono (hn _ (mem_image_of_mem _ ⟨hz,hl⟩))

def aboveBound (R : LocRingSpC) (W K : Set R.space) (n : ℕ) : Set R.space :=
  {x ∈ K | ¬ TBound R W x n}

namespace ControlledCurve

variable (c : ControlledCurve R W K (n+1))

include c in
theorem nonlinear (hx : x ∈ aboveBound R W K n) : ¬ LinearAt R W x :=
  fun hl => hx.2 (((TBound.zero c.curve.1 (c.surface _ hx.1)).mpr hl).mono (Nat.zero_le _))

include c in
theorem on_curve (hx : x ∈ aboveBound R W K n) : x ∈ W :=
  Classical.byContradiction fun he => c.nonlinear hx (LinearAt.off c.curve.2.1 he)

include c in
theorem finite : (aboveBound R W K n).Finite :=
  (finite_nonlinear c.curve c.compact (fun z hz => c.surface z hz.1)).subset
    (fun _ hz => ⟨hz.1,c.nonlinear hz⟩)

include c in
theorem lower (he : aboveBound R W K n = ∅) : ControlledCurve R W K n := by
  refine ⟨c.curve,c.compact,c.surface,?_⟩
  intro z hz
  by_contra hn
  exact (show z ∉ aboveBound R W K n by simp [he]) ⟨hz,hn⟩

end ControlledCurve

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
