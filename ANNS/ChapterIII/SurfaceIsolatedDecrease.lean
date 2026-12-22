module

public import ANNS.ChapterIII.SurfaceIsolatedControl

/-! # ANNS III.2.71–72. A point above the lower bound eliminates one marked point -/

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

theorem ncard_drop (b : Over π {x}) (hf : W.Finite) (hx : x ∈ W)
    (hm : ∀ z ∈ A, π.val.base z ∈ W \ {x}) : A.ncard < W.ncard := by
  have hlt : W \ {x} ⊂ W := ⟨sdiff_subset,fun h => (h hx).2 (mem_singleton _)⟩
  exact lt_of_le_of_lt (ncard_le_ncard_of_injOn _ hm
    (fun z hz _ _ he => b.away.injective (hm z hz).2 he) (hf.subset sdiff_subset))
    (ncard_lt_ncard hlt hf)

namespace ControlledCurve

variable (c : ControlledCurve R W K (n+1)) (hx : x ∈ aboveBound R W K n)
    (hp : c.curve.1.chart.dimension x = 1+1)

include hx in
theorem transform :
    ControlledCurve (blowup c.curve.1 hp) (strict (blowdown c.curve.1 hp) {x} W)
      ((blowdown c.curve.1 hp).val.base ⁻¹' K) (n+1) := by
  have g := (PointBlowup.manifold c.curve.1 hp).1
  have b := blowdown_over c.curve.1 hp
  refine ⟨strict_hypersurface c.curve.1 hp c.curve (c.on_curve hx),
    b.proper.isCompact_preimage c.compact,fun _ hz =>
      modeled_over b c.curve.1 g (c.surface _ hz),?_⟩
  intro z hz
  by_cases he : (blowdown c.curve.1 hp).val.base z = x
  · exact (TBound.above c.curve.1 hp c.curve.2.1 (c.on_curve hx) z he
      (c.nonlinear hx) (c.bound x hx.1)).mono (Nat.le_succ _)
  exact TBound.away b c.curve.2.1 he (c.bound _ hz)

include hx in
theorem decrease :
    (aboveBound (blowup c.curve.1 hp) (strict (blowdown c.curve.1 hp) {x} W)
      ((blowdown c.curve.1 hp).val.base ⁻¹' K) n).ncard < (aboveBound R W K n).ncard := by
  have b := blowdown_over c.curve.1 hp
  apply ncard_drop b c.finite hx
  intro z hz
  have hn : (blowdown c.curve.1 hp).val.base z ∉ ({x} : Set R.space) :=
    fun he => hz.2 (TBound.above c.curve.1 hp c.curve.2.1 (c.on_curve hx) z he
      (c.nonlinear hx) (c.bound x hx.1))
  exact ⟨⟨hz.1,fun h => hz.2 (TBound.away b c.curve.2.1 hn h)⟩,hn⟩

end ControlledCurve

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
