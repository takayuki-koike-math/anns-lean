module

public import ANNS.ChapterIII.SurfaceBoundaryIsolated

/-! # ANNS III.2.71–72. Isolation of the strict curve on every exceptional line -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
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
variable (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (hw : Hypersurface R W) (hx : x ∈ W)
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x)

include hw hx hz in
theorem meet_fiber :
    IsolatedMeet (blowup h hp) (strict (blowdown h hp) {x} W)
      ((blowdown h hp).val.base ⁻¹' {x}) z := by
  obtain ⟨_,q⟩ := of_hypersurface hw ((blowdown h hp).val.base z)
  obtain ⟨s,w,m,t,r,e⟩ := Equation.above h hp hw.2.1 hx z hz q
  rw [IsolatedMeet,meetIdeal,r.ideal,e,← Ideal.span_insert,Set.pair_comm]
  exact t.meet

include hw hx hz in
theorem IsolatedMeet.above (he : AnalyticSubset R E) (hi : IsolatedMeet R W E x) :
    IsolatedMeet (blowup h hp) (strict (blowdown h hp) {x} W)
      ((blowdown h hp).val.base ⁻¹' E) z := by
  let π := blowdown h hp
  have b := blowdown_over h hp
  have hs := strict_analytic π b.source b.analytic hw.2.1
  have hc := (isolated_iff b.target hw.2.1 he).mp hi
  have hf := (isolated_iff b.source hs (analytic_preimage b.analytic π)).mp
    (meet_fiber h hp hw hx z hz)
  apply (isolated_iff b.source hs (analytic_preimage he π)).mpr
  have ht : Tendsto π.val.base (𝓝 z) (𝓝 x) := by
    have ht := π.val.base.hom.continuous.tendsto z
    change Tendsto π.val.base (𝓝 z) (𝓝 (π.val.base z)) at ht
    rw [show π.val.base z = x from hz] at ht
    exact ht
  filter_upwards [hf,ht.eventually hc] with u hu hu' hp'
  exact hu ⟨hp'.1,hu' ⟨strict_subset π {x} (analytic_closed hw.2.1) hp'.1,hp'.2⟩⟩

include hw hx in
theorem isolated_transform (he : AnalyticSubset R E)
    (hi : ∀ z ∈ K, IsolatedMeet R W E z) :
    ∀ z ∈ (blowdown h hp).val.base ⁻¹' K,
      IsolatedMeet (blowup h hp) (strict (blowdown h hp) {x} W)
        ((blowdown h hp).val.base ⁻¹' E) z := by
  intro z hz
  by_cases hu : (blowdown h hp).val.base z = x
  · exact IsolatedMeet.above h hp hw hx z hu he (hi x (hu ▸ hz))
  exact IsolatedMeet.away (blowdown_over h hp) hw.2.1 he hu (hi _ hz)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
