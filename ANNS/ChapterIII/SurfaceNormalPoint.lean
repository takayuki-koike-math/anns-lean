module

public import ANNS.ChapterIII.SurfaceNormalType

/-! # ANNS III.2.71–72. One blowup suffices over a prepared point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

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
open ANNS.ChapterIII.Coherence IdentityGluing
variable {K : Set R.space}

variable (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)

theorem above_point (hw : AnalyticSubset R W) (hx : x ∈ W) (a : PointAt (R := R) W x)
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x) :
    SimpleAt (blowup h hp) ((blowdown h hp).val.base ⁻¹' W) z := by
  let := h.hausdorff
  let := h.countable
  let c := origin h hp
  have hd : (show c.space from z) ∈ c.divisor := hz
  obtain ⟨i,hi⟩ := cover c hd
  have he : AnalyticSubset c.atlas.object (c.proj ⁻¹' W) :=
    analytic_preimage hw (blowdown h hp)
  apply of_one_axis (example_2_31_i c.manifold) he (upstairs c i hi) 1
  have ht : Tendsto c.proj (𝓝 (show c.space from z)) (𝓝 x) := by
    have ht := c.regular.continuous.tendsto (show c.space from z)
    rwa [show c.proj z = x from hz] at ht
  filter_upwards [ht.eventually a,exceptional_axis c i hd hi] with w h₁ h₂
  exact Iff.trans (show c.proj w ∈ W ↔ c.proj w = x from
    ⟨h₁,fun e => e.symm ▸ hx⟩) h₂

theorem above_prepared (hw : AnalyticSubset R W) (hx : x ∈ W) (a : PreparedAt R W x)
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x) :
    SimpleAt (blowup h hp) ((blowdown h hp).val.base ⁻¹' W) z :=
  a.elim (fun b => above_point h hp hw hx b z hz) (fun b => above_normal h hp hw hx b z hz)

theorem remaining_step (hw : AnalyticSubset R W) (hx : x ∈ W) (a : PreparedAt R W x) :
    remaining (blowup h hp) ((blowdown h hp).val.base ⁻¹' W) ⊆
      (blowdown h hp).val.base ⁻¹' (remaining R W \ {x}) := by
  intro z hz
  have hn : (blowdown h hp).val.base z ∉ ({x} : Set R.space) :=
    fun e => hz.2 (above_prepared h hp hw hx a z e)
  exact ⟨⟨hz.1,fun b => hz.2 (SimpleAt.away (y := z) (blowdown_over h hp) hw hn b)⟩,hn⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
