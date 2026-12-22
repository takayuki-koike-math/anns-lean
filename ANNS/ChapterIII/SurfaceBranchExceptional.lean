module

public import ANNS.ChapterIII.SurfaceBranchAxes

/-! # ANNS III.2.71–72. The exceptional axis and the strict direction on the chosen chart -/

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
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
variable [T1Space X] (c : Center M p 1) {z : c.space}

theorem exceptional (i : Fin 2) (hz : z ∈ (panel c i).source) :
    z ∈ c.divisor ↔ panel c i z 1 = 0 := by
  have h := formula c i hz
  change c.proj z = p ↔ _
  rw [← c.eq_iff (c.in_inner.mp hz.1)]
  constructor
  · intro h₀
    rw [← h.1,h₀]
    rfl
  intro h₀
  funext j
  by_cases e : j = i
  · subst j
    exact h.1.trans h₀
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
  rw [Subsingleton.elim k 0,h.2,h₀,zero_mul]
  rfl

theorem exceptional_axis (i : Fin 2) (hz : z ∈ c.divisor) (hi : z ∈ (panel c i).source) :
    ∀ᶠ w in 𝓝 z, w ∈ c.divisor ↔ (upstairs c i hi).e w 1 = 0 := by
  filter_upwards [(panel c i).open_source.eventually_mem hi] with w hw
  change w ∈ c.divisor ↔ panel c i w 1 - panel c i z 1 = 0
  rw [(exceptional c i hi).mp hz,sub_zero,exceptional c i hw]

theorem slope_zero (i : Fin 2) (hi : z ∈ (panel c i).source) :
    ∀ᶠ w in 𝓝 z, (upstairs c i hi).e w 0 + panel c i z 0 = 0 ↔
      panel c i z 0 = 0 ∧ (upstairs c i hi).e w 0 = 0 := by
  by_cases h : panel c i z 0 = 0
  · simp [h]
  have hc : ContinuousAt (fun w => panel c i w 0) z :=
    (continuous_apply (0 : Fin 2)).continuousAt.comp ((panel c i).continuousAt hi)
  filter_upwards [hc.eventually_ne h] with w hw
  change panel c i w 0 - panel c i z 0 + panel c i z 0 = 0 ↔ _
  simp only [sub_add_cancel,hw,h,false_and]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
