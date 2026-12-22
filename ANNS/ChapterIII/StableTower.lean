module

public import ANNS.ChapterIII.StableAway

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings IdentityGluing
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Stages.Stabilizes

open LimitGluing
attribute [local instance] enter_open
variable {b : Stages R W} (s : b.Stabilizes)

theorem tail_over {n : ℕ} {B : Set (b.level n).space}
    (a : b.Settled n B) (sub : B ⊆ (b.initial n).val.base ⁻¹' W) :
    Over (s.tail n) B := by
  have u := b.initial_over n
  refine ⟨s.space_complex,u.source,s.admits.1,u.sourceReduced,s.tail_proper n,
    s.tail_onto n,a.choose.analytic,s.admits.2.1.mono ?_,s.away a⟩
  intro x hx he
  have hw := sub he
  change (s.tail n ≫ b.initial n).val.base x ∈ W at hw
  rw [s.factor] at hw
  exact hx hw

/-- The final space and all its projections are constructed from the
finite stages and the stationarity criterion. -/
def tower : Tower s.mapTo W where
  level := b.level
  initial := b.initial
  edge := b.edge
  tail := s.tail
  start := b.start
  next := b.next
  stage := b.stage
  compatible := s.compatible
  factor n := (s.factor n).symm
  finite K hk := by
    filter_upwards [s K hk] with n hn
    obtain ⟨B,sub,a⟩ := hn
    exact ⟨B,sub,s.tail_over a (sub.trans (preimage_mono sdiff_subset)),a.choose⟩

theorem modification : Over s.mapTo W :=
  s.tower.modification b.analytic b.dense

end Stages.Stabilizes


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
