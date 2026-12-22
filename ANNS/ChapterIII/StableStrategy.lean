module

public import ANNS.ChapterIII.StableExhaustion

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

namespace Schedule

open Position

/-- Extra information maintained by a chosen finite algorithm can
be retained in P. The extension step is never requested for an arbitrary
sequence that happens to be good on the smaller compact set. -/
structure Strategy (R : LocRingSpC) (W : Set R.space) where
  compacts : CompactExhaustion R.space
  allowed : ℕ → Position R → Prop
  start : ∃ x : Position R, Over x.proj ∅ ∧ allowed 0 x
  extend : ∀ n x, allowed n x →
    ∃ (Y : LocRingSpC) (g : Y ⟶ x.obj) (k : ℕ),
      ∃ a : Steps g (x.proj.val.base ⁻¹' (W \ radius (R := R) compacts n)) k,
        let y : Position R := ⟨Y,g ≫ x.proj,(steps_source a).1,(steps_source a).2⟩
        allowed (n+1) y ∧ y.Nice W (compacts n)

namespace Strategy

variable (p : Strategy R W)

theorem continue_at :
    Extend (Edge p.compacts W) (fun n x => p.allowed n x ∧ Checkpoint p.compacts W n x) := by
  rintro n x ⟨hp,⟨k,hx⟩,_⟩
  obtain ⟨Y,g,l,u,a,q⟩ := p.extend n x hp
  obtain ⟨m,s⟩ := steps_segment u x.proj x.complex x.reduced subset_rfl
  have w := u.enlarge (preimage_mono (show W \ radius (R := R) p.compacts n ⊆ W from sdiff_subset))
  exact ⟨_,m,s,a,⟨_,hx.comp w⟩,Or.inr q⟩

include p in
theorem stages (s : SmoothOff R W) (hw : AnalyticSubset R W) (d : Dense Wᶜ) :
    ∃ b : Stages R W, b.Escapes ∧ b.Finishes := by
  obtain ⟨x,a,hp⟩ := p.start
  have hc : Checkpoint p.compacts W 0 x := ⟨⟨0,.iso a⟩,Or.inl rfl⟩
  obtain ⟨u,k,e,t,g,v⟩ := schedule p.continue_at (fun _ _ => move_self _ _) (x := x) ⟨hp,hc⟩
  have h₀ : Over (u 0).proj ∅ := by rw [e]; exact a
  have checkpoints (n : ℕ) : ∃ j ≥ n, k j = n ∧ Checkpoint p.compacts W n (u j) := by
    obtain ⟨j,hj,hk,_,h⟩ := v n
    exact ⟨j,hj,hk,h⟩
  exact ⟨sequenceStages p.compacts hw d h₀ g,sequence_escapes p.compacts hw d h₀ g t checkpoints,
    sequence_finishes p.compacts hw d h₀ g checkpoints s⟩

end Strategy

end Schedule

theorem resolved_of_strategy (h : IsComplexSpace R) (hr : Reduced R)
    (p : Schedule.Strategy R (singular R)) : Parallel.Resolved R :=
  resolved_iff_escape.mpr (p.stages (singular_smooth_off R)
    (SingularLocus.analytic h) (dense_outside h hr))


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
